//! The inventory of the corpus for the driver of the AOT pipeline (card
//! AZ-0107, item 1): which cases the driver accepts, which it refuses and
//! why. The corpus files are the only input: LLVM is not needed, so this
//! runs in both configurations.
//!
//! The driver takes a module of Typed IR, never Azro source. Today the only
//! modules that reach it are the fixtures of [`common::fixtures`], built by
//! hand as the typed frontend will build them for the corpus subset of slice
//! 0 (AZ-0023). A case is accepted when it has a fixture, or accepted from
//! source when the native entry translates it ([`SOURCE_ONLY_L0`] and
//! [`SOURCE_ONLY_L1`], which `source_to_native.rs` runs); every other case
//! is refused, for what its source holds: an instruction, a type or a
//! construct outside the subset [`azro_codegen::abi::SLICE_SUBSET`], or a
//! program that has no well-typed module at all (a parse, a lex error or a
//! static type error). The reason is the rule of `src/lower.rs` or of the
//! translation that refuses the construct, or the stage that stops the
//! program.
//!
//! The lists are data for the growth of the compiled surface (AZ-0066): a
//! new case of the corpus must be added to one of them.

mod common;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use common::{corpus_dir, fixtures};

/// The cases of L0 the native entry compiles from source (slice R1b) and the
/// driver does not run yet: each waits for its hand-built fixture.
pub const SOURCE_ONLY_L0: &[(&str, &str)] = &[
    (
        "fn_return",
        "accepted from source by the native entry (slice R1b): a str crosses a block edge or a function boundary as its box; the driver waits for a hand-built fixture",
    ),
    (
        "if_elif_else",
        "accepted from source by the native entry (slice R1b): a str crosses a block edge or a function boundary as its box; the driver waits for a hand-built fixture",
    ),
    (
        "syntax_conditional_expression",
        "accepted from source by the native entry (slice R1b): a str crosses a block edge as its box; the driver waits for a hand-built fixture",
    ),
    (
        "logic_and_or_not",
        "accepted from source by the native entry (slice R1b): `not` is `beq` of the truthiness and `false`; the driver waits for a hand-built fixture",
    ),
    (
        "logic_values",
        "accepted from source by the native entry (slice R1b): `not` is `beq` of the truthiness and `false`; the driver waits for a hand-built fixture",
    ),
    (
        "syntax_bitwise_operators",
        "accepted from source by the native entry (slice R1b): `&`, `|`, `^`, `~` and a shift of a constant count lower; the driver waits for a hand-built fixture",
    ),
    (
        "syntax_unless",
        "accepted from source by the native entry (slice R1b): `unless` translates to the `if` shape; the driver waits for a hand-built fixture",
    ),
    (
        "syntax_until",
        "accepted from source by the native entry (slice R1b): `until` translates to the `while` shape with the edges of its header swapped; the driver waits for a hand-built fixture",
    ),
    (
        "syntax_repeat",
        "accepted from source by the native entry (slice R1b): `repeat` translates to the `while` shape over a counter; the driver waits for a hand-built fixture",
    ),
    (
        "syntax_power",
        "accepted from source by the native entry (slice R1d): `**` on two ints is the wrapping power for a constant exponent and a float for a negative one; the driver waits for a hand-built fixture",
    ),
];

/// The cases of L1 the native entry compiles from source (slice R1d: the
/// floats; slice R1e: the strings compared and printed) and the driver does not run yet: each waits for a hand-built
/// fixture.
pub const SOURCE_ONLY_L1: &[(&str, &str)] = &[
    (
        "float_arithmetic",
        "accepted from source by the native entry (slice R1d): the float arithmetic converts an int operand; the driver waits for a hand-built fixture",
    ),
    (
        "float_div_by_zero",
        "accepted from source by the native entry (slice R1d): a zero float divisor raises `division by zero` through R7; the driver waits for a hand-built fixture",
    ),
    (
        "float_infinity",
        "accepted from source by the native entry (slice R1d): an overflow of a float multiplication gives an infinity, printed `inf`; the driver waits for a hand-built fixture",
    ),
    (
        "float_int_comparisons",
        "accepted from source by the native entry (slice R1d): an int operand compares as a float; the driver waits for a hand-built fixture",
    ),
    (
        "float_literals",
        "accepted from source by the native entry (slice R1d): a float literal is a `const.float` value; the driver waits for a hand-built fixture",
    ),
    (
        "float_nan_comparisons",
        "accepted from source by the native entry (slice R1d): `float(\"nan\")` folds to a constant and the comparisons follow IEEE; the driver waits for a hand-built fixture",
    ),
    (
        "string_comparisons",
        "accepted from source by the native entry (slice R1e): the six comparisons of two `str` values are the order R17 returns; the driver waits for a hand-built fixture",
    ),
    (
        "string_literals",
        "accepted from source by the native entry (slice R1e): each line prints one literal through `const.str`, `box` and R3; the driver waits for a hand-built fixture",
    ),
    (
        "syntax_string_escapes",
        "accepted from source by the native entry (slice R1e): each line prints one literal with its escapes through `const.str`, `box` and R3; the driver waits for a hand-built fixture",
    ),
];

const STRINGS_BUILT: &str = "a string built or read at run time (a concatenation, a repetition, an interpolation, an index, a slice, a loop on the characters, a method): the runtime of this slice has no heap and creates no string; it waits for the managed heap (AZ-0066, AZ-0099)";
const STRING_LEX_ERROR: &str =
    "a lex error in an escape of a string literal: the lexer refuses the program before Typed IR";
const STRING_BUILTINS: &str = "`ord(x)` and the interpolation: no service of the runtime computes `ord`, and the runtime has no heap for the string the interpolation builds";
const ANNOTATIONS: &str =
    "a type annotation other than `int` (`string`, `int?`): outside the slice";
const CONVERSIONS: &str = "the conversions `int(..)`, `str(..)` and `type(..)` are outside the slice: no service of the runtime composes their result or their error (`float(x)` of an int or of a string literal translates, slice R1d)";
const LISTS: &str = "a list literal and the operations on lists are outside the slice";
const DICTS: &str = "dict literals and the operations on dicts are outside the slice";
const TYPE_ERROR: &str = "a static type error: the program has no well-typed module";
const PARSE_ERROR: &str = "a parse error: the parser refuses the program before Typed IR";
const CLASSES: &str =
    "a class and its instances go through the dynamic operations, outside the slice";
const FUNCTIONS_AS_VALUES: &str = "a function used as a value goes through the dynamic call and function-local slots, outside the slice";
const RAISE_TRY: &str =
    "`raise` and `try` need R10 and R14, not part of the minimal runtime of this slice";
const RANGE: &str = "the range literal: no Typed IR instruction and no lowering rule at this commit (card AZ-0064: the compiled lane is not touched; the lowering belongs to ABI v2, AZ-0066)";

/// The L0 cases the driver refuses, with the reason.
const REFUSED_L0: &[(&str, &str)] = &[
    (
        "fn_arity_error",
        "the interpreter raises `wrong number of arguments` at run time; a static call of Typed IR carries the arity of its declaration, so this program has no module",
    ),
    (
        "fn_call_before_definition",
        "calls a function before its definition: a name not defined yet, so no well-typed module",
    ),
    (
        "fn_call_undefined",
        "calls a function that is never defined: no well-typed module",
    ),
    ("int_add_type_error", TYPE_ERROR),
    (
        "int_hex_prefix_is_not_a_literal",
        "a hex prefix that is not a literal: the program fails before Typed IR",
    ),
    (
        "int_literal_out_of_range",
        "a literal outside the range of int: a lex error, so no module",
    ),
    (
        "int_min_literal_out_of_range",
        "a literal outside the range of int: a lex error, so no module",
    ),
    (
        "syntax_async_await",
        "`async` and `await` are outside the slice",
    ),
    (
        "syntax_augmented_assignment",
        "the concatenation of strings with `+=`, outside the slice",
    ),
    ("syntax_class", CLASSES),
    ("syntax_closure", FUNCTIONS_AS_VALUES),
    ("syntax_first_class_functions", FUNCTIONS_AS_VALUES),
    (
        "syntax_fn_default_and_named_arguments",
        "a call that omits a default argument or names its arguments: no lowering rule, outside the slice",
    ),
    (
        "syntax_import",
        "`import` and the modules it names are outside the slice",
    ),
    ("syntax_inheritance", CLASSES),
    ("syntax_lambda", FUNCTIONS_AS_VALUES),
    (
        "syntax_logical_operator_values",
        "string and null constants with `and`, `or`, `not`: dynamic operations outside the slice",
    ),
    ("syntax_match_literal", "`match` is outside the slice"),
    (
        "syntax_membership_and_identity",
        "`in` and `is` need lists and the dynamic operations, outside the slice",
    ),
    (
        "syntax_nested_functions",
        "a nested function reads the local of the enclosing function: a function-local slot, outside the slice",
    ),
    (
        "syntax_null_coalesce",
        "`??` needs null: `const.none` is outside the slice",
    ),
    (
        "syntax_pipeline",
        "`import`, a list literal, a lambda and the pipeline: function values and lists, outside the slice",
    ),
    ("syntax_type_annotations", ANNOTATIONS),
];

/// The L1 cases the driver refuses, with the reason.
const REFUSED_L1: &[(&str, &str)] = &[
    ("bool_eq_int_type_error", TYPE_ERROR),
    ("booleans", LISTS),
    ("dict_missing_key", DICTS),
    ("dict_multi_key_lookups", DICTS),
    ("dicts", DICTS),
    ("for_dict", DICTS),
    ("for_list", LISTS),
    ("for_not_iterable", TYPE_ERROR),
    ("for_range", RANGE),
    ("for_string", STRINGS_BUILT),
    ("for_tuple", "tuples are outside the slice"),
    ("list_filter", LISTS),
    ("list_filter_predicate_error", LISTS),
    ("list_index_out_of_range", LISTS),
    ("list_index_type_error", LISTS),
    ("list_map", LISTS),
    ("list_map_callee_error", LISTS),
    ("list_map_not_callable", LISTS),
    ("lists", LISTS),
    ("null_eq_type_error", TYPE_ERROR),
    ("null_value", "`null` needs `const.none`, outside the slice"),
    ("parse_adjacent_literals", PARSE_ERROR),
    ("parse_chained_comparison", PARSE_ERROR),
    ("parse_type_before_name", PARSE_ERROR),
    ("range_literal", RANGE),
    ("range_literal_empty", RANGE),
    ("range_literal_max_int", RANGE),
    ("range_literal_size_limit", RANGE),
    ("range_literal_type_error", RANGE),
    ("removed_def", "a removed keyword: a parse error"),
    ("removed_false", "a removed keyword: a parse error"),
    ("removed_fn_without_parens", PARSE_ERROR),
    ("removed_none", "a removed keyword: a parse error"),
    (
        "removed_none_capitalised",
        "a removed keyword: a parse error",
    ),
    ("removed_params_without_parens", PARSE_ERROR),
    ("removed_true", "a removed keyword: a parse error"),
    ("slice_bound_type_error", LISTS),
    ("slice_empty", LISTS),
    ("slice_list", LISTS),
    ("slice_operand_type_error", LISTS),
    ("slice_step_zero", LISTS),
    ("slice_string", STRINGS_BUILT),
    ("string_add_type_error", TYPE_ERROR),
    ("string_concat_repeat", STRINGS_BUILT),
    ("string_escape_above_range", STRING_LEX_ERROR),
    ("string_escape_forms", STRING_BUILTINS),
    ("string_escape_non_hex_digit", STRING_LEX_ERROR),
    ("string_escape_short_digits", STRING_LEX_ERROR),
    ("string_escape_surrogate", STRING_LEX_ERROR),
    ("string_index", STRINGS_BUILT),
    ("string_interpolation", STRINGS_BUILT),
    ("syntax_destructure_dict", DICTS),
    ("syntax_destructure_list", LISTS),
    ("syntax_dict_attribute_access", DICTS),
    ("syntax_list_append", LISTS),
    ("syntax_multiline_brackets", LISTS),
    ("syntax_multiline_string", STRINGS_BUILT),
    ("syntax_raise_try_finally", RAISE_TRY),
    ("syntax_range_step", RANGE),
    ("syntax_rest_destructure", LISTS),
    ("syntax_string_methods", STRINGS_BUILT),
    ("syntax_type_and_conversion", CONVERSIONS),
    ("try_catch_runtime_error", RAISE_TRY),
    ("try_catch_uncaught_error", RAISE_TRY),
    ("tuple_eq_type_error", TYPE_ERROR),
    ("tuple_index_out_of_range", "tuples are outside the slice"),
    ("tuples", "tuples are outside the slice"),
];

/// `crates/azro-cli/tests/compat/L1`, the next to the directory of L0.
fn l1_dir() -> PathBuf {
    corpus_dir().with_file_name("L1")
}

/// The names of the `.az` cases of a directory.
fn cases(dir: &Path) -> BTreeSet<String> {
    let entries =
        std::fs::read_dir(dir).unwrap_or_else(|error| panic!("{}: {error}", dir.display()));
    entries
        .map(|entry| entry.expect("an entry of the corpus").file_name())
        .map(|name| name.to_string_lossy().into_owned())
        .filter_map(|name| name.strip_suffix(".az").map(str::to_owned))
        .collect()
}

fn names<'a>(list: &[(&'a str, &'a str)]) -> BTreeSet<&'a str> {
    let set: BTreeSet<&str> = list.iter().map(|(name, _)| *name).collect();
    assert_eq!(
        set.len(),
        list.len(),
        "a case is listed twice in the inventory"
    );
    set
}

#[test]
fn every_case_of_the_corpus_is_accepted_or_refused_exactly_once() {
    let l0 = cases(&corpus_dir());
    let l1 = cases(&l1_dir());
    let accepted: BTreeSet<&str> = fixtures().iter().map(|(name, _)| *name).collect();
    let refused_l0 = names(REFUSED_L0);
    let refused_l1 = names(REFUSED_L1);
    let source_only = names(SOURCE_ONLY_L0);
    let source_only_l1 = names(SOURCE_ONLY_L1);
    let accepted_cases = accepted.iter().filter(|name| l0.contains(**name)).count();
    assert_eq!(
        refused_l0.len() + source_only.len(),
        l0.len() - accepted_cases,
        "L0: every case without a fixture is refused or accepted from source"
    );
    assert_eq!(
        refused_l1.len() + source_only_l1.len(),
        l1.len(),
        "L1: every case is refused or accepted from source"
    );

    for (name, _) in REFUSED_L0 {
        assert!(l0.contains(*name), "{name} is not a case of L0");
        assert!(!accepted.contains(*name), "{name} has a fixture");
    }
    for (name, _) in SOURCE_ONLY_L0 {
        assert!(l0.contains(*name), "{name} is not a case of L0");
        assert!(!accepted.contains(*name), "{name} has a fixture");
        assert!(
            !refused_l0.contains(*name),
            "{name} is refused and accepted from source"
        );
    }
    for (name, _) in SOURCE_ONLY_L1 {
        assert!(l1.contains(*name), "{name} is not a case of L1");
        assert!(!accepted.contains(*name), "{name} has a fixture");
        assert!(
            !refused_l1.contains(*name),
            "{name} is refused and accepted from source"
        );
    }
    for (name, _) in REFUSED_L1 {
        assert!(l1.contains(*name), "{name} is not a case of L1");
        assert!(!accepted.contains(*name), "{name} has a fixture");
    }
    for (dir, other) in [(&l0, &refused_l1), (&l1, &refused_l0)] {
        for case in dir {
            let count = usize::from(accepted.contains(case.as_str()))
                + usize::from(refused_l0.contains(case.as_str()))
                + usize::from(refused_l1.contains(case.as_str()))
                + usize::from(source_only.contains(case.as_str()))
                + usize::from(source_only_l1.contains(case.as_str()));
            assert_eq!(count, 1, "{case} is classified {count} times");
            assert!(
                !other.contains(case.as_str()),
                "{case} is inventoried in the other level of the corpus"
            );
        }
    }
    for (list, dir) in [
        (REFUSED_L0, &l0),
        (REFUSED_L1, &l1),
        (SOURCE_ONLY_L0, &l0),
        (SOURCE_ONLY_L1, &l1),
    ] {
        for (name, reason) in list {
            assert!(dir.contains(*name), "{name} is not a case of the corpus");
            assert!(
                reason.len() > 20,
                "{name}: its reason must name the rule or the stage: {reason:?}"
            );
        }
    }
    println!(
        "accepted {} ({} cases of L0 and the fixtures `slice_str_literal` and `stack_overflow`, which have no corpus case); refused {} of L0 and {} of L1; accepted from source {} of L0 and {} of L1",
        accepted.len(),
        accepted_cases,
        refused_l0.len(),
        refused_l1.len(),
        source_only.len(),
        source_only_l1.len()
    );
}

/// The reasons of the inventory, with the cases they cover: the summary the
/// handoff of AZ-0107 gives to AZ-0066.
#[test]
fn the_refused_cases_group_by_their_cause() {
    let mut causes: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for list in [REFUSED_L0, REFUSED_L1] {
        for (name, reason) in list {
            causes.entry(reason).or_default().push(name);
        }
    }
    for (reason, cases) in &causes {
        assert!(!cases.is_empty());
        println!("{} case(s): {reason} ({})", cases.len(), cases.join(", "));
    }
    assert!(
        causes.contains_key(RANGE),
        "the range literal is inventoried"
    );
    assert_eq!(
        causes.get(RANGE).map_or(0, |cases| cases.len()),
        7,
        "the range literal and its loops"
    );
}
