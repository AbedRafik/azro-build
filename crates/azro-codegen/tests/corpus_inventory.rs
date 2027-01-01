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
//! [`SOURCE_ONLY_L1`], which `source_to_native.rs` runs); [`ADMITTED_L0`]
//! holds a case the translation admits although the corpus records another
//! run; every other case is refused.
//!
//! A refused case carries one [`Reason`]: the construct the diagnostic of
//! the native entry names today (the rule of `src/lower.rs` or of the
//! translation that refuses it, or the stage that stops the program: the
//! lexer, the parser, a static error), what lifts the refusal, and the
//! position of that diagnostic. One test per reason binds the record to the
//! diagnostic the native entry produces, on the cases of the corpus and on
//! a program written for the construct: a diagnostic that moves or changes
//! fails the test of its reason, so the record follows the compiler.
//!
//! The lists are data for the growth of the compiled surface (AZ-0066): a
//! new case of the corpus must be added to one of them.

mod common;

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

use azro_codegen::SourceError;

use common::source;
use common::{corpus_dir, fixtures};

/// The cases of L0 the native entry compiles from source (slice R1b) and the
/// driver does not run yet: each waits for its hand-built fixture.
pub const SOURCE_ONLY_L0: &[(&str, &str)] = &[
    (
        "syntax_null_coalesce",
        "accepted from source by the native entry (AZ-0170): `??` is a null test through `kind.test` and never a truthiness",
    ),
    (
        "syntax_type_annotations",
        "accepted from source by the native entry (AZ-0208, AZ-0216): the annotations `string` and `int?` on a `let` at the top level; `??` gives its right operand",
    ),
    (
        "fn_return",
        "accepted from source by the native entry (slice R1b): a str crosses a block edge or a function boundary as its box; the driver waits for a hand-built fixture",
    ),
    (
        "if_elif_else",
        "accepted from source by the native entry (slice R1b): a str crosses a block edge or a function boundary as its box; the driver waits for a hand-built fixture",
    ),
    (
        "syntax_class",
        "accepted from source by the native entry (AZ-0158): a class declared at the top level is a managed object over its static descriptor, its methods are functions of the module called through the instance, and an attribute of an instance is an element of the instance; the driver waits for its hand-built fixture",
    ),
    (
        "syntax_inheritance",
        "accepted from source by the native entry (AZ-0161): the two methods of the case return an interpolated string, whose part `self.name` is spelled through R51 and joined through R18; the driver waits for its hand-built fixture",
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
    (
        "syntax_augmented_assignment",
        "accepted from source by the native entry (slice 3): `+=` on a str builds the string on the managed heap through R18, prints it through R3 and releases its handle on the exit; the driver waits for a hand-built fixture",
    ),
    (
        "syntax_first_class_functions",
        "accepted from source by the native entry (AZ-0066, slice 1): a function as a value, a lambda without captures and a call through a value, through `fn.ref`, the dynamic entries and R13; the driver waits for its hand-built fixture",
    ),
    (
        "syntax_closure",
        "accepted from source by the native entry (AZ-0066, slice 2): a lambda that captures a parameter of its enclosing function lifts with an environment on the managed heap, is returned and is called after its frame ended, through `fn.closure`, R39, R40 and R13; the driver waits for its hand-built fixture",
    ),
    (
        "mem_explicit_probe",
        "accepted from source by the native entry (AZ-0145, slice 1b): a `mem explicit` function is translated with its ownership analysis and its releases follow the plan of the analysis through R20 and R21; the driver waits for a hand-built fixture",
    ),
    (
        "syntax_membership_and_identity",
        "accepted from source by the native entry (AZ-0099, slice 4e): `in` on a list through R33, `in` on a string through R36, `in` on a dict through R32, `is` and `is not` through R34; the driver waits for a hand-built fixture",
    ),
    (
        "syntax_import",
        "accepted from source by the native entry (AZ-0121, slice 1): the four import forms of `math` bind their names, `math.sqrt` is `i2f` then `fsqrt` and `math.pi()` is a constant; the driver waits for a hand-built fixture",
    ),
    (
        "syntax_pipeline",
        "accepted from source by the native entry (AZ-0166): `x |> f` and `xs |> list.sum` are the calls `f(x)` and `list.sum(xs)`, a static call, the dynamic call R13 or the loop of the sum; the driver waits for its hand-built fixture",
    ),
    (
        "syntax_lambda",
        "accepted from source by the native entry (AZ-0167): a lambda with a default value lifts with the helper of its default, which the call through its value evaluates before R13 receives the full positional list; the driver waits for its hand-built fixture",
    ),
    // A function defined inside a function (AZ-0168).
    (
        "syntax_nested_functions",
        "accepted from source by the native entry (AZ-0168): a function defined inside a function lifts into a function of the module as a lambda is built; the locals of the enclosing function it reads are captured by value where it is defined, in the environment a `fn.closure` builds, and the call of its name goes through the dynamic call R13; the driver waits for its hand-built fixture",
    ),
    // A `match` statement with literal arms and an `else` (AZ-0169).
    (
        "syntax_match_literal",
        "accepted from source by the native entry (AZ-0169): a `match` lowers as a chain of comparisons on one evaluated subject, each arm compared with its literal through `==` and joined as an `if` is; the driver waits for its hand-built fixture",
    ),
    // The truthiness of a `str` (AZ-0213).
    (
        "syntax_logical_operator_values",
        "accepted from source by the native entry (AZ-0213): `and`, `or` and `not` on a `str` take its truthiness, `len != 0`, decided once in the condition of the translation and lowered as one comparison; the driver waits for its hand-built fixture",
    ),
    // The three forms of a `match` (AZ-0217), recorded from the rule of the reference.
    (
        "syntax_match_guard",
        "accepted from source by the native entry (AZ-0217): a guard on an arm is an `if` nested in the arm, read once its pattern matched; the driver waits for its hand-built fixture",
    ),
    (
        "syntax_match_or_pattern",
        "accepted from source by the native entry (AZ-0217): several patterns of an arm are a disjunction of comparisons on the one evaluated subject, joined in a block of decision before the body; the driver waits for its hand-built fixture",
    ),
    (
        "syntax_match_wildcard",
        "accepted from source by the native entry (AZ-0217): the wildcard `_` matches anything and, without a guard, is the last arm and lowers as `else`; the driver waits for its hand-built fixture",
    ),
    (
        "syntax_match_wildcard_guard",
        "accepted from source by the native entry (AZ-0217): the wildcard with a guard is the join of the guard alone, the arms after it running when the guard is false; the driver waits for its hand-built fixture",
    ),
];

/// The cases of L1 the native entry compiles from source (slice R1d: the
/// floats; slice R1e: the strings compared and printed) and the driver does not run yet: each waits for a hand-built
/// fixture.
pub const SOURCE_ONLY_L1: &[(&str, &str)] = &[
    (
        "null_value",
        "accepted from source by the native entry (AZ-0170): the literal prints `null`, `is null` is a `kind.test`",
    ),
    (
        "null_eq_type_error",
        "accepted from source by the native entry (AZ-0212): `==` on two nulls stops through R35 with the recorded type error",
    ),
    ("for_dict", "the loop over a dict (AZ-0165)"),
    (
        "nullable_narrowing",
        "the narrowing of `int?` by `is null` and `??`",
    ),
    (
        "nullable_result",
        "a function annotated `int?` returns the null on purpose",
    ),
    (
        "nullable_default",
        "a parameter annotated `int?` takes the null as its default",
    ),
    (
        "for_string",
        "the loop over a string: inside a function (AZ-0164) and at the top level of a file (AZ-0178)",
    ),
    (
        "syntax_type_and_conversion",
        "the conversions of the built-ins (AZ-0165)",
    ),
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
    (
        "lists",
        "accepted from source by the native entry (AZ-0099, slice 4b): the list literal, the index from the start and the end, the length, the assignment to an index and a nested list through R23 to R27; the driver waits for a hand-built fixture",
    ),
    (
        "tuples",
        "accepted from source by the native entry (AZ-0159): the tuple literal builds its container through R45 and prints it through R3; a read by an index goes through R25 and `len` through R24; the driver waits for a hand-built fixture",
    ),
    (
        "tuple_eq_type_error",
        "accepted from source by the native entry (AZ-0159): the equality of two tuples is refused at run time by R35 with the recorded text; the driver waits for a hand-built fixture",
    ),
    (
        "tuple_index_out_of_range",
        "accepted from source by the native entry (AZ-0159): a read past the end of a tuple raises the error 17 through R25 with the recorded text; the driver waits for a hand-built fixture",
    ),
    (
        "tuple_membership",
        "accepted from source by the native entry (AZ-0159, the decision (472)): `in` on a tuple goes through R33, which reads a tuple as a list, and a tuple inside a list compares by its elements through the walk of R33 and R35; the driver waits for a hand-built fixture",
    ),
    (
        "list_append",
        "accepted from source by the native entry (AZ-0099, slice 4b): `append` on a list literal through R27; the driver waits for a hand-built fixture",
    ),
    (
        "for_list",
        "accepted from source by the native entry (AZ-0099, slice 4c): the loop over a list reads its count once through R24 and each element once through R25; the driver waits for a hand-built fixture",
    ),
    (
        "for_tuple",
        "accepted from source by the native entry (AZ-0159): the loop over a tuple literal reads its count once through R24 and each element once through R25, as the loop over a list does; the driver waits for a hand-built fixture",
    ),
    (
        "list_argument",
        "accepted from source by the native entry (AZ-0099, slice 4c): a list passed to a function keeps the handle of its caller (D-C10); the driver waits for a hand-built fixture",
    ),
    (
        "list_return",
        "accepted from source by the native entry (AZ-0099, slice 4c): a list returned by a function transfers its release to the caller (D-C10); the driver waits for a hand-built fixture",
    ),
    (
        "list_return_chain",
        "accepted from source by the native entry (AZ-0099, slice 4c): a list returned through two functions transfers its release at each level; the driver waits for a hand-built fixture",
    ),
    (
        "list_return_owned",
        "accepted from source by the native entry (AZ-0099, slice 4c): a list the caller owns and gets back is not taken twice; the driver waits for a hand-built fixture",
    ),
    (
        "list_return_received",
        "accepted from source by the native entry (AZ-0099): a list a function received and got back from a callee without keeping it is not taken, its release stays with its owner; the driver waits for a hand-built fixture",
    ),
    (
        "list_return_branch",
        "accepted from source by the native entry (AZ-0099): a list returned on one exit of a callee and replaced on another, received by that callee, is taken only when it was built; the driver waits for a hand-built fixture",
    ),
    (
        "list_return_element",
        "accepted from source by the native entry (AZ-0099): a function that returns an element or a scalar boxes the scalar at its ret, where it declares a box; the driver waits for a hand-built fixture",
    ),
    (
        "list_element_type_error",
        "accepted from source by the native entry (AZ-0099): an element of another kind beside a scalar stops the program with the type error R16 records; the driver waits for a hand-built fixture",
    ),
    (
        "list_return_loop",
        "accepted from source by the native entry (AZ-0099, slice 4c): a list built through 100000 appends in a loop reaches the caller whole; the driver waits for a hand-built fixture",
    ),
    (
        "list_return_error",
        "accepted from source by the native entry (AZ-0099, slice 4c): a callee that built a list and returns on an error releases its handles; the driver waits for a hand-built fixture",
    ),
    (
        "list_index_out_of_range",
        "accepted from source by the native entry (AZ-0099, slice 4b): an index past the end raises the error 17 of R25 with the recorded text; the driver waits for a hand-built fixture",
    ),
    (
        "list_index_type_error",
        "accepted from source by the native entry (AZ-0099, slice 4b): a float index is checked by R16 before R25 and raises the recorded text; the driver waits for a hand-built fixture",
    ),
    (
        "syntax_multiline_brackets",
        "accepted from source by the native entry (AZ-0099, slice 4b): line breaks and a trailing comma inside a list literal; the driver waits for a hand-built fixture",
    ),
    (
        "dicts",
        "accepted from source by the native entry (AZ-0099, slice 4d): the dict literal, the read by a key, the length, the store by a key, the membership of a key, integer keys and a nested lookup through R28 to R32; the driver waits for a hand-built fixture",
    ),
    (
        "dict_missing_key",
        "accepted from source by the native entry (AZ-0099, slice 4d): an absent key raises the error 18 of R30 with the recorded text; the driver waits for a hand-built fixture",
    ),
    (
        "dict_multi_key_lookups",
        "accepted from source by the native entry (AZ-0099, slice 4d): several keys read by name, the membership, the length, a replaced value and a sum of reads; the driver waits for a hand-built fixture",
    ),
    (
        "syntax_dict_attribute_access",
        "accepted from source by the native entry (AZ-0099, slice 4d): the attribute of a dict is the read of its key; the driver waits for a hand-built fixture",
    ),
    (
        "lists_equality",
        "accepted from source by the native entry (AZ-0099, slice 4e): `==` on two lists is the equality element by element of R35; the driver waits for a hand-built fixture",
    ),
    (
        "dict_argument",
        "accepted from source by the native entry (AZ-0099, slice 4d): a dict passed to a function keeps the handle of its caller (D-C10); the driver waits for a hand-built fixture",
    ),
    (
        "dict_return",
        "accepted from source by the native entry (AZ-0099, slice 4d): a dict returned by a function transfers its release to the caller (D-C10); the driver waits for a hand-built fixture",
    ),
    (
        "dict_unhashable_key",
        "accepted from source by the native entry (AZ-0099, the conditions of VERIFY-53): a key of a refused kind raises the error 8 of R31 with the recorded text; the driver waits for a hand-built fixture",
    ),
    (
        "dict_key_type_error",
        "accepted from source by the native entry (AZ-0099, the conditions of VERIFY-53): a `str` key on a value that is no dict stops the program with the type error `expected int, got str` (the dispatch on the kind byte of the box sends a list value to the index read as an int; a value of a kind the language does not index gives `<kind> does not support indexing` through R37, AZ-0099, TYPES-19); the driver waits for a hand-built fixture",
    ),
    (
        "dict_return_owned",
        "accepted from source by the native entry (AZ-0099, slice 4d): a dict the caller owns and gets back keeps the release of the caller; the driver waits for a hand-built fixture",
    ),
    (
        "list_map",
        "accepted from source by the native entry (AZ-0121, slice 2): `import list` binds `map`, `filter` and `sum`; `list.map(xs, f)` is the form `list.map` of `xs.map(f)` through R38, and `[1, 2, 3] |> list.map(f)` is `list.map(xs, f)`; the driver waits for its hand-built fixture",
    ),
    (
        "list_filter",
        "accepted from source by the native entry (AZ-0121, slice 2): `list.filter(xs, f)` is the form `list.filter` of `xs.filter(f)` through R38, and the case runs against its recording: its second line (`[0, \"\", \"a\", null, 7] |> list.filter(x => x)`) answers `['a', 7]` since a parameter of a lambda without annotation has the type `dynamic`, a box of any kind that the identity gives back as it is (AZ-0066, TYPES-23); the driver waits for its hand-built fixture",
    ),
    (
        "list_map_not_callable",
        "accepted from source by the native entry (AZ-0121, slice 2): `list.map([1], 5)` boxes the callback and R38 refuses it before any element is read with the error 11; the driver waits for its hand-built fixture",
    ),
    (
        "list_map_callee_error",
        "accepted from source by the native entry (AZ-0121, slice 2): an error of the function of `list.map` ends the call and keeps the output of the calls that ran; the driver waits for its hand-built fixture",
    ),
    (
        "list_filter_predicate_error",
        "accepted from source by the native entry (AZ-0121, slice 2): an error of the predicate of `list.filter` ends the call and keeps the output of the calls that ran; the driver waits for its hand-built fixture",
    ),
    (
        "syntax_list_append",
        "accepted from source by the native entry (AZ-0121, slice 2): `list.sum(xs)` is a loop over the list through R24 and R25 on a list of numbers; the driver waits for its hand-built fixture",
    ),
    (
        "list_method_map",
        "accepted from source by the native entry (AZ-0066, slice 1): `xs.map(f)` calls the callback once per element through R38, with a named function or a lambda; the driver waits for a hand-built fixture",
    ),
    (
        "list_method_filter",
        "accepted from source by the native entry (AZ-0066, slice 1): `xs.filter(f)` keeps the elements whose callback answers a truthy value, through R38; the driver waits for a hand-built fixture",
    ),
    (
        "list_method_map_error",
        "accepted from source by the native entry (AZ-0066, slice 1): an error of the callback of `xs.map(f)` ends the call and keeps the output of the calls that ran; the driver waits for a hand-built fixture",
    ),
    (
        "list_method_identity",
        "accepted from source by the native entry (AZ-0066, slice 1): an error of the callback of `xs.map(f)` ends the call and keeps the output of the calls that ran; the driver waits for a hand-built fixture",
    ),
    (
        "list_method_filter_identity",
        "accepted from source by the native entry (AZ-0066, slice 1): an error of the callback of `xs.map(f)` ends the call and keeps the output of the calls that ran; the driver waits for a hand-built fixture",
    ),
    (
        "function_value_print",
        "accepted from source by the native entry (AZ-0066, slice 1): an error of the callback of `xs.map(f)` ends the call and keeps the output of the calls that ran; the driver waits for a hand-built fixture",
    ),
    (
        "function_value_print_nested",
        "accepted from source by the native entry (AZ-0187): a nested function printed as a value writes its source name; its recording is written from the reference",
    ),
    (
        "for_range",
        "accepted from source by the native entry (AZ-0066): a range is a list of integers built at run time by `list.new` and a walk of `list.append`, and the loop over it reads that list; the driver waits for its hand-built fixture",
    ),
    (
        "range_literal",
        "accepted from source by the native entry (AZ-0066): a range is a list of integers built at run time by `list.new` and a walk of `list.append`, and the loop over it reads that list; the driver waits for its hand-built fixture",
    ),
    (
        "range_literal_empty",
        "accepted from source by the native entry (AZ-0066): a range is a list of integers built at run time by `list.new` and a walk of `list.append`, and the loop over it reads that list; the driver waits for its hand-built fixture",
    ),
    (
        "range_literal_max_int",
        "accepted from source by the native entry (AZ-0066): a range is a list of integers built at run time by `list.new` and a walk of `list.append`, and the loop over it reads that list; the driver waits for its hand-built fixture",
    ),
    (
        "range_literal_size_limit",
        "accepted from source by the native entry (AZ-0066): a range is a list of integers built at run time by `list.new` and a walk of `list.append`, and the loop over it reads that list; the driver waits for its hand-built fixture",
    ),
    (
        "range_literal_type_error",
        "accepted from source by the native entry (AZ-0066): a range is a list of integers built at run time by `list.new` and a walk of `list.append`, and the loop over it reads that list; the driver waits for its hand-built fixture",
    ),
    (
        "syntax_range_step",
        "accepted from source by the native entry (AZ-0066): a range is a list of integers built at run time by `list.new` and a walk of `list.append`, and the loop over it reads that list; the driver waits for its hand-built fixture",
    ),
    (
        "slice_bound_type_error",
        "accepted from source by the native entry (AZ-0066): a slice of a list is a new list built at run time by `list.new`, the bounds settled through `list.len`, and a walk of `list.get` and `list.append`; a bound of another kind than `int` reaches R16 at run time and stops the program with the recorded type error; the driver waits for its hand-built fixture",
    ),
    (
        "slice_empty",
        "accepted from source by the native entry (AZ-0066): a slice of a list is a new list built at run time by `list.new`, the bounds settled through `list.len`, and a walk of `list.get` and `list.append`; a bound out of range is clamped; the driver waits for its hand-built fixture",
    ),
    (
        "slice_list",
        "accepted from source by the native entry (AZ-0066): a slice of a list is a new list built at run time by `list.new`, the bounds settled through `list.len`, and a walk of `list.get` and `list.append`, with a negative bound counting from the end and a step that may be negative; the driver waits for its hand-built fixture",
    ),
    (
        "syntax_destructure_dict",
        "accepted from source by the native entry (AZ-0156): a dict pattern binds each name through `dict.get` by its key; the driver waits for its hand-built fixture",
    ),
    (
        "syntax_destructure_list",
        "accepted from source by the native entry (AZ-0156): a list pattern binds each name through `list.get` at its index, on a list literal or a tuple literal whose count the translation checks; the driver waits for its hand-built fixture",
    ),
    (
        "syntax_rest_destructure",
        "accepted from source by the native entry (AZ-0156): the rest of a list pattern is a new list built at run time by `list.new`, the length read through `list.len`, and a walk of `list.get` and `list.append`; the driver waits for its hand-built fixture",
    ),
    // The error text (AZ-0157): the body of a `try` is a lifted function
    // called through a guarded call; `catch` reads the text of the error
    // through R42 and a `raise` goes through R44.
    (
        "syntax_raise_try_finally",
        "accepted from source by the native entry (AZ-0157): the body of the `try` is lifted into a function the statement calls through a guarded call, `catch` takes the text of the error through R42 and `finally` runs on both paths; the driver waits for its hand-built fixture",
    ),
    (
        "try_catch_runtime_error",
        "accepted from source by the native entry (AZ-0157): an error of the lifted body reaches the `catch` block, which reads the code and takes the text of the error through R42; the driver waits for its hand-built fixture",
    ),
    (
        "try_catch_uncaught_error",
        "accepted from source by the native entry (AZ-0157): a `try` without an error skips its `catch` block, and the error raised after the statement ends the program with its recorded text and status; the driver waits for its hand-built fixture",
    ),
    // The interpolated string (AZ-0161): the reason `STRING_INTERPOLATION`
    // left the inventory with its last two cases.
    (
        "string_interpolation",
        "accepted from source by the native entry (AZ-0161): an interpolated string is built at run time, a literal part a `const.str`, a part the translation knows to be a string its own box, any other part spelled through R51, joined through R18; the driver waits for its hand-built fixture",
    ),
    (
        "string_concat_repeat",
        "accepted from source by the native entry (AZ-0164): the repetition of a string with `*` builds `str.repeat` over the heap of AZ-0099; the concatenations are served since AZ-0140",
    ),
    (
        "string_index",
        "accepted from source by the native entry (AZ-0164): the index of a string is `str.get` and `len` of a string is `str.len`, in Unicode scalar values over the heap of AZ-0099",
    ),
    (
        "slice_string",
        "accepted from source by the native entry (AZ-0164): a slice of a string is `str.slice`, the bounds settled on the length read through R54 as a slice of a list is (AZ-0066)",
    ),
    (
        "syntax_multiline_string",
        "accepted from source by the native entry (AZ-0164): the literal that spans lines prints, and `len` of it is `str.len`",
    ),
    (
        "slice_step_zero",
        "accepted from source by the native entry (AZ-0155): a step of zero ends the path with `raise.err` of the code 9 and `value error: slice step cannot be zero`, restored through R43 after the bounds were read; the driver waits for its hand-built fixture",
    ),
    (
        "slice_string_step_zero",
        "accepted from source by the native entry (AZ-0180): a step of zero of a slice of a string is no longer refused by name; the slice translates to one `str.slice` and R53 raises the code 9, `value error: slice step cannot be zero`, at run time, after the bounds were evaluated, as the slice of a list does",
    ),
    // The five methods of a string (AZ-0171): the reason `METHOD_CALL` left the
    // inventory with its last case.
    (
        "syntax_string_methods",
        "accepted from source by the native entry (AZ-0171): `upper` is `str.upper` through R60, `split` on a separator `str.split` through R61, `find` `str.find` through R62 in scalar values, `contains` the membership `dyn.binop AZOP_IN` of the part in the string, which R36 answers, and `repeat` the `str.repeat` of R55",
    ),
    // The equality of two `bool`s (AZ-0209): the reason `EQ_ON_BOOL` left the
    // inventory with its last case.
    (
        "booleans",
        "accepted from source by the native entry (AZ-0209): `==` and `!=` on two `bool`s build the rows `beq` and `bne`, as `not` does; a `bool` beside a value of another kind stays refused by name (`bool_eq_int_type_error`), a static error of the contract",
    ),
    (
        "fn_closure_counter",
        "accepted from source by the native entry (AZ-0186): a nested function mutates the list its enclosing function holds; a store of a name in a nested function binds a local of its own call",
    ),
    (
        "syntax_fn_default_and_named_arguments",
        "accepted from source by the native entry (AZ-0194): a default value of a parameter and keyword arguments at a call (AZ-0167) on parameters annotated `str`; a parameter without annotation is typed `int` (D0025), which refused the case; the recording is the run of the same program",
    ),
    (
        "default_value_unnamed_callee",
        "accepted from source by the native entry (AZ-0193): a default is bound by the compiler at a call of a function it can name alone; through a parameter the arguments go as written to R13, which raises the error 12, `wrong number of arguments: expected 2, got 1`, after the line the call by name printed",
    ),
    (
        "len_index_captured_string",
        "accepted from source by the native entry (AZ-0200): `len` and the index on a value typed `dynamic` take the string forms when the translation proves it a string box on every path, a join of two string boxes and a `str` parameter captured by a lambda or by a nested function, and are refused by name with the cause otherwise",
    ),
    // A function annotated `-> str` returns an interpolation (AZ-0199).
    (
        "fn_str_result_interpolation",
        "accepted from source by the native entry (AZ-0199): a computed string is returned by a `-> str` function, the verifier admitting the `dynamic` box at its `ret` when the string analysis proves it; its recording is `Hello, Ann` and its status is `ok`",
    ),
    // A module-level string in functions (AZ-0203).
    (
        "string_module_binding_functions",
        "accepted from source by the native entry (AZ-0203): rule 9 of the string plan proves the box a module-level slot holds from the stores of the module, so a function concatenates it, compares it, gives it to a `str` parameter and returns it; its recording is `abcd`, `true`, `abc`, `abc` and its status is `ok`",
    ),
    (
        "string_module_binding",
        "accepted from source by the native entry (AZ-0201): a module-level binding that holds a string is a string to every function; `len`, the index, the slice, `upper`, `find`, the membership and the loop take the string forms on the box of the binding, as at the top level",
    ),
    (
        "string_module_built_binding",
        "accepted from source by the native entry (AZ-0204): a concatenation, a repetition and an interpolation bound at the top level are strings the module body built and published; a function reads them as strings, its services and its loop against its recording",
    ),
    (
        "string_escape_forms",
        "accepted from source by the native entry (AZ-0325): `ord(s)` is the code point of the first scalar value of the string through R63, so the six escape forms and the characters they name answer the recording; the case runs against its recording",
    ),
    (
        "builtin_chr_hex",
        "accepted from source by the native entry (AZ-0342): `chr(n)` is the string of the UTF-8 encoding of the code point through R64 and `hex(n)` is `0x` and the lowercase hexadecimal of the magnitude through R65, a negative int with a leading `-`; its recording is written from that contract and not from a run of the retired interpreter, whose `hex` of a negative int was its two's complement; the case runs against its recording",
    ),
];

/// The case `default_value_unnamed_callee` (AZ-0193, the decision (549)): a
/// case of L1 the native entry compiles from source, accepted once and
/// refused by no list; its recording is written from the error path of R13:
/// the line printed by the call by name, then the golden line of the error
/// 12, `error <text>`, which the program prints as `error: <text>` with the
/// status 1. The native run of `source_to_native.rs` is the proof.
#[test]
fn the_case_of_a_default_through_an_unnamed_callee_is_a_case_of_l1_accepted_once() {
    let case = "default_value_unnamed_callee";
    let l1 = l1_dir();
    assert!(cases(&l1).contains(case), "{case} is a case of L1");
    assert!(
        !cases(&corpus_dir()).contains(case),
        "{case} is in no list of L0"
    );
    assert!(
        source::ACCEPTED_L1.contains(&case),
        "{case} is in `ACCEPTED_L1`"
    );
    assert_eq!(
        SOURCE_ONLY_L1
            .iter()
            .filter(|(name, _)| *name == case)
            .count(),
        1,
        "{case} is accepted from source once"
    );
    for refused in [REFUSED_L0, REFUSED_L1] {
        assert!(
            !refused.iter().any(|entry| entry.name == case),
            "{case} is refused by no list"
        );
    }
    let read = |extension: &str| {
        std::fs::read_to_string(l1.join(format!("{case}{extension}")))
            .unwrap_or_else(|error| panic!("{case}{extension}: {error}"))
            .replace('\r', "")
    };
    // The call by name prints the default bound; the call through the
    // parameter gives one argument of the two parameters of `g`.
    assert_eq!(read(".out"), "3\n");
    assert_eq!(
        read(".status"),
        "error wrong number of arguments: expected 2, got 1\n"
    );
    let source = read(".az");
    assert!(
        source.contains("fn g(a, b = 2)\n") && source.contains("return f(x)\n"),
        "{source}"
    );
}

/// The L0 cases the translation admits although the corpus records another
/// run: nothing refuses them before LLVM, so they are neither refused nor
/// run against their recording.
pub const ADMITTED_L0: &[(&str, &str)] = &[(
    "fn_call_before_definition",
    "admitted by the translation: every function of the file is a callee, so the call resolves to the function declared later in the file; the recording holds the run of the interpreter, which resolved the name in source order, and the native entry does not reproduce it",
)];

/// The stage of the native entry that refuses a case.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Stage {
    /// The translation: a construct outside its subset or a static error
    /// ([`SourceError::Translate`]).
    Translate,
    /// The lexer or the parser, before the translation ([`SourceError::Parse`]).
    Parse,
}

/// Why the native entry refuses a case today.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Reason {
    /// The refusal: the construct, then what lifts it.
    pub text: &'static str,
    /// The words of the diagnostic that name the construct.
    pub construct: &'static str,
    /// The stage that refuses the program.
    pub stage: Stage,
}

impl Reason {
    const fn translated(text: &'static str, construct: &'static str) -> Self {
        Self {
            text,
            construct,
            stage: Stage::Translate,
        }
    }

    const fn parsed(text: &'static str, construct: &'static str) -> Self {
        Self {
            text,
            construct,
            stage: Stage::Parse,
        }
    }
}

// The static errors of the new contract and the programs the lexer or the
// parser refuses: no slice lifts them.

pub const ARITY: Reason = Reason::translated(
    "a call of a function of the file with another number of arguments than its declaration: a static error of the new contract, since a call of Typed IR carries the arity of its declaration (the recorded run is the error the interpreter raised); no slice lifts it",
    "which takes",
);
pub const UNDEFINED_FUNCTION: Reason = Reason::translated(
    "a call of a name that is no function of the file: a static error of the new contract; no slice lifts it",
    "which is not a function of the file",
);
pub const UNDEFINED_NAME: Reason = Reason::translated(
    "a name that is neither a parameter nor a local of the function: `0xFF` reads as the integer `0` and the name `xFF`, since the lexer has no base prefix; a static error of the new contract; no slice lifts it",
    "which is neither a parameter nor a local",
);
pub const PLUS_ON_STR: Reason = Reason::translated(
    "the operator `+` on a `str` with an operand of another type (`1 + \"1\"`, `\"a\" + 1`): a static error of the new contract, since no conversion joins an `int` and a `str` (the concatenation of two `str` values waits for the heap, `STRING_CONCATENATION`); no slice lifts it",
    "the operator `+` on a `str`",
);
pub const EQ_ON_BOOL_AND_INT: Reason = Reason::translated(
    "the operator `==` on a `bool` with an `int` operand: a static error of the new contract; no slice lifts it",
    "the operator `==` on a `bool`",
);
pub const FOR_OVER_INT: Reason = Reason::translated(
    "a `for` loop over an `int`: refused today for the loop; an `int` is not iterable, a static error of the new contract once a slice translates the loop; no slice lifts the program",
    "a `for` loop",
);
pub const SLICE_OF_INT: Reason = Reason::translated(
    "a slice of an `int`: refused today for the slice; an `int` does not support slicing, a static error of the new contract once a slice translates; no slice lifts the program",
    "a slice",
);
pub const INT_LITERAL_OUT_OF_RANGE: Reason = Reason::parsed(
    "an integer literal outside the range of `int`: the lexer refuses it before the parser (the smallest int is written `-9223372036854775807 - 1`); no slice lifts it",
    "invalid numeric literal",
);
pub const STRING_ESCAPE: Reason = Reason::parsed(
    "an escape of a string literal that names no character (above U+10FFFF, a surrogate, a digit that is not hexadecimal, too few digits): the lexer refuses it before the parser; no slice lifts it",
    "escape `",
);
pub const REMOVED_KEYWORD: Reason = Reason::parsed(
    "a keyword that left the language (`def`, `True`, `False`, `none`, `None`): the parser refuses it; no slice lifts it",
    "left the language",
);
pub const REMOVED_PARAMETERS: Reason = Reason::parsed(
    "a function whose parameters are not written between parentheses: the parser refuses it; no slice lifts it",
    "invalid function parameters",
);
pub const PARSE_ADJACENT_LITERALS: Reason = Reason::parsed(
    "two string literals written one after the other: the parser refuses them, since the language does not join them; no slice lifts it",
    "adjacent string literals",
);
pub const PARSE_CHAINED_COMPARISON: Reason = Reason::parsed(
    "a comparison with three operands (`a < b < c`): the parser refuses it; no slice lifts it",
    "chained comparison",
);
pub const PARSE_TYPE_DECLARATION: Reason = Reason::parsed(
    "`type` followed by a name: the parser refuses it, since a declaration of a type is not part of the language; no slice lifts it",
    "`type` followed by a name",
);

// The constructs the translation refuses today and a slice or a capability
// of the runtime lifts.

/// A function defined after a binding of its name at the top level (AZ-0192,
/// the decision (548)): the binding shadows the function, and the two ways
/// to read the name disagree; no slice lifts it.
pub const DEFINED_AFTER_BINDING: Reason = Reason::translated(
    "a function defined after a binding of its name at the top level of the file: the binding shadows the function; no slice lifts it otherwise (AZ-0192)",
    "is defined after a binding of",
);

pub const ASYNC_AWAIT: Reason = Reason::translated(
    "an `async` function and `await`: outside the subset of the translation; no slice lifts it",
    "an `async` function",
);
pub const CLASS: Reason = Reason::translated(
    "a class definition inside a block of the top level of the file: a class is declared at the top level alone, where the native entry translates it (AZ-0158: the declaration, the constructor, the methods and the attributes of the instances); no slice lifts a class inside a block",
    "a class definition",
);
pub const STR_FOR_AN_UNANNOTATED_PARAMETER: Reason = Reason::translated(
    "a `str` given to a parameter without annotation, as an argument or as its default value: D0025 types the parameter as an integer and the call refuses every value of another type; the default and the keyword arguments translate since AZ-0167, annotating the parameters `str` admits it (AZ-0194 moved the case of the corpus to L1), and no slice lifts it otherwise",
    "a str for a parameter of type int",
);
pub const IMPORT: Reason = Reason::translated(
    "an import of a module the native path does not know (`json`, `string`, `dict`): the imports of `math` (AZ-0121, slice 1) and of `list` (slice 2) are admitted; the other modules of the retired library wait for their services in the runtime (AZ-0066)",
    "is not known to the native path",
);
pub const NESTED_FUNCTION: Reason = Reason::translated(
    "a function defined inside a block of the top level of the file: a function defined inside a function translates since AZ-0168, and reads the locals of its enclosing function by value where it is defined, but a function of the file is declared at the top level alone or inside a function; no slice lifts a definition inside a block of the top level",
    "a nested function definition",
);
pub const DESTRUCTURING: Reason = Reason::translated(
    "a destructuring `let` the native entry still refuses (AZ-0156 translates the forms on a list literal, a tuple literal and a dict, and since AZ-0155 on a list of a run-time length, whose count is checked at run time): a list pattern whose literal count differs (a static error), a pattern inside an arm of an `if`, a pattern of the other kind than its value; no slice lifts it",
    "a destructuring `let`",
);
/// A refused case: its name, its reason and the position (line and column,
/// from 1) of the diagnostic of today.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Refused {
    pub name: &'static str,
    pub reason: &'static Reason,
    pub line: u32,
    pub column: u32,
}

const fn refused(name: &'static str, reason: &'static Reason, line: u32, column: u32) -> Refused {
    Refused {
        name,
        reason,
        line,
        column,
    }
}

/// The L0 cases the driver refuses, with the reason.
const REFUSED_L0: &[Refused] = &[
    refused("fn_arity_error", &ARITY, 7, 3),
    refused("fn_defined_after_binding", &DEFINED_AFTER_BINDING, 4, 1),
    refused("fn_call_undefined", &UNDEFINED_FUNCTION, 2, 3),
    refused("int_add_type_error", &PLUS_ON_STR, 2, 3),
    refused("int_hex_prefix_is_not_a_literal", &UNDEFINED_NAME, 3, 4),
    refused("int_literal_out_of_range", &INT_LITERAL_OUT_OF_RANGE, 2, 3),
    refused(
        "int_min_literal_out_of_range",
        &INT_LITERAL_OUT_OF_RANGE,
        3,
        4,
    ),
    refused("syntax_async_await", &ASYNC_AWAIT, 2, 1),
];

/// The L1 cases the driver refuses, with the reason. The loop over a string
/// left the list when the gate of the top level let it reach the body
/// (AZ-0178), as the loop over a dict did (AZ-0165), and the methods of a
/// string when the five of them translate (AZ-0171), and the equality of two `bool`s when its rows
/// answer (AZ-0209): all translate from source, and their reason retired
/// from the inventory.
const REFUSED_L1: &[Refused] = &[
    refused("bool_eq_int_type_error", &EQ_ON_BOOL_AND_INT, 2, 3),
    refused("for_not_iterable", &FOR_OVER_INT, 2, 1),
    refused("parse_adjacent_literals", &PARSE_ADJACENT_LITERALS, 1, 7),
    refused("parse_chained_comparison", &PARSE_CHAINED_COMPARISON, 1, 9),
    refused("parse_type_before_name", &PARSE_TYPE_DECLARATION, 1, 6),
    refused("removed_def", &REMOVED_KEYWORD, 1, 1),
    refused("removed_false", &REMOVED_KEYWORD, 1, 7),
    refused("removed_fn_without_parens", &REMOVED_PARAMETERS, 1, 8),
    refused("removed_none", &REMOVED_KEYWORD, 1, 7),
    refused("removed_none_capitalised", &REMOVED_KEYWORD, 1, 7),
    refused("removed_params_without_parens", &REMOVED_PARAMETERS, 1, 8),
    refused("removed_true", &REMOVED_KEYWORD, 1, 7),
    refused("slice_operand_type_error", &SLICE_OF_INT, 3, 3),
    refused("string_add_type_error", &PLUS_ON_STR, 2, 3),
    refused("string_escape_above_range", &STRING_ESCAPE, 3, 4),
    refused("string_escape_non_hex_digit", &STRING_ESCAPE, 3, 4),
    refused("string_escape_short_digits", &STRING_ESCAPE, 3, 4),
    refused("string_escape_surrogate", &STRING_ESCAPE, 3, 4),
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

fn refused_names(list: &[Refused]) -> BTreeSet<&str> {
    let set: BTreeSet<&str> = list.iter().map(|case| case.name).collect();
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
    let refused_l0 = refused_names(REFUSED_L0);
    let refused_l1 = refused_names(REFUSED_L1);
    let source_only = names(SOURCE_ONLY_L0);
    let source_only_l1 = names(SOURCE_ONLY_L1);
    let admitted = names(ADMITTED_L0);
    let accepted_cases = accepted.iter().filter(|name| l0.contains(**name)).count();
    assert_eq!(
        refused_l0.len() + source_only.len() + admitted.len(),
        l0.len() - accepted_cases,
        "L0: every case without a fixture is refused, admitted or accepted from source"
    );
    assert_eq!(
        refused_l1.len() + source_only_l1.len(),
        l1.len(),
        "L1: every case is refused or accepted from source"
    );

    for (name, _) in SOURCE_ONLY_L0 {
        assert!(l0.contains(*name), "{name} is not a case of L0");
        assert!(!accepted.contains(*name), "{name} has a fixture");
        assert!(
            !refused_l0.contains(*name),
            "{name} is refused and accepted from source"
        );
    }
    for (name, _) in ADMITTED_L0 {
        assert!(l0.contains(*name), "{name} is not a case of L0");
        assert!(!accepted.contains(*name), "{name} has a fixture");
        assert!(
            !refused_l0.contains(*name),
            "{name} is refused and admitted"
        );
        assert!(
            !source_only.contains(*name),
            "{name} is accepted from source and admitted"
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
    for case in REFUSED_L0 {
        assert!(l0.contains(case.name), "{} is not a case of L0", case.name);
        assert!(!accepted.contains(case.name), "{} has a fixture", case.name);
    }
    for case in REFUSED_L1 {
        assert!(l1.contains(case.name), "{} is not a case of L1", case.name);
        assert!(!accepted.contains(case.name), "{} has a fixture", case.name);
    }
    for (dir, other) in [(&l0, &refused_l1), (&l1, &refused_l0)] {
        for case in dir {
            let count = usize::from(accepted.contains(case.as_str()))
                + usize::from(refused_l0.contains(case.as_str()))
                + usize::from(refused_l1.contains(case.as_str()))
                + usize::from(source_only.contains(case.as_str()))
                + usize::from(source_only_l1.contains(case.as_str()))
                + usize::from(admitted.contains(case.as_str()));
            assert_eq!(count, 1, "{case} is classified {count} times");
            assert!(
                !other.contains(case.as_str()),
                "{case} is inventoried in the other level of the corpus"
            );
        }
    }
    for (list, dir) in [
        (SOURCE_ONLY_L0, &l0),
        (SOURCE_ONLY_L1, &l1),
        (ADMITTED_L0, &l0),
    ] {
        for (name, reason) in list {
            assert!(dir.contains(*name), "{name} is not a case of the corpus");
            assert!(
                reason.len() > 20,
                "{name}: its reason must name the rule or the stage: {reason:?}"
            );
        }
    }
    for (list, dir) in [(REFUSED_L0, &l0), (REFUSED_L1, &l1)] {
        for case in list {
            assert!(
                dir.contains(case.name),
                "{} is not a case of the corpus",
                case.name
            );
            assert!(
                case.reason.text.len() > 20,
                "{}: its reason must name the rule or the stage: {:?}",
                case.name,
                case.reason.text
            );
        }
    }
    println!(
        "accepted {} ({} cases of L0 and the fixtures `slice_str_literal` and `stack_overflow`, which have no corpus case); refused {} of L0 and {} of L1; admitted {} of L0; accepted from source {} of L0 and {} of L1",
        accepted.len(),
        accepted_cases,
        refused_l0.len(),
        refused_l1.len(),
        admitted.len(),
        source_only.len(),
        source_only_l1.len()
    );
}

/// The counter of the language reference (AZ-0186): its recording is the one
/// the interpreter made — the three calls print `1`, `2`, `3` — and its
/// status is `ok`.
#[test]
fn the_counter_of_the_reference_counts_to_three() {
    let dir = l1_dir();
    let out = std::fs::read_to_string(dir.join("fn_closure_counter.out")).expect("the recording");
    assert_eq!(out, "1\n2\n3\n");
    let status =
        std::fs::read_to_string(dir.join("fn_closure_counter.status")).expect("the status");
    assert_eq!(status, "ok\n");
}

/// The case `builtin_chr_hex` (AZ-0342): a case of L1 the native entry
/// compiles from source, accepted once and refused by no list; its recording
/// is written from the contract — `chr(n)` prints the UTF-8 encoding of the
/// code point, `hex(n)` prints `0x` and the lowercase hexadecimal of the
/// magnitude, a negative int with a leading `-` — and not from a run of the
/// retired interpreter, whose `hex` of a negative int was its two's
/// complement; its status is `ok`. The native run of the feature job is the
/// proof.
#[test]
fn the_case_of_chr_and_hex_is_a_case_of_l1_recorded_from_the_contract() {
    let case = "builtin_chr_hex";
    let l1 = l1_dir();
    assert!(cases(&l1).contains(case), "{case} is a case of L1");
    assert!(
        source::ACCEPTED_L1.contains(&case),
        "{case} is in `ACCEPTED_L1`"
    );
    assert_eq!(
        SOURCE_ONLY_L1
            .iter()
            .filter(|(name, _)| *name == case)
            .count(),
        1,
        "{case} is accepted from source once"
    );
    for refused in [REFUSED_L0, REFUSED_L1] {
        assert!(
            !refused.iter().any(|entry| entry.name == case),
            "{case} is refused by no list"
        );
    }
    let read = |extension: &str| {
        std::fs::read_to_string(l1.join(format!("{case}{extension}")))
            .unwrap_or_else(|error| panic!("{case}{extension}: {error}"))
            .replace('\r', "")
    };
    assert_eq!(read(".status"), "ok\n");
    assert_eq!(
        read(".out"),
        "A\n0xff\n\u{E9}\n\u{20AC}\n\u{10FFFF}\n0x0\n0x10\n0x7fffffffffffffff\n-0x1\n-0xff\nd\n\
         0x64\n66\n1\n"
    );
    let source = read(".az");
    for written in [
        "print(chr(65))\n",
        "print(hex(255))\n",
        "? hex(-255)\n",
        "? ord(chr(66))\n",
    ] {
        assert!(source.contains(written), "{written:?} in {source}");
    }
}

/// The case `fn_str_result_interpolation` (AZ-0199, the decision (554)): its
/// recording is written from the reference — the call prints `Hello, Ann` —
/// and its status is `ok`; the native run of the feature job is the proof.
#[test]
fn an_interpolation_returned_by_a_str_function_is_recorded() {
    let dir = l1_dir();
    let out = std::fs::read_to_string(dir.join("fn_str_result_interpolation.out"))
        .expect("the recording");
    assert_eq!(out, "Hello, Ann\n");
    let status = std::fs::read_to_string(dir.join("fn_str_result_interpolation.status"))
        .expect("the status");
    assert_eq!(status, "ok\n");
}

/// The case `string_module_binding_functions` (AZ-0203, the decision (562)): its recording is written
/// from the rule of the reference — `abcd`, `true`, `abc`, `abc` — and its
/// status is `ok`; the native run of the feature job is the proof.
#[test]
fn a_module_level_string_in_functions_is_recorded() {
    let dir = l1_dir();
    let out = std::fs::read_to_string(dir.join("string_module_binding_functions.out"))
        .expect("the recording");
    assert_eq!(out, "abcd\ntrue\nabc\nabc\n");
    let status = std::fs::read_to_string(dir.join("string_module_binding_functions.status"))
        .expect("the status");
    assert_eq!(status, "ok\n");
}

/// The case `syntax_fn_default_and_named_arguments` (AZ-0194, the decision
/// (543)): D0025 types a parameter without annotation as an integer, so its
/// refusal at the call was right; its two parameters annotated `str`, the
/// case is a case of L1 the native entry compiles from source, accepted once
/// and refused by no list, and its recording stays the run of the same
/// program by the retired interpreter. [`STR_FOR_AN_UNANNOTATED_PARAMETER`]
/// stays bound by the written programs of its test alone.
#[test]
fn the_case_of_a_default_and_named_arguments_is_a_case_of_l1_accepted_once() {
    let case = "syntax_fn_default_and_named_arguments";
    assert!(!cases(&corpus_dir()).contains(case), "{case} left L0");
    let l1 = l1_dir();
    assert!(cases(&l1).contains(case), "{case} is a case of L1");
    assert!(
        source::ACCEPTED_L1.contains(&case),
        "{case} is in `ACCEPTED_L1`"
    );
    assert_eq!(
        SOURCE_ONLY_L1
            .iter()
            .filter(|(name, _)| *name == case)
            .count(),
        1,
        "{case} is accepted from source once"
    );
    for refused in [REFUSED_L0, REFUSED_L1] {
        assert!(
            !refused.iter().any(|entry| entry.name == case),
            "{case} is refused by no list"
        );
    }
    for (list, name) in [
        (SOURCE_ONLY_L0, "SOURCE_ONLY_L0"),
        (ADMITTED_L0, "ADMITTED_L0"),
    ] {
        assert!(
            !list.iter().any(|(entry, _)| *entry == case),
            "{case} is in no list of L0: {name}"
        );
    }
    let read = |extension: &str| {
        std::fs::read_to_string(l1.join(format!("{case}{extension}")))
            .unwrap_or_else(|error| panic!("{case}{extension}: {error}"))
            .replace('\r', "")
    };
    // The recording stays: `? greet("Bob")`, `? greet(name = "Ann",
    // greeting = "Hi")` and `? greet("Cy", greeting = "Hey")`.
    assert_eq!(read(".out"), "Hello, Bob\nHi, Ann\nHey, Cy\n");
    assert_eq!(read(".status"), "ok\n");
    // The decision: the two parameters annotated `str`.
    let source = read(".az");
    assert!(
        source.contains("fn greet(name: str, greeting: str = \"Hello\")\n"),
        "{source}"
    );
}

/// The reasons of the inventory, with the cases they cover: the summary the
/// handoff of AZ-0107 gives to AZ-0066.
#[test]
fn the_refused_cases_group_by_their_cause() {
    let mut causes: BTreeMap<&str, Vec<&str>> = BTreeMap::new();
    for case in REFUSED_L0.iter().chain(REFUSED_L1) {
        causes.entry(case.reason.text).or_default().push(case.name);
    }
    for (reason, cases) in &causes {
        assert!(!cases.is_empty());
        println!("{} case(s): {reason} ({})", cases.len(), cases.join(", "));
    }
}

/// Every reason names what lifts it: a card, or that no slice does.
#[test]
fn every_reason_names_what_lifts_it() {
    for reason in BOUND {
        assert!(
            reason.text.contains("AZ-0066")
                || reason.text.contains("AZ-0099")
                || reason.text.contains("no slice lifts"),
            "{}",
            reason.text
        );
    }
}

/// Every reason of the inventory has its test below, and every test its
/// reason.
#[test]
fn every_reason_of_the_inventory_is_bound_by_a_test() {
    let mut used: BTreeSet<&str> = REFUSED_L0
        .iter()
        .chain(REFUSED_L1)
        .map(|case| case.reason.text)
        .collect();
    // Bound by its written programs alone: no case of the corpus imports a
    // module the native path does not know since `list` joined `math`
    // (AZ-0121, slice 2), no case destructures with a count that differs or
    // on a value the native entry refuses since AZ-0156, and no case declares
    // a class inside a block since AZ-0158 translates the class of the top
    // level, and no case defines a function inside a block of the top level
    // since AZ-0168 translates a function defined inside a function, and no
    // case gives a `str` to a parameter without annotation since AZ-0194
    // annotated the parameters of its case.
    used.insert(IMPORT.text);
    used.insert(DESTRUCTURING.text);
    used.insert(CLASS.text);
    used.insert(NESTED_FUNCTION.text);
    used.insert(STR_FOR_AN_UNANNOTATED_PARAMETER.text);
    let bound: BTreeSet<&str> = BOUND.iter().map(|reason| reason.text).collect();
    assert_eq!(
        used, bound,
        "a reason without its test, or a test without a case"
    );
}

/// Every case that carries `reason` is refused by the native entry as
/// recorded: by the stage of the reason, with a diagnostic that names the
/// construct of the reason at the recorded position, and nothing produced.
fn every_case_of_the_class_is_refused_as_recorded(reason: &Reason) {
    let mut count = 0;
    for (list, dir) in [(REFUSED_L0, corpus_dir()), (REFUSED_L1, l1_dir())] {
        for case in list.iter().filter(|case| case.reason == reason) {
            count += 1;
            let error = source::refused(&dir, case.name);
            match reason.stage {
                Stage::Translate => {
                    let SourceError::Translate(diagnostics) = &error else {
                        panic!("{}: refused by another stage: {error}", case.name);
                    };
                    assert!(
                        diagnostics.iter().any(|diagnostic| {
                            diagnostic.message.contains(reason.construct)
                                && diagnostic.line == case.line
                                && diagnostic.column == case.column
                        }),
                        "{}: no diagnostic names {:?} at {}:{}: {:?}",
                        case.name,
                        reason.construct,
                        case.line,
                        case.column,
                        diagnostics
                    );
                }
                Stage::Parse => {
                    let SourceError::Parse(message) = &error else {
                        panic!("{}: refused by another stage: {error}", case.name);
                    };
                    assert!(
                        message.contains(reason.construct)
                            && message.contains(&format!("{}:{}: ", case.line, case.column)),
                        "{}: {message:?} does not name {:?} at {}:{}",
                        case.name,
                        reason.construct,
                        case.line,
                        case.column
                    );
                }
            }
        }
    }
    // The import of a module the native path does not know and the
    // destructuring the native entry refuses are refused by their written
    // programs alone: since `list` joined `math` (AZ-0121, slice 2), no case
    // of the corpus imports such a module, and since AZ-0156 none
    // destructures as the entry refuses; since AZ-0158 no case declares a
    // class inside a block of the top level; since AZ-0194 no case gives a
    // `str` to a parameter without annotation, the parameters of its case
    // being annotated `str`.
    assert!(
        count > 0
            || *reason == IMPORT
            || *reason == DESTRUCTURING
            || *reason == CLASS
            || *reason == NESTED_FUNCTION
            || *reason == STR_FOR_AN_UNANNOTATED_PARAMETER,
        "no case of the inventory carries this reason: {}",
        reason.text
    );
}

/// The program `program` (named `tag`) is refused with the construct of
/// `reason` at `line` and `column`.
fn the_construct_is_refused_with_its_position(
    reason: &Reason,
    tag: &str,
    program: &str,
    line: u32,
    column: u32,
) {
    match reason.stage {
        Stage::Translate => {
            source::refused_by_the_translation(program, tag, reason.construct, line, column);
        }
        Stage::Parse => {
            source::refused_by_the_parser(program, tag, reason.construct, line, column);
        }
    }
}

/// One test per reason: the cases of the class are refused as recorded, and
/// a program written for the construct is refused with its construct and its
/// position, as `a_for_loop_is_refused_with_its_construct_and_its_position`.
macro_rules! reason {
    ($($name:ident => $reason:ident, $tag:literal, [$($program:literal, $line:literal, $column:literal),* $(,)?];)*) => {
        /// Every reason of the inventory, in the order of its tests.
        const BOUND: &[&Reason] = &[$(&$reason),*];
        $(
            #[test]
            fn $name() {
                every_case_of_the_class_is_refused_as_recorded(&$reason);
                $(
                    the_construct_is_refused_with_its_position(&$reason, $tag, $program, $line, $column);
                )*
            }
        )*
    };
}

reason! {
    a_call_with_a_wrong_number_of_arguments_is_refused => ARITY, "arity", ["fn add(a, b)\n    a + b\n? add(2)\n", 3, 3];
    // `chr(65)` left this reason with AZ-0342: a reason is carried by a case
    // alone, so the written program names a built-in that stays undefined.
    a_call_of_a_undefined_function_is_refused => UNDEFINED_FUNCTION, "undefined_function", ["? nope(1)\n", 1, 3, "? abs(-1)\n", 1, 3];
    a_function_defined_after_a_binding_of_its_name_is_refused => DEFINED_AFTER_BINDING, "defined_after_binding", ["h = 5\nfn h()\n    return 1\n? h()\n", 2, 1];
    a_name_that_is_no_local_is_refused => UNDEFINED_NAME, "undefined_name", ["? 0xFF + 1\n", 1, 4];
    the_operator_plus_on_a_str_is_refused => PLUS_ON_STR, "plus_on_str", ["? 1 + \"1\"\n", 1, 3, "? \"a\" + 1\n", 1, 3];
    the_operator_eq_on_a_bool_and_an_int_is_refused => EQ_ON_BOOL_AND_INT, "eq_on_bool_and_int", ["? true == 1\n", 1, 3];
    a_for_loop_over_an_int_is_refused => FOR_OVER_INT, "for_over_int", ["for x in 5\n    ? x\n", 1, 1];
    a_slice_of_an_int_is_refused => SLICE_OF_INT, "slice_of_int", ["? 5[0:1]\n", 1, 3];
    an_integer_literal_out_of_range_is_refused_by_the_lexer => INT_LITERAL_OUT_OF_RANGE, "int_out_of_range", ["? 9223372036854775808\n", 1, 3, "? -9223372036854775808\n", 1, 4];
    an_invalid_escape_is_refused_by_the_lexer => STRING_ESCAPE, "string_escape", ["? \"\\x4G\"\n", 1, 4];
    a_removed_keyword_is_refused_by_the_parser => REMOVED_KEYWORD, "removed_keyword", ["def add(a, b)\n    a + b\n", 1, 1];
    a_function_without_parentheses_is_refused_by_the_parser => REMOVED_PARAMETERS, "removed_parameters", ["fn zero\n    return 0\n", 1, 8];
    adjacent_string_literals_are_refused_by_the_parser => PARSE_ADJACENT_LITERALS, "adjacent_literals", ["? \"a\" \"b\"\n", 1, 7];
    a_chained_comparison_is_refused_by_the_parser => PARSE_CHAINED_COMPARISON, "chained_comparison", ["? 1 < 2 < 3\n", 1, 9];
    a_declaration_of_a_type_is_refused_by_the_parser => PARSE_TYPE_DECLARATION, "type_declaration", ["type Pair = 3\n", 1, 6];
    an_async_function_is_refused => ASYNC_AWAIT, "async_await", ["async fn answer()\n    return 42\n", 1, 1];
    a_class_inside_a_block_of_the_top_level_is_refused => CLASS, "class", ["let c = 1\nif c != 0:\n    class Point:\n        pass\n", 3, 5];
    a_str_for_a_parameter_without_annotation_is_refused => STR_FOR_AN_UNANNOTATED_PARAMETER, "str_for_an_int", ["fn greet(name, greeting = \"Hi\")\n    return greeting\n? greet(1)\n", 3, 3, "fn greet(name)\n    return name\n? greet(\"Ann\")\n", 3, 9];
    an_import_is_refused => IMPORT, "import", ["import json\n", 1, 1, "from json import pi\n", 1, 1, "import a.b\n", 1, 1];
    a_function_defined_inside_a_block_of_the_top_level_is_refused => NESTED_FUNCTION, "nested_function", ["let c = 1\nif c != 0:\n    fn inner():\n        return 1\n    inner()\n", 3, 5];
    a_destructuring_let_is_refused => DESTRUCTURING, "destructuring", ["let [x, y, z] = [1, 2]\n", 1, 1, "xs = [1, 2]\nlet {name} = xs\n", 2, 1, "fn f(x)\n    let [a] = x\n\nf(1)\n", 2, 5];
}

/// The refusals inside a case of the corpus that no case is refused for
/// first, each with its construct and its position.
#[test]
fn the_other_constructs_of_a_case_are_refused_with_their_position() {
    source::refused_by_the_translation(
        "fn run()\n    let v = await answer()\n    return v\n",
        "await",
        "an `await`",
        2,
        13,
    );
    // The statements of the error text translate (AZ-0157); refused by name:
    // a `try` and a `raise` inside a `mem explicit` function, an assignment
    // inside the body of a `try` to a local of the enclosing function, and a
    // signal that crosses the `try` or its `catch` clause.
    source::refused_by_the_translation(
        "fn f() mem explicit\n    try\n        ? 1\n    catch e\n        ? e\nf()\n",
        "try_explicit",
        "a `try` statement inside a `mem explicit` function",
        2,
        5,
    );
    source::refused_by_the_translation(
        "fn f() mem explicit\n    raise \"negative\"\nf()\n",
        "raise_explicit",
        "a `raise` statement inside a `mem explicit` function",
        2,
        5,
    );
    source::refused_by_the_translation(
        "x = 1\ntry\n    x = 2\ncatch e\n    ? e\n",
        "try_outer_assignment",
        "an assignment to `x` inside the body of a `try`",
        3,
        5,
    );
    source::refused_by_the_translation(
        "fn f()\n    try\n        return 1\n    catch e\n        ? e\nf()\n",
        "try_return",
        "a `return` inside the body of a `try`",
        3,
        9,
    );
    source::refused_by_the_translation(
        "while 1\n    try\n        break\n    catch e\n        ? e\n",
        "try_break",
        "a `break` inside the body of a `try`",
        3,
        9,
    );
    source::refused_by_the_translation(
        "fn f()\n    try\n        ? 1\n    catch e\n        return 1\nf()\n",
        "catch_return",
        "a `return` inside the body of a `catch`",
        5,
        9,
    );
    // The keyword argument binds by name (AZ-0167); the `str` is refused
    // because the parameter without annotation is an integer (D0025).
    source::refused_by_the_translation(
        "fn greet(name)\n    return name\n? greet(name = \"Ann\")\n",
        "keyword_argument",
        "a str for a parameter of type int",
        3,
        16,
    );
    source::refused_by_the_translation(
        "fn greet(name)\n    return name\n? greet(name = 1, nom = 2)\n",
        "unknown_keyword_argument",
        "got an unexpected keyword argument 'nom'",
        3,
        25,
    );
    source::refused_by_the_translation(
        "fn greet(name, other)\n    return name\n? greet(1, name = 2)\n",
        "keyword_twice",
        "got multiple values for argument 'name'",
        3,
        19,
    );

    // The class (AZ-0158): the refusals of the design, each where it stands.
    source::refused_by_the_translation(
        "class Dog(Animal)\n    pass\n",
        "class_base_unknown",
        "a base class `Animal`, which is not a class of the file",
        1,
        1,
    );
    source::refused_by_the_translation(
        "class Dog(Animal)\n    pass\nclass Animal\n    pass\n",
        "class_base_declared_later",
        "a base class `Animal`, which is not a class of the file",
        1,
        1,
    );
    source::refused_by_the_translation(
        "class Point\n    x = 1\n",
        "class_attribute",
        "a statement of the body of a class other than a method definition or `pass`",
        2,
        5,
    );
    source::refused_by_the_translation(
        "class Point\n    fn make(x)\n        return x\n",
        "class_static_method",
        "the method `make` of the class `Point`, whose first parameter is not `self`",
        2,
        5,
    );
    source::refused_by_the_translation(
        "fn f()\n    class Point:\n        pass\n",
        "class_in_a_function",
        "a class definition inside a function",
        2,
        5,
    );
    source::refused_by_the_translation(
        "class Point\n    fn get(self) mem explicit\n        return 1\n",
        "class_method_under_mem_explicit",
        "the method `get` of a class under `mem explicit`",
        2,
        5,
    );
    source::refused_by_the_translation(
        "class Point\n    fn __init__(self)\n        pass\nlet p = Point()\np.x = 1\n",
        "class_store_outside_the_shape",
        "an instance of `Point` holds the attributes its methods assign through `self`: `x` is not one",
        5,
        1,
    );
    source::refused_by_the_translation(
        "class Point\n    pass\nlet p = Point(x = 1)\n",
        "class_constructor_keyword_argument",
        "a call with keyword arguments",
        3,
        9,
    );
}

/// The case of [`ADMITTED_L0`] translates to a module the verifier of the
/// Typed IR accepts: nothing refuses it before LLVM.
#[test]
fn a_call_of_a_function_declared_later_in_the_file_is_admitted_by_the_translation() {
    for (name, _) in ADMITTED_L0 {
        let module = source::translated(name)
            .unwrap_or_else(|diagnostics| panic!("{name}: refused: {diagnostics:?}"));
        azro_ir::verify::verify_module(&module).unwrap_or_else(|report| panic!("{name}: {report}"));
    }
}
