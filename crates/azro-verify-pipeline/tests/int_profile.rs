//! AZ-0207: the `int` profile of a verified file — the fault of an
//! arithmetic instruction decided in one place, under the assumptions of the
//! function (the decision (567)). The `requires` clauses are the hypotheses
//! of every path (D6); a sum that overflows under them is a VIOLATION on a
//! representative path of the analysis, and a sum in range under them is
//! PROVEN. The fault of a parameter no fact bounds sits at the bounds of
//! `int` (D3); the unary minus is a site (D4); a modulo by zero says so
//! (D5); the profile is an obligation only when it is named (D1). Every test
//! runs the gate on a file; the tests were red on the base where they say so.

use azro_analysis::Edition;
use azro_verify_pipeline::{FileReport, verify_module as gate};

/// The report of the gate on a verified file of profile `profile`: the
/// directive, `fn f(x: int) -> int`, its `requires` clause (none when
/// `requires` is empty), its `body`, and a call `? f(1)`.
fn report(profile: &str, requires: &str, body: &str) -> FileReport {
    let clause = if requires.is_empty() {
        String::new()
    } else {
        format!("    requires {requires}\n")
    };
    let source =
        format!("@verify {profile}\n\nfn f(x: int) -> int\n{clause}    {body}\n\n? f(1)\n");
    let module = azro_parser::parse(&source).expect("the source parses");
    gate(&module, &Edition::open_default(), &source)
}

/// The line of the report that carries the `int` finding of `f`, if any.
fn int_line(report: &FileReport) -> Option<String> {
    report
        .describe()
        .into_iter()
        .find(|line| line.contains(" f: int: "))
}

/// The representative path of the analysis on `x` (index 0) at `value`, as
/// the message of a violation names it (AZ-0202).
fn on_the_path(value: &str) -> String {
    format!(
        "a representative path of the analysis (the parameter `x` (index 0) at the arbitrary value {value}, chosen by the analysis to reach the path, not a value of the program)"
    )
}

/// Asserts that the `int` finding of the report is a VIOLATION of `code`,
/// named `what`, on the path of `x` at `value`, that reaches the instruction
/// under a certificate of the kernel, at `position`; and that no artifact is
/// permitted.
fn assert_violation(
    report: &FileReport,
    position: &str,
    code: &str,
    what: &str,
    value: &str,
    context: &str,
) {
    let line = int_line(report)
        .unwrap_or_else(|| panic!("the finding of int, {context}: {:?}", report.describe()));
    assert!(
        line.starts_with(&format!(
            "{position} f: int: VIOLATION {code}: {what}: {} reaches the instruction; certificate ",
            on_the_path(value)
        )),
        "{context}: {line}"
    );
    assert!(
        line.ends_with(") checked by the kernel"),
        "{context}: {line}"
    );
    assert!(
        !report.artifact_permitted,
        "{context}: {}",
        report.describe().join("\n")
    );
}

/// T1, red on the base (UNKNOWN: no hypothesis reached the paths): the sum
/// overflows under the `requires` of the function; the kernel certifies the
/// fault under `0 < x`, and the search takes `x = 1`.
#[test]
fn a_sum_that_overflows_under_the_requires_of_the_function_is_a_violation_on_its_path() {
    let report = report("int", "x > 0", "x + 9223372036854775807");
    assert_violation(
        &report,
        "5:5",
        "AZ-V-INT-OVERFLOW",
        "integer overflow",
        "1",
        "x + the greatest int under x > 0",
    );
}

/// T3, red on the base (UNKNOWN): a sum in range under the `requires` of the
/// function is PROVEN, and the artifact is permitted.
#[test]
fn a_sum_in_range_under_the_requires_of_the_function_is_proven() {
    let report = report("int", "x < 1000", "x + 1");
    let line =
        int_line(&report).unwrap_or_else(|| panic!("the finding of int: {:?}", report.describe()));
    assert!(line.starts_with("5:5 f: int: PROVEN"), "{line}");
    assert!(
        report.artifact_permitted,
        "{}",
        report.describe().join("\n")
    );
}

/// D3, red on the base (UNKNOWN: the search tried -8 to 8 alone): a
/// parameter no fact bounds faults at the bounds of `int`, at the greatest
/// for a sum and a product, at the smallest for a difference and for the
/// unary minus.
#[test]
fn the_fault_of_a_parameter_no_fact_bounds_sits_at_the_bounds_of_int() {
    for (body, value) in [
        ("x + 1", "9223372036854775807"),
        ("x * 2", "9223372036854775807"),
        ("x - 1", "-9223372036854775808"),
        ("-x", "-9223372036854775808"),
    ] {
        let report = report("int", "", body);
        assert_violation(
            &report,
            "4:5",
            "AZ-V-INT-OVERFLOW",
            "integer overflow",
            value,
            body,
        );
    }
}

/// D4: the unary minus is a site — in range under a `requires` that bounds
/// its operand, it is PROVEN.
#[test]
fn the_unary_minus_is_a_site_in_range_under_the_requires_of_the_function() {
    let report = report("int", "x > 0", "-x");
    let line =
        int_line(&report).unwrap_or_else(|| panic!("the finding of int: {:?}", report.describe()));
    assert!(line.starts_with("5:5 f: int: PROVEN"), "{line}");
    assert!(
        report.artifact_permitted,
        "{}",
        report.describe().join("\n")
    );
}

/// D5, red on the base ("division by zero"): a modulo by zero is reported
/// with the text of the run time.
#[test]
fn a_modulo_by_zero_is_reported_modulo_by_zero() {
    let report = report("int", "", "x % 0");
    assert_violation(
        &report,
        "4:5",
        "AZ-V-DIV-ZERO",
        "modulo by zero",
        "-8",
        "x % 0",
    );
}

/// The faults the base already reported stand: T2, the sum of two constants
/// beyond the range, and a divisor the intervals bound.
#[test]
fn the_faults_the_base_already_reported_stand() {
    let answer = report("int", "", "x // 0");
    assert_violation(
        &answer,
        "4:5",
        "AZ-V-DIV-ZERO",
        "division by zero",
        "-8",
        "x // 0",
    );
    let answer = report("int", "", "9223372036854775807 + 1");
    assert_violation(
        &answer,
        "4:5",
        "AZ-V-INT-OVERFLOW",
        "integer overflow",
        "-8",
        "the greatest int + 1",
    );

    let answer = report("int", "", "x // 3");
    let line =
        int_line(&answer).unwrap_or_else(|| panic!("the finding of int: {:?}", answer.describe()));
    assert!(
        line.starts_with(
            "4:5 f: int: PROVEN by analysis interval analysis: the divisor is within [3, 3] on every path, which excludes 0"
        ),
        "{line}"
    );
    assert!(
        answer.artifact_permitted,
        "{}",
        answer.describe().join("\n")
    );
}

/// D1, T5: `int` is an obligation only when it is named — `contracts` and
/// `all` hold no `int` finding — and it combines with another profile.
#[test]
fn the_int_profile_is_an_obligation_only_when_it_is_named() {
    for (profile, body) in [
        ("contracts", "x + 9223372036854775807"),
        ("contracts", "x // 0"),
        ("all", "x // 0"),
    ] {
        let report = report(profile, "", body);
        assert!(
            int_line(&report).is_none(),
            "{profile}, {body}: {:?}",
            report.describe()
        );
        assert!(
            report.artifact_permitted,
            "{profile}, {body}: {}",
            report.describe().join("\n")
        );
    }
    for profile in ["contracts,int", "int,contracts"] {
        let report = report(profile, "", "x // 0");
        assert_violation(
            &report,
            "4:5",
            "AZ-V-DIV-ZERO",
            "division by zero",
            "-8",
            profile,
        );
    }
}
