//! The property V of the card AZ-0152 (a condition of the Suite A of the
//! benchmark mandate of the owner): verification changes nothing in the
//! program. The Typed IR that the native entry prints
//! ([`azro_ir::printer::print_module`]) is the same for a verified file and
//! for its ordinary twin: a file with contract clauses under the directive
//! `@verify contracts` against the same file without its clauses, and a file
//! that carries the directive without a clause against the same file without
//! the directive. The verification runs in the tests and its verdict is
//! stated: the gate admits the file with the clauses because every obligation
//! is PROVEN, and refuses the same file once an `ensures` does not hold.
//! Every test runs without LLVM: [`translate_module_with_ownership`] ends at
//! the Typed IR.
//!
//! The printer writes the location of every instruction. Each file has two
//! twins: the file without the lines of its proof evidence, whose locations
//! are those of its own lines, compared without the locations; and the file
//! whose lines of evidence were kept empty, where every other line keeps its
//! number and its columns, compared as it is printed and, the two
//! [`azro_ir::Module`] compared as values, in full: the printer does not read
//! the parameters of the entry block, so the printed text alone would not
//! show a difference there.

use azro_analysis::{Edition, FileVerdict, Outcome, Profile, Property};
use azro_ast::Module;
use azro_ir::printer::print_module;
use azro_verify_pipeline::{
    FileReport, MODULE_BODY, translate_module, translate_module_with_ownership, verify_module,
};

/// The directive of the verified files of these tests.
const DIRECTIVE: &str = "@verify contracts\n";

/// A file with a function that carries a `requires` and an `ensures`, one
/// that carries an `ensures` alone and one that carries a `requires` alone.
/// Every clause holds; the program prints `100`, `0`, `7` and `3`.
const CLAUSES: &str = "fn clamp(x: int, lo: int, hi: int) -> int\n    requires lo <= hi\n    \
                       ensures lo <= result and result <= hi\n    if x < lo:\n        \
                       return lo\n    if x > hi:\n        return hi\n    x\n\n\
                       fn identity(x: int) -> int\n    ensures result == x\n    x\n\n\
                       fn small(x: int) -> int\n    requires x < 1000\n    x\n\n\
                       ? clamp(150, 0, 100)\n? clamp(-5, 0, 100)\n? identity(7)\n? small(3)\n";

/// [`CLAUSES`] with an `ensures` that does not hold: `identity` returns `x`.
const FALSE_ENSURES: &str = "fn clamp(x: int, lo: int, hi: int) -> int\n    requires lo <= hi\n    \
                             ensures lo <= result and result <= hi\n    if x < lo:\n        \
                             return lo\n    if x > hi:\n        return hi\n    x\n\n\
                             fn identity(x: int) -> int\n    ensures result == x + 1\n    x\n\n\
                             fn small(x: int) -> int\n    requires x < 1000\n    x\n\n\
                             ? clamp(150, 0, 100)\n? clamp(-5, 0, 100)\n? identity(7)\n\
                             ? small(3)\n";

/// A file that carries no clause.
const NO_CLAUSE: &str = "fn add(a: int, b: int) -> int\n    a + b\n\n? add(1, 2)\n";

fn parse(source: &str) -> Module {
    azro_parser::parse(source).expect("the source parses")
}

/// The Typed IR of `source`, as the native entry translates it: a verified
/// file goes through the gate and is erased of its evidence before the
/// translation.
fn translated(source: &str) -> azro_ir::Module {
    translate_module_with_ownership(&parse(source), "program", source)
        .unwrap_or_else(|error| panic!("the file does not translate: {error:?}"))
        .module
}

/// The Typed IR of `source`, printed as [`print_module`] writes it.
fn printed(source: &str) -> String {
    print_module(&translated(source))
}

/// The report of the gate on `source`, which is a verified file.
fn verified(source: &str) -> FileReport {
    let module = parse(source);
    assert!(
        module.verification().is_verified,
        "the file is a verified file"
    );
    let report = verify_module(&module, &Edition::open_default(), source);
    assert!(report.is_verified());
    report
}

/// Whether the line is a line of proof evidence: the directive or a clause.
fn is_evidence(line: &str) -> bool {
    let line = line.trim_start();
    line.starts_with("@verify") || line.starts_with("requires ") || line.starts_with("ensures ")
}

/// The twin of `source` without its lines of proof evidence: every other
/// line as written.
fn without_evidence(source: &str) -> String {
    source
        .lines()
        .filter(|line| !is_evidence(line))
        .map(|line| format!("{line}\n"))
        .collect()
}

/// The twin of `source` whose lines of proof evidence are kept empty: every
/// other line keeps its number and its columns.
fn evidence_kept_empty(source: &str) -> String {
    source
        .lines()
        .map(|line| {
            if is_evidence(line) {
                String::from("\n")
            } else {
                format!("{line}\n")
            }
        })
        .collect()
}

/// The printed IR without the locations: the `@line:column` that ends every
/// line of an instruction or of a terminator is removed.
fn without_locations(text: &str) -> String {
    text.lines()
        .map(|line| {
            let Some(at) = line.rfind(" @") else {
                return line.to_owned();
            };
            let location = &line[at + 2..];
            let digits = |part: &str| !part.is_empty() && part.bytes().all(|b| b.is_ascii_digit());
            match location.split_once(':') {
                Some((line_number, column)) if digits(line_number) && digits(column) => {
                    line[..at].to_owned()
                }
                _ => line.to_owned(),
            }
        })
        .collect::<Vec<_>>()
        .join("\n")
}

/// Whether the gate admits the file: the verdict is PASS and nothing stayed
/// outside the fragment.
fn admitted(report: &FileReport) -> bool {
    report.artifact_permitted
        && report.diagnostics.is_empty()
        && report.verdict.as_ref().is_some_and(FileVerdict::is_pass)
}

#[test]
fn a_file_with_clauses_prints_the_typed_ir_of_the_file_without_them() {
    let source = format!("{DIRECTIVE}{CLAUSES}");
    assert!(
        admitted(&verified(&source)),
        "the gate admits the file with the clauses"
    );

    let verified = printed(&source);
    for function in ["@clamp", "@identity", "@small", "@module"] {
        assert!(
            verified.contains(&format!("fn {function}(")),
            "the text is the program: {verified}"
        );
    }
    // The lines of the clauses removed: the locations are those of the
    // twin's own lines; the instructions, the values and the blocks are the
    // same.
    let plain = printed(&without_evidence(&source));
    assert_ne!(verified, plain, "the locations are those of each file");
    assert_eq!(without_locations(&verified), without_locations(&plain));
    // The lines of the clauses kept empty: the two texts are identical, the
    // locations included, and the two modules are one, compared as values:
    // the printed text does not carry everything a module holds.
    let kept_empty = evidence_kept_empty(&source);
    assert_eq!(verified, printed(&kept_empty));
    assert_eq!(translated(&source), translated(&kept_empty), "the modules");
}

#[test]
fn a_file_with_the_directive_alone_prints_the_typed_ir_of_the_file_without_it() {
    let source = format!("{DIRECTIVE}{NO_CLAUSE}");
    assert!(
        admitted(&verified(&source)),
        "the gate admits a file with the directive alone"
    );

    let verified = printed(&source);
    assert!(verified.contains("fn @add("), "{verified}");
    // Without the directive line, then with the line kept empty: as printed,
    // and the two modules compared as values.
    let kept_empty = evidence_kept_empty(&source);
    assert_eq!(
        without_locations(&verified),
        without_locations(&printed(NO_CLAUSE))
    );
    assert_eq!(verified, printed(&kept_empty));
    assert_eq!(translated(&source), translated(&kept_empty), "the modules");
}

#[test]
fn the_gate_admits_the_clauses_proven_and_refuses_an_ensures_that_is_false() {
    let source = format!("{DIRECTIVE}{CLAUSES}");
    let report = verified(&source);
    assert!(
        report.profiles.contains(&Profile::Contracts),
        "the directive `contracts` puts the contracts in force"
    );
    let verdict = report
        .verdict
        .as_ref()
        .expect("a verified file receives a verdict");
    assert!(verdict.is_pass(), "{}", verdict.describe());
    assert!(report.failed().is_empty());
    // The two `ensures` clauses were obligations of the profile `contracts`
    // and each was PROVEN.
    for function in ["@clamp", "@identity"] {
        let proven = verdict.findings().iter().any(|finding| {
            finding.function == function
                && finding.property == Property::Contracts
                && matches!(finding.outcome, Outcome::Proven { .. })
        });
        assert!(
            proven,
            "the `ensures` of {function}: {}",
            verdict.describe()
        );
    }

    // The same file with an `ensures` that does not hold: the verdict is
    // FAIL, no artifact is permitted, and the native entry refuses the file
    // before translating any function.
    let false_source = format!("{DIRECTIVE}{FALSE_ENSURES}");
    let report = verified(&false_source);
    let verdict = report.verdict.as_ref().expect("the verdict");
    assert!(!verdict.is_pass(), "{}", verdict.describe());
    assert!(!report.artifact_permitted);
    assert!(
        report.failed().iter().any(|finding| {
            finding.function == "@identity"
                && finding.property == Property::Contracts
                && matches!(finding.outcome, Outcome::Violation { .. })
        }),
        "{}",
        verdict.describe()
    );
    let error = translate_module(&parse(&false_source), "program", &false_source)
        .expect_err("the native entry refuses the file");
    assert_eq!(error.len(), 1, "{error:?}");
    assert_eq!(error[0].function, MODULE_BODY);
}
