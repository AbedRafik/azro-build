//! AZ-0190: a local of a verified file is declared by `let` before its first
//! assignment (the decision (547)). The gate refuses a store to a name that is
//! not a local of the function, and an augmented store to one, by a text that
//! names the form — `let y = …` — at each of its sites: the top level of a
//! verified file, a function body, the augmented store and the store of a
//! captured name in a nested function. The native entry defines a name nothing
//! defined yet, as the interpreter does, so an ordinary file keeps its plain
//! first assignment.

use azro_analysis::Edition;
use azro_verify_pipeline::FileReport;
use azro_verify_pipeline::verify_module as gate;

/// The refusals of the gate as the report names them: the function, the
/// message, the line and the column of each translation diagnostic.
type Named = Vec<(String, String, u32, u32)>;

/// The report of the gate on the verified file `source` and its diagnostics.
fn report_of(source: &str) -> (FileReport, Named) {
    let module = azro_parser::parse(source).expect("the source parses");
    let report = gate(&module, &Edition::open_default(), source);
    let named = report
        .diagnostics
        .iter()
        .map(|diagnostic| {
            (
                diagnostic.function.clone(),
                diagnostic.message.clone(),
                diagnostic.line,
                diagnostic.column,
            )
        })
        .collect();
    (report, named)
}

/// The gate refuses `source` with exactly the diagnostics `named`, permits no
/// artifact, and writes the line of each of them in the report that `check`
/// and `verify` print.
fn refused_as(source: &str, named: Named) {
    let (report, found) = report_of(source);
    assert_eq!(found, named, "{source:?}");
    assert!(!report.artifact_permitted);
    let lines = report.describe();
    for (function, message, line, column) in &named {
        let expected = format!("{line}:{column} {function}: translation: UNKNOWN ({message})");
        assert!(lines.contains(&expected), "{source:?}: {lines:?}");
    }
}

/// The gate admits the verified file `source`: no diagnostic, an artifact
/// permitted.
fn admitted(source: &str) {
    let (report, named) = report_of(source);
    assert!(named.is_empty(), "{source:?}: {named:?}");
    assert!(report.artifact_permitted, "{source:?}");
}

const DECLARES_BY_LET: &str =
    "a name of a verified file is declared by `let` before its first assignment";

/// The top level of a verified file: `x = 1` names a new name and is refused
/// by the whole text, in the module body; `let x = 1` is admitted.
#[test]
fn a_first_assignment_at_the_top_level_of_a_verified_file_names_the_form() {
    refused_as(
        "@verify contracts\n\nx = 1\n? x\n",
        vec![(
            "module".to_owned(),
            format!(
                "an assignment to `x`, which is not a local of the function \
                 ({DECLARES_BY_LET}: `let x = …`)"
            ),
            3,
            1,
        )],
    );
    admitted("@verify contracts\n\nlet x = 1\n? x\n");
}

/// A function body: `y = x + 1` names a new name and is refused by the whole
/// text, in the function; `let y = x + 1` is admitted.
#[test]
fn a_first_assignment_in_the_body_of_a_function_names_the_form() {
    refused_as(
        "@verify contracts\n\nfn f(x: int) -> int\n    y = x + 1\n    y\n\n? f(1)\n",
        vec![(
            "f".to_owned(),
            format!(
                "an assignment to `y`, which is not a local of the function \
                 ({DECLARES_BY_LET}: `let y = …`)"
            ),
            4,
            5,
        )],
    );
    admitted("@verify contracts\n\nfn f(x: int) -> int\n    let y = x + 1\n    y\n\n? f(1)\n");
}

/// The augmented store: `y += 1` to a new name is refused by the whole text;
/// the augmented assignment of a local that `let` declared is admitted.
#[test]
fn an_augmented_assignment_to_a_new_name_names_the_form() {
    refused_as(
        "@verify contracts\n\nfn f(x: int) -> int\n    y += 1\n    y\n\n? f(1)\n",
        vec![(
            "f".to_owned(),
            format!(
                "an augmented assignment to `y`, which is not a local of the function \
                 ({DECLARES_BY_LET})"
            ),
            4,
            5,
        )],
    );
    admitted(
        "@verify contracts\n\nfn f(x: int) -> int\n    let y = x\n    y += 1\n    y\n\n? f(1)\n",
    );
}

/// The store of a captured name in a nested function: under the gate the
/// nested function is a function of the file and its store of `base` is
/// refused by the whole text, after the definition itself; on the native
/// path the augmented store of the captured name is refused where the
/// definition stands, with the same parenthetical.
#[test]
fn the_store_of_a_captured_name_in_a_nested_function_names_the_form() {
    refused_as(
        "@verify contracts\n\nfn outer()\n    let base = 10\n    fn inner()\n        base = 5\n    \
         inner()\nouter()\n",
        vec![
            (
                "outer".to_owned(),
                "a nested function definition".to_owned(),
                5,
                5,
            ),
            (
                "inner".to_owned(),
                format!(
                    "an assignment to `base`, which is not a local of the function \
                     ({DECLARES_BY_LET}: `let base = …`)"
                ),
                6,
                9,
            ),
        ],
    );

    let source = "fn outer()\n    count = 0\n    fn bump()\n        count += 1\n        return count\n    \
                  bump()\n    return count\n? outer()\n";
    let ast = azro_parser::parse(source).expect("the source parses");
    let refusal = azro_verify_pipeline::translate_module(&ast, "program", source)
        .expect_err("the program is refused")
        .remove(0);
    assert_eq!(
        (
            refusal.function.clone(),
            refusal.message.clone(),
            refusal.line,
            refusal.column
        ),
        (
            "outer".to_owned(),
            format!(
                "an augmented assignment to `count`, which is not a local of the function \
                 ({DECLARES_BY_LET})"
            ),
            4,
            9,
        ),
        "{refusal:?}"
    );
}
