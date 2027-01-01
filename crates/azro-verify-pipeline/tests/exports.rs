//! The `export` statement at the top level of a file (AZ-0304; the rules
//! R-INT and R-V4 of the multi-file build): `export name` is admitted when
//! `name` is a function of the file, the translation records it in
//! `TranslatedModule::exports`, in the sorted order and without a repeat,
//! and it reaches no instruction of the Typed IR. It is refused by name,
//! where it stands, when `name` is anything else: a binding or a class
//! (E-EXPORT-KIND), a name an import bound (E-EXPORT-OF-IMPORT) or a name
//! the file neither declares nor imports (E-EXPORT-UNKNOWN). Inside a
//! function the statement stays refused as before, and the gate of a
//! verified file decides it as the native entry does.

use std::collections::BTreeSet;

use azro_analysis::edition::Edition;
use azro_ir::Module;
use azro_ir::verify::verify_module as verify_typed_ir;
use azro_verify_pipeline::{
    MODULE_BODY, TranslateError, TranslatedModule, TranslationDiagnostic,
    translate_module_with_ownership, verify_module,
};

fn parsed(source: &str) -> azro_ast::Module {
    azro_parser::parse(source).expect("the source parses")
}

fn translated(source: &str) -> Result<TranslatedModule, TranslateError> {
    translate_module_with_ownership(&parsed(source), "program", source)
}

/// The translation of `source`, which the native entry admits.
fn admitted(source: &str) -> TranslatedModule {
    translated(source).unwrap_or_else(|error| panic!("{source:?}: refused: {error:?}"))
}

/// The diagnostics of the refusal of `source`; at least one.
fn refused(source: &str) -> Vec<TranslationDiagnostic> {
    match translated(source).expect_err("the native entry refuses the file") {
        TranslateError::Outside(diagnostics) => {
            assert!(!diagnostics.is_empty(), "{source:?}");
            diagnostics
        }
        TranslateError::Ownership(refusal) => {
            panic!("{source:?}: an ownership refusal: {refusal:?}")
        }
    }
}

/// The one diagnostic of the refusal of `source`.
fn refused_alone(source: &str) -> TranslationDiagnostic {
    let diagnostics = refused(source);
    assert_eq!(diagnostics.len(), 1, "{source:?}: {diagnostics:?}");
    diagnostics.into_iter().next().expect("one diagnostic")
}

fn names(list: &[&str]) -> BTreeSet<String> {
    list.iter().map(|name| (*name).to_owned()).collect()
}

/// The Typed IR of `source`, which the verifier admits.
fn verified_module(source: &str) -> Module {
    let module = admitted(source).module;
    verify_typed_ir(&module).expect("the verifier admits the Typed IR");
    module
}

const HELPER: &str = "fn helper(x: int) -> int:\n    x + 1\n\n? helper(2)\n";

/// `export helper` after the definition of `helper` translates: the export
/// is recorded, and the Typed IR is the one of the file without the
/// statement, instruction for instruction.
#[test]
fn an_export_of_a_function_of_the_file_is_recorded_and_reaches_no_instruction() {
    // A blank line stands where the export does in the other file: the
    // fall-off `ret` of the module body is placed at the end of the file.
    let without = verified_module(&format!("{HELPER}\n"));
    let with = admitted(&format!("{HELPER}export helper\n"));
    assert_eq!(with.exports, names(&["helper"]));
    assert_eq!(with.module, without, "the export reaches no instruction");
    verify_typed_ir(&with.module).expect("the verifier admits the Typed IR");
}

/// The exports are in the sorted order of their names, without a repeat,
/// whatever the order of the statements; a file without an export has none.
#[test]
fn the_exports_are_sorted_and_without_a_repeat() {
    let source = "fn zeta(a: int) -> int:\n    a\n\nfn alpha():\n    1\n\nexport zeta\nexport \
                  alpha\nexport zeta\n? alpha()\n";
    assert_eq!(admitted(source).exports, names(&["alpha", "zeta"]));
    assert_eq!(admitted(HELPER).exports, names(&[]));
}

/// The functions of the file are recorded by a scan of the whole top level,
/// so an export is admitted before the definition of its function as after
/// it.
#[test]
fn an_export_is_admitted_wherever_it_stands_in_the_file() {
    let source = "export helper\nfn helper():\n    1\n\n? helper()\n";
    assert_eq!(admitted(source).exports, names(&["helper"]));
}

/// The refusal of the export of `name`, which the file neither declares nor
/// imports.
fn unknown(name: &str) -> String {
    format!(
        "the export of `{name}`, which is not a function of the file: a module exports its \
         functions alone (E-EXPORT-UNKNOWN)"
    )
}

/// An export of a name the file neither declares nor imports is refused by
/// name, in the module body, at the line of the statement: a name nothing
/// names, a built-in, a method of a class (not a top-level `fn`) and a name
/// an import the native path refuses bound, since that import binds
/// nothing.
#[test]
fn an_export_of_a_name_the_file_neither_declares_nor_imports_is_refused_by_name() {
    for (source, name, line) in [
        ("export nope\n".to_owned(), "nope", 1),
        (format!("{HELPER}export helper\nexport nope\n"), "nope", 6),
        ("export print\n".to_owned(), "print", 1),
        (
            "class K:\n    fn m(self):\n        1\n\nexport m\n".to_owned(),
            "m",
            5,
        ),
        ("import json\nexport json\n".to_owned(), "json", 2),
    ] {
        let diagnostics = refused(&source);
        let export = diagnostics
            .iter()
            .find(|diagnostic| diagnostic.message == unknown(name))
            .unwrap_or_else(|| panic!("{source:?}: no E-EXPORT-UNKNOWN in {diagnostics:?}"));
        assert_eq!(export.function, MODULE_BODY, "{source:?}");
        assert_eq!((export.line, export.column), (line, 1), "{source:?}");
        assert_eq!(export.message, unknown(name), "{source:?}");
    }
    let alone = refused_alone(&format!("{HELPER}export nope\n"));
    assert_eq!((alone.line, alone.column), (5, 1));
    assert_eq!(alone.message, unknown("nope"));
}

/// An export of a binding of the top level or of a class of the file is
/// refused by name: the signature of neither is defined.
#[test]
fn an_export_of_a_binding_or_of_a_class_is_refused_by_name() {
    for (source, name, line) in [
        ("let x = 1\nexport x\n", "x", 2),
        ("x = 1\nexport x\n", "x", 2),
        ("for i in range(3):\n    pass\nexport i\n", "i", 3),
        ("class Point:\n    pass\nexport Point\n", "Point", 3),
    ] {
        let diagnostic = refused_alone(source);
        assert_eq!(diagnostic.function, MODULE_BODY, "{source:?}");
        assert_eq!(
            (diagnostic.line, diagnostic.column),
            (line, 1),
            "{source:?}"
        );
        let kind = if name == "Point" {
            "a class"
        } else {
            "a binding"
        };
        assert_eq!(
            diagnostic.message,
            format!(
                "the export of `{name}`, which is {kind}: a module exports its functions alone \
                 (E-EXPORT-KIND)"
            ),
            "{source:?}"
        );
    }
}

/// An export of a name an import bound is refused by name, under each of the
/// four forms of an import: a module exports the functions it defines.
#[test]
fn an_export_of_a_name_an_import_bound_is_refused_by_name() {
    for (source, name) in [
        ("import math\nexport math\n", "math"),
        ("import math as m\nexport m\n", "m"),
        ("from math import sqrt\nexport sqrt\n", "sqrt"),
        ("from math import sqrt as root\nexport root\n", "root"),
    ] {
        let diagnostic = refused_alone(source);
        assert_eq!(diagnostic.function, MODULE_BODY, "{source:?}");
        assert_eq!((diagnostic.line, diagnostic.column), (2, 1), "{source:?}");
        assert_eq!(
            diagnostic.message,
            format!(
                "the export of `{name}`, which an import bound: a module exports the functions \
                 it defines (E-EXPORT-OF-IMPORT)"
            ),
            "{source:?}"
        );
    }
}

/// Every export statement of a file is decided on its own: one that names a
/// function adds no diagnostic beside the refusal of another, and the
/// refusals follow the statements in order.
#[test]
fn every_export_statement_is_decided_on_its_own_and_in_the_order_of_the_statements() {
    let source = "let x = 1\nexport nope\nexport x\nexport helper\nfn helper():\n    1\n";
    let diagnostics = refused(source);
    assert_eq!(diagnostics.len(), 2, "{diagnostics:?}");
    assert_eq!(
        (diagnostics[0].line, diagnostics[0].message.as_str()),
        (2, unknown("nope").as_str())
    );
    assert_eq!(
        (diagnostics[1].line, diagnostics[1].message.as_str()),
        (
            3,
            "the export of `x`, which is a binding: a module exports its functions alone \
             (E-EXPORT-KIND)"
        )
    );
}

/// Inside a function, an export stays refused as before, in that function
/// and at its line and column.
#[test]
fn an_export_inside_a_function_stays_refused_as_before() {
    // The function is refused, so the call of it adds its own diagnostic.
    let diagnostic = refused("fn f(x: int) -> int:\n    export f\n    x\n\n? f(1)\n")
        .into_iter()
        .find(|diagnostic| diagnostic.function == "f")
        .expect("the refusal of the function");
    assert_eq!(diagnostic.function, "f");
    assert_eq!((diagnostic.line, diagnostic.column), (2, 5));
    assert_eq!(
        diagnostic.message,
        "an import or an export inside a function"
    );
}

/// An export inside a block of the top level is not at the top level: the
/// statement stays refused by the translation of the module body, as
/// before.
#[test]
fn an_export_inside_a_block_of_the_top_level_stays_refused_as_before() {
    let source = "let c = 1\nif c != 0:\n    export helper\nfn helper():\n    1\n";
    let diagnostic = refused_alone(source);
    assert_eq!(diagnostic.function, MODULE_BODY);
    assert_eq!((diagnostic.line, diagnostic.column), (3, 5));
    assert_eq!(
        diagnostic.message,
        "an import or an export inside a function"
    );
}

const DIRECTIVE: &str = "@verify contracts\n\n";

/// The gate of a verified file decides an export as the native entry does:
/// one of a function of the file adds no diagnostic and the file is admitted
/// with its export recorded; one of another name refuses the file by name,
/// where the statement stands, and the native entry then refuses the file
/// with the single refusal of the gate. One inside a block of the top level
/// is refused with the name of the gate.
#[test]
fn the_gate_of_a_verified_file_decides_an_export_as_the_native_entry_does() {
    let helper = format!("{DIRECTIVE}{HELPER}");
    let admitted_source = format!("{helper}export helper\n");
    let report = verify_module(
        &parsed(&admitted_source),
        &Edition::default(),
        &admitted_source,
    );
    assert!(
        report.artifact_permitted,
        "{}",
        report.describe().join("\n")
    );
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert_eq!(admitted(&admitted_source).exports, names(&["helper"]));

    let unknown_source = format!("{helper}export nope\n");
    let report = verify_module(
        &parsed(&unknown_source),
        &Edition::default(),
        &unknown_source,
    );
    assert!(!report.artifact_permitted);
    assert_eq!(report.diagnostics.len(), 1, "{:?}", report.diagnostics);
    assert_eq!(report.diagnostics[0].function, MODULE_BODY);
    assert_eq!(
        (report.diagnostics[0].line, report.diagnostics[0].column),
        (7, 1)
    );
    assert_eq!(report.diagnostics[0].message, unknown("nope"));
    assert!(matches!(
        translated(&unknown_source),
        Err(TranslateError::Outside(ref diagnostics)) if diagnostics.len() == 1
    ));

    let in_a_block = format!("{DIRECTIVE}let c = 1\nif c != 0:\n    export helper\n{HELPER}");
    let report = verify_module(&parsed(&in_a_block), &Edition::default(), &in_a_block);
    assert!(!report.artifact_permitted);
    let gate = report
        .diagnostics
        .iter()
        .find(|diagnostic| diagnostic.message.starts_with("an export"))
        .expect("the gate names the export");
    assert_eq!((gate.line, gate.column), (5, 5));
    assert_eq!(
        gate.message,
        "an export inside a block of the top level: an export marks a function of the file at \
         the top level alone"
    );
}
