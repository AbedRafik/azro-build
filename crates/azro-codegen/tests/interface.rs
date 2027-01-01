//! The interface of a unit (AZ-0304), read from the Typed IR of a
//! translated file and from the names its `export` statements mark, without
//! LLVM: one entry per exported function with the signature the Typed IR
//! holds after inference, the entry of the module body `module`, the
//! entries in the sorted order of their names; an exported name the Typed
//! IR does not hold is an error of the compiler.

use std::collections::BTreeSet;

use azro_codegen::interface::{Entry, Interface, interface_of};
use azro_ir::Type;
use azro_verify_pipeline::{TranslatedModule, translate_module_with_ownership};

fn translated(source: &str) -> TranslatedModule {
    translate_module_with_ownership(
        &azro_parser::parse(source).expect("the source parses"),
        "unit",
        source,
    )
    .unwrap_or_else(|error| panic!("{source:?}: refused: {error:?}"))
}

fn names(list: &[&str]) -> BTreeSet<String> {
    list.iter().map(|name| (*name).to_owned()).collect()
}

fn entry(name: &str, params: &[Type], result: Type) -> Entry {
    Entry {
        name: name.to_owned(),
        params: params.to_vec(),
        result,
    }
}

fn body() -> Entry {
    entry("module", &[], Type::None)
}

/// The interface of the translation of `source`, read from its own exports.
fn interface(source: &str) -> Interface {
    let translated = translated(source);
    interface_of(&translated.module, &translated.exports)
        .unwrap_or_else(|error| panic!("{source:?}: {error}"))
}

/// `export helper` after `fn helper`: the translation records the export,
/// and the interface of the unit lists `helper` with the signature of the
/// Typed IR, and the module body with its own.
#[test]
fn an_exported_function_is_an_entry_of_the_interface_with_its_signature() {
    let source = "fn helper(x: int) -> int:\n    x + 1\n\n? helper(2)\nexport helper\n";
    assert_eq!(
        interface(source),
        Interface {
            module_name: "unit".to_owned(),
            entries: vec![entry("helper", &[Type::Int], Type::Int), body()],
        }
    );
}

/// The entries follow the sorted order of their names, not the order of the
/// `export` statements, and the module body stands among them under its
/// name. A function that is not exported has no entry.
#[test]
fn the_entries_are_in_the_sorted_order_of_their_names() {
    let source = "fn zeta(a: int) -> int:\n    a\n\nfn alpha():\n    1\n\nfn hidden():\n    \
                  2\nexport zeta\nexport alpha\n? alpha()\n? zeta(1)\n? hidden()\n";
    assert_eq!(
        interface(source),
        Interface {
            module_name: "unit".to_owned(),
            entries: vec![
                entry("alpha", &[], Type::Int),
                body(),
                entry("zeta", &[Type::Int], Type::Int),
            ],
        }
    );
}

/// The signature of an entry is the one of the Typed IR after inference,
/// not the one of the source: the parameter without annotation and the
/// result the translation inferred are the `int` of the call and of the
/// body.
#[test]
fn the_signature_of_an_entry_is_the_one_of_the_typed_ir_after_inference() {
    let source = "fn twice(x):\n    x * 2\n\n? twice(3)\nexport twice\n";
    let translated = translated(source);
    let twice = translated
        .module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "twice")
        .expect("the function `twice`");
    let params: Vec<Type> = twice.params.iter().map(|param| param.ty.clone()).collect();
    let expected = Entry {
        name: "twice".to_owned(),
        params: params.clone(),
        result: twice.result.clone(),
    };
    // The translation decides the types; the interface repeats them.
    assert_eq!(
        interface(source),
        Interface {
            module_name: "unit".to_owned(),
            entries: vec![body(), expected],
        }
    );
    assert_eq!(params, vec![Type::Int]);
    assert_eq!(twice.result, Type::Int);
}

/// A unit without an export has the module body alone as its interface.
#[test]
fn a_unit_without_an_export_has_the_module_body_alone() {
    assert_eq!(
        interface("? 1\n"),
        Interface {
            module_name: "unit".to_owned(),
            entries: vec![body()],
        }
    );
}

/// An exported name the Typed IR of the unit does not hold is an error of
/// the compiler: the message names it and says so.
#[test]
fn an_exported_name_the_typed_ir_does_not_hold_is_an_error_of_the_compiler() {
    let translated =
        translated("fn helper(x: int) -> int:\n    x + 1\n\n? helper(2)\nexport helper\n");
    let error = interface_of(&translated.module, &names(&["ghost", "helper"]))
        .expect_err("`ghost` is not a function of the unit");
    assert!(
        error.contains("`ghost`") && error.contains("an error of the compiler"),
        "{error}"
    );
    assert!(
        !error.contains("`helper`"),
        "an exported function of the unit is not the missing name: {error}"
    );
}
