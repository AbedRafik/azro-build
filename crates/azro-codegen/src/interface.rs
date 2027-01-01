//! The interface of a unit: what an importer reads of the Typed IR of a
//! translated file (AZ-0304; the design of the multi-file build, its section
//! 4, the rule R-INT and choice 15 of section 13).
//!
//! The interface holds functions alone in this slice: every function an
//! `export` statement of the file marks, with the signature the Typed IR
//! gives it after inference, and the module-body function `module` of the
//! unit when its Typed IR holds one, since the initialization of a program
//! calls it. The entries are in the sorted order of their names, without a
//! repeat; each carries the name of the function in its unit, the types of
//! its parameters and the type of its result.
//!
//! [`interface_of`] reads the Typed IR of the unit and the names the
//! translation exported ([`azro_verify_pipeline::TranslatedModule::exports`])
//! and nothing else: the file is not read again. An exported name the Typed
//! IR does not hold is a disagreement of the compiler and is refused as
//! one. The identity digest of an entry, the interface digest of a unit and
//! the linkage of an exported definition are outside this slice.

use std::collections::{BTreeMap, BTreeSet};

use azro_ir::Type;

/// The name of the module-body function of a unit in its Typed IR: the one
/// the translation gives to the statements of the top level of a file.
use azro_verify_pipeline::MODULE_BODY;

/// An entry of the interface of a unit: a function of the unit with the
/// signature an importer calls it by.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Entry {
    /// The name of the function in its unit, without the sigil of the Typed
    /// IR.
    pub name: String,
    /// The types of its parameters, in order.
    pub params: Vec<Type>,
    /// The type of its result.
    pub result: Type,
}

impl Entry {
    /// The entry of `function`, a function of a unit named `name`.
    fn of(name: &str, function: &azro_ir::Function) -> Self {
        Self {
            name: name.to_owned(),
            params: function
                .params
                .iter()
                .map(|param| param.ty.clone())
                .collect(),
            result: function.result.clone(),
        }
    }
}

/// The interface of a unit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Interface {
    /// The name of the unit: the name of its module in the Typed IR.
    pub module_name: String,
    /// The entries, in the sorted order of their names and without a
    /// repeat: one per exported function, and `module` when the Typed IR of
    /// the unit holds its module body.
    pub entries: Vec<Entry>,
}

/// The interface of the unit `unit`, whose translation exported `exports`
/// ([`azro_verify_pipeline::TranslatedModule::exports`]): one entry per
/// exported name, read in the functions of the Typed IR of the unit with
/// the signature it holds after inference, and the entry of the module
/// body `module` when the Typed IR holds it. The signature of a function
/// is the one of its definition in the Typed IR, among its eight types,
/// `dynamic` included.
///
/// `Err` when an exported name is not the name of a function of the Typed
/// IR: the translation records an export of a function of the file alone,
/// so the Typed IR lost a function, which is an error of the compiler. The
/// message names the first such name in the sorted order.
pub fn interface_of(
    unit: &azro_ir::Module,
    exports: &BTreeSet<String>,
) -> Result<Interface, String> {
    let function_of = |name: &str| {
        unit.functions
            .iter()
            .find(|function| function.name.as_str() == name)
    };
    let mut entries: BTreeMap<String, Entry> = BTreeMap::new();
    for name in exports {
        let Some(function) = function_of(name) else {
            return Err(format!(
                "the unit `{}` exports `{name}`, which its Typed IR does not hold: the translation \
                 records an export of a function of the file alone, so the Typed IR lost a \
                 function; an error of the compiler",
                unit.name
            ));
        };
        entries.insert(name.clone(), Entry::of(name, function));
    }
    if let Some(body) = function_of(MODULE_BODY) {
        entries
            .entry(MODULE_BODY.to_owned())
            .or_insert_with(|| Entry::of(MODULE_BODY, body));
    }
    Ok(Interface {
        module_name: unit.name.clone(),
        entries: entries.into_values().collect(),
    })
}

#[cfg(test)]
mod tests {
    use super::{Entry, Interface, interface_of};
    use azro_ir::{FnName, Function, Module, Param, Type, ValueId};
    use std::collections::BTreeSet;

    fn function(name: &str, params: &[Type], result: Type) -> Function {
        Function {
            name: FnName::new(name.to_owned()),
            params: params
                .iter()
                .enumerate()
                .map(|(index, ty)| Param {
                    name: ValueId::new(format!("p{index}")),
                    ty: ty.clone(),
                })
                .collect(),
            result,
            loc: None,
            slots: Vec::new(),
            blocks: Vec::new(),
        }
    }

    fn unit(functions: Vec<Function>) -> Module {
        Module {
            name: "unit".to_owned(),
            slots: Vec::new(),
            functions,
            classes: Vec::new(),
        }
    }

    fn names(list: &[&str]) -> BTreeSet<String> {
        list.iter().map(|name| (*name).to_owned()).collect()
    }

    #[test]
    fn a_unit_without_a_module_body_has_the_exported_functions_alone() {
        let unit = unit(vec![
            function("zeta", &[Type::Float], Type::Float),
            function("alpha", &[], Type::Int),
        ]);
        assert_eq!(
            interface_of(&unit, &names(&["zeta", "alpha"])),
            Ok(Interface {
                module_name: "unit".to_owned(),
                entries: vec![
                    Entry {
                        name: "alpha".to_owned(),
                        params: Vec::new(),
                        result: Type::Int,
                    },
                    Entry {
                        name: "zeta".to_owned(),
                        params: vec![Type::Float],
                        result: Type::Float,
                    },
                ],
            })
        );
    }

    #[test]
    fn the_module_body_is_an_entry_whatever_the_exports_hold() {
        let with_body = unit(vec![
            function("alpha", &[], Type::Int),
            function("module", &[], Type::None),
        ]);
        let entry = |name: &str| Entry {
            name: name.to_owned(),
            params: Vec::new(),
            result: if name == "alpha" {
                Type::Int
            } else {
                Type::None
            },
        };
        for exports in [&names(&["alpha"]), &names(&["alpha", "module"])] {
            assert_eq!(
                interface_of(&with_body, exports),
                Ok(Interface {
                    module_name: "unit".to_owned(),
                    entries: vec![entry("alpha"), entry("module")],
                })
            );
        }
        assert_eq!(
            interface_of(&with_body, &BTreeSet::new()),
            Ok(Interface {
                module_name: "unit".to_owned(),
                entries: vec![entry("module")],
            })
        );
    }

    #[test]
    fn an_exported_name_the_typed_ir_does_not_hold_is_an_error_of_the_compiler() {
        let unit = unit(vec![function("alpha", &[], Type::Int)]);
        let error = interface_of(&unit, &names(&["alpha", "ghost", "beta"]))
            .expect_err("two names are not functions of the unit");
        assert!(
            error.contains("`beta`") && !error.contains("`ghost`"),
            "the first missing name in the sorted order: {error}"
        );
        assert!(error.contains("an error of the compiler"), "{error}");
    }
}
