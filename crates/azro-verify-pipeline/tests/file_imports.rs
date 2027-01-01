//! The import of a file (AZ-0306; the design of the multi-file build, its
//! sections 3, 4 and 6: R-R2, R-IMP1, R-V3 and R-I1). A unit translated by
//! [`translate_unit`] with the bindings of its imports in an [`Imports`]
//! calls the exported functions of another unit through declarations of its
//! own Typed IR: `import a.b.c` binds a module and `c.f(args)` calls `f`;
//! `from a.b.c import f` binds the function and `f(args)` calls it. Each
//! call is a call of a function of the Typed IR of the caller without block,
//! named by the mangled symbol of `f` in its unit. A result a unit declares
//! `-> list` or `-> dict` is a collection the translation knows (AZ-0314):
//! `f().append(1)` is translated. A name a unit does not
//! export is refused by name where it stands (E-IMPORT-NOT-EXPORTED), a use
//! of an imported function as a value is refused by name at its position,
//! and the module body of the entry calls the bodies of the other units
//! first. The entry points that translate one file alone take no unit and
//! behave as before.

use std::collections::{BTreeMap, BTreeSet};

use azro_ir::verify::verify_module as verify_typed_ir;
use azro_ir::{FnName, Function, Op, Type};
use azro_verify_pipeline::{
    Declared, Entry, Imports, Interface, MODULE_BODY, TranslateError, TranslatedModule,
    TranslationDiagnostic, translate_module_with_ownership, translate_unit, verify_translated,
};

/// A unit of the programs: `double` is exported and `hidden` is not.
const UTIL: &str = "fn double(x: int) -> int:\n    x * 2\n\nfn hidden():\n    7\n\nexport double\n";

/// The symbol of `double` in the unit `a/b/c`: `a_2f_b_2f_c` is 11 bytes.
const DOUBLE: &str = "azro_fn_11_a_2f_b_2f_c_6_double";

/// The symbols of `make` and `settings` in the unit `a/b/c`.
const MAKE: &str = "azro_fn_11_a_2f_b_2f_c_4_make";
const SETTINGS: &str = "azro_fn_11_a_2f_b_2f_c_8_settings";

fn parsed(source: &str) -> azro_ast::Module {
    azro_parser::parse(source).expect("the source parses")
}

/// The interface of the unit `module_name` whose source is `source`: what
/// an importer reads of it, built as the code generation builds it from
/// the Typed IR of the unit, the names it exports and the annotations its
/// translation recorded: a declared collection stands on a `dynamic` result
/// alone.
fn interface(module_name: &str, source: &str) -> Interface {
    let translated = translate_module_with_ownership(&parsed(source), module_name, source)
        .expect("the unit translates");
    let mut entries = BTreeMap::new();
    for name in &translated.exports {
        let function = translated
            .module
            .functions
            .iter()
            .find(|function| function.name.as_str() == *name)
            .expect("an exported name is a function of the Typed IR");
        entries.insert(
            name.clone(),
            Entry {
                name: name.clone(),
                params: function
                    .params
                    .iter()
                    .map(|param| param.ty.clone())
                    .collect(),
                result: function.result.clone(),
                declared: translated
                    .annotations
                    .get(name)
                    .copied()
                    .filter(|_| function.result == Type::Dynamic),
            },
        );
    }
    if let Some(body) = translated
        .module
        .functions
        .iter()
        .find(|function| function.name.as_str() == MODULE_BODY)
    {
        entries
            .entry(MODULE_BODY.to_owned())
            .or_insert_with(|| Entry {
                name: MODULE_BODY.to_owned(),
                params: body.params.iter().map(|param| param.ty.clone()).collect(),
                result: body.result.clone(),
                declared: None,
            });
    }
    Interface {
        module_name: module_name.to_owned(),
        entries: entries.into_values().collect(),
    }
}

/// The imports of a unit that imports the unit `a/b/c` through a module
/// binding named `module`, is the entry when `entry`, and whose program
/// runs the bodies `bodies` before its own.
fn imports_of(module: &str, entry: bool, bodies: &[&str]) -> Imports {
    let util = interface("a/b/c", UTIL);
    Imports {
        entry,
        modules: BTreeMap::from([(module.to_owned(), util.clone())]),
        names: BTreeMap::new(),
        bodies: bodies.iter().map(|body| (*body).to_owned()).collect(),
    }
}

/// The imports of a unit that imports `double` from `a/b/c` under the name
/// `name`.
fn names_of(name: &str) -> Imports {
    Imports {
        entry: false,
        modules: BTreeMap::new(),
        names: BTreeMap::from([(name.to_owned(), interface("a/b/c", UTIL))]),
        bodies: Vec::new(),
    }
}

fn translated(source: &str, imports: &Imports) -> Result<TranslatedModule, TranslateError> {
    translate_unit(&parsed(source), "main", source, imports)
}

/// The translation of `source`, which the native entry admits.
fn admitted(source: &str, imports: &Imports) -> TranslatedModule {
    translated(source, imports).unwrap_or_else(|error| panic!("{source:?}: refused: {error:?}"))
}

/// The diagnostics of the refusal of `source`; at least one.
fn refused(source: &str, imports: &Imports) -> Vec<TranslationDiagnostic> {
    match translated(source, imports).expect_err("the native entry refuses the file") {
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
fn refused_alone(source: &str, imports: &Imports) -> TranslationDiagnostic {
    let diagnostics = refused(source, imports);
    assert_eq!(diagnostics.len(), 1, "{source:?}: {diagnostics:?}");
    diagnostics.into_iter().next().expect("one diagnostic")
}

/// The diagnostic of the refusal of `source` in the function `function`.
/// A function the translation refuses states no result, so a call of it in
/// the module body is refused too: the diagnostic of the function is the one
/// read here.
fn refused_in(source: &str, imports: &Imports, function: &str) -> TranslationDiagnostic {
    let diagnostics = refused(source, imports);
    let found: Vec<_> = diagnostics
        .iter()
        .filter(|diagnostic| diagnostic.function == function)
        .collect();
    assert_eq!(found.len(), 1, "{source:?}: {diagnostics:?}");
    found[0].clone()
}

/// The function `name` of the Typed IR.
fn function<'module>(module: &'module TranslatedModule, name: &str) -> &'module Function {
    module
        .module
        .functions
        .iter()
        .find(|function| function.name.as_str() == name)
        .unwrap_or_else(|| panic!("no function `{name}`"))
}

/// The functions of the Typed IR whose name is a mangled symbol, in order.
fn declarations(module: &TranslatedModule) -> Vec<&Function> {
    module
        .module
        .functions
        .iter()
        .filter(|function| function.name.as_str().starts_with("azro_fn_"))
        .collect()
}

/// The calls of `function`: the callee, the number of arguments and the
/// written result type of each `call`.
fn calls(function: &Function) -> Vec<(String, usize, Option<Type>)> {
    function
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .filter_map(|instruction| match &instruction.op {
            Op::Call { callee, args, .. } => Some((
                callee.as_str().to_owned(),
                args.len(),
                instruction.ty.clone(),
            )),
            _ => None,
        })
        .collect()
}

/// The refusal of a function a unit does not export (R-R2), with its note:
/// the unit `a/b/c` exports `double` alone.
fn not_exported(module: &str, function: &str) -> String {
    format!(
        "the function `{function}` of the module `{module}`, which does not export it: a module \
         exports its functions by `export` (E-IMPORT-NOT-EXPORTED)\n  the module `{module}` \
         exports `double`"
    )
}

/// The refusal of a use of an imported function as a value.
fn used_as_a_value(name: &str) -> String {
    format!(
        "`{name}`, a function of the unit `a/b/c`, used as a value: a function of another unit is \
         called, not passed, in this slice"
    )
}

/// A module binding calls the exported function of a unit through a
/// declaration of the Typed IR of the caller (R-IMP1): one function without
/// block, without slot and without location, named by the mangled symbol of
/// the function in its unit, with the parameters and the result of the
/// entry; the call is checked by the verifier against that signature.
#[test]
fn a_module_binding_calls_a_declaration_of_the_unit() {
    let imports = imports_of("c", false, &[]);
    let translated = admitted("import a.b.c\n\n? c.double(3)\n", &imports);
    assert_eq!(translated.exports, BTreeSet::new());
    let [declaration] = declarations(&translated)[..] else {
        panic!("one declaration alone: {:?}", declarations(&translated));
    };
    assert_eq!(declaration.name, FnName::new(DOUBLE.to_owned()));
    assert!(declaration.blocks.is_empty(), "a declaration has no block");
    assert!(declaration.slots.is_empty(), "a declaration has no slot");
    assert!(declaration.loc.is_none(), "a declaration has no location");
    assert_eq!(
        (
            declaration
                .params
                .iter()
                .map(|param| param.ty.clone())
                .collect::<Vec<_>>(),
            declaration.result.clone()
        ),
        (vec![Type::Int], Type::Int)
    );
    assert_eq!(
        calls(function(&translated, MODULE_BODY)),
        vec![(DOUBLE.to_owned(), 1, Some(Type::Int))]
    );
    // The module body stays the last function; the declarations precede it.
    let names: Vec<&str> = translated
        .module
        .functions
        .iter()
        .map(|function| function.name.as_str())
        .collect();
    assert_eq!(names, [DOUBLE, MODULE_BODY]);
    verify_translated(&translated).expect("the verifier admits the Typed IR");
}

/// The bound name is the alias when there is one; the symbol is built from
/// the module name of the unit, never from the name the importer bound.
#[test]
fn an_alias_binds_the_module_and_the_symbol_keeps_the_name_of_the_unit() {
    let imports = imports_of("d", false, &[]);
    let translated = admitted("import a.b.c as d\n\n? d.double(3)\n", &imports);
    assert_eq!(
        declarations(&translated)
            .iter()
            .map(|f| f.name.as_str())
            .collect::<Vec<_>>(),
        [DOUBLE]
    );
    assert_eq!(
        calls(function(&translated, MODULE_BODY)),
        vec![(DOUBLE.to_owned(), 1, Some(Type::Int))]
    );
    verify_typed_ir(&translated.module).expect("the verifier admits the Typed IR");
}

/// `from a.b.c import f` binds `f` to the same declaration, under the name
/// it binds, and a call `f(args)` goes to it.
#[test]
fn a_from_import_calls_the_same_declaration() {
    for (source, imports) in [
        (
            "from a.b.c import double\n\n? double(3)\n".to_owned(),
            names_of("double"),
        ),
        (
            "from a.b.c import double as twice\n\n? twice(3)\n".to_owned(),
            names_of("twice"),
        ),
    ] {
        let translated = admitted(&source, &imports);
        assert_eq!(
            declarations(&translated)
                .iter()
                .map(|f| f.name.as_str())
                .collect::<Vec<_>>(),
            [DOUBLE],
            "{source:?}"
        );
        assert_eq!(
            calls(function(&translated, MODULE_BODY)),
            vec![(DOUBLE.to_owned(), 1, Some(Type::Int))],
            "{source:?}"
        );
        verify_typed_ir(&translated.module).expect("the verifier admits the Typed IR");
    }
}

/// A function of the importer calls the unit: the result of the call has
/// the type of the entry, so the result of the function follows from it,
/// and the declaration is appended once for two calls.
#[test]
fn a_function_of_the_importer_calls_the_unit_and_knows_the_result() {
    let imports = imports_of("c", false, &[]);
    let source = "import a.b.c\n\nfn f(x: int) -> int:\n    c.double(x) + c.double(1)\n\n? f(3)\n";
    let translated = admitted(source, &imports);
    let f = function(&translated, "f");
    assert_eq!(f.result, Type::Int);
    assert_eq!(
        calls(f),
        vec![
            (DOUBLE.to_owned(), 1, Some(Type::Int)),
            (DOUBLE.to_owned(), 1, Some(Type::Int)),
        ]
    );
    assert_eq!(declarations(&translated).len(), 1, "one declaration");
    verify_typed_ir(&translated.module).expect("the verifier admits the Typed IR");
}

/// A module-level binding takes the value of a call of a unit, and a
/// function of the file reads it with its type.
#[test]
fn a_module_level_binding_takes_the_result_of_a_call_of_a_unit() {
    let imports = imports_of("c", false, &[]);
    let source = "import a.b.c\n\nx = c.double(3)\n\nfn read() -> int:\n    x\n\n? read()\n";
    let translated = admitted(source, &imports);
    assert_eq!(function(&translated, "read").result, Type::Int);
    verify_typed_ir(&translated.module).expect("the verifier admits the Typed IR");
}

/// A unit whose file declares `fn make() -> list` and `fn settings() -> dict`
/// and an importer that calls them through `from` imports (AZ-0314): the
/// interface of the unit carries the declared collection of each beside the
/// `dynamic` type of its definition, the declarations of the importer keep
/// that type, and the result of each call is a collection the translation
/// knows: `make().append(1)` is an append to a list and `len(settings())` the
/// length of a dict.
#[test]
fn a_result_a_unit_declares_list_or_dict_is_a_collection_the_importer_knows() {
    let unit = "fn make() -> list:\n    [1, 2]\n\nfn settings() -> dict:\n    {\"a\": 1}\n\n\
                export make\nexport settings\n";
    let interface = interface("a/b/c", unit);
    assert_eq!(
        interface
            .entries
            .iter()
            .map(|entry| (entry.name.as_str(), entry.result.clone(), entry.declared))
            .collect::<Vec<_>>(),
        [
            ("make", Type::Dynamic, Some(Declared::List)),
            ("module", Type::None, None),
            ("settings", Type::Dynamic, Some(Declared::Dict)),
        ]
    );
    let imports = Imports {
        entry: false,
        modules: BTreeMap::new(),
        names: BTreeMap::from([
            ("make".to_owned(), interface.clone()),
            ("settings".to_owned(), interface),
        ]),
        bodies: Vec::new(),
    };
    let (make, settings) = (MAKE, SETTINGS);
    let translated = admitted(
        "from a.b.c import make\nfrom a.b.c import settings\n\nmake().append(1)\n? len(settings())\n",
        &imports,
    );
    let declared = declarations(&translated);
    for name in [make, settings] {
        let declaration = declared
            .iter()
            .find(|function| function.name.as_str() == name)
            .unwrap_or_else(|| panic!("the declaration of `{name}`"));
        assert_eq!(
            declaration.result,
            Type::Dynamic,
            "the type of the definition"
        );
    }
    let body = function(&translated, MODULE_BODY);
    let result_of = |callee: &str| {
        body.blocks
            .iter()
            .flat_map(|block| block.instrs.iter())
            .find_map(|instruction| match &instruction.op {
                Op::Call { callee: called, .. } if called.as_str() == callee => {
                    instruction.result.clone()
                }
                _ => None,
            })
            .unwrap_or_else(|| panic!("a call of `{callee}`"))
    };
    let ops: Vec<&Op> = body
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .map(|instruction| &instruction.op)
        .collect();
    let list = result_of(make);
    assert!(
        ops.iter()
            .any(|op| matches!(op, Op::ListAppend { list: appended, .. } if *appended == list)),
        "the append takes the result of the call of `make` as its list: {ops:?}"
    );
    let dict = result_of(settings);
    assert!(
        ops.iter()
            .any(|op| matches!(op, Op::DictLen { dict: measured } if *measured == dict)),
        "the length of a dict the translation knows: {ops:?}"
    );
    verify_translated(&translated).expect("the verifier admits the Typed IR");
}

/// An entry that declares no collection keeps its result unknown to the
/// translation: the append is refused by name as before, on the `dynamic`
/// result of the call.
#[test]
fn a_result_no_unit_declares_stays_unknown_to_the_importer() {
    let unit = Interface {
        module_name: "a/b/c".to_owned(),
        entries: vec![Entry {
            name: "make".to_owned(),
            params: Vec::new(),
            result: Type::Dynamic,
            declared: None,
        }],
    };
    let imports = Imports {
        entry: false,
        modules: BTreeMap::new(),
        names: BTreeMap::from([("make".to_owned(), unit)]),
        bodies: Vec::new(),
    };
    let diagnostic = refused_alone("from a.b.c import make\n\nmake().append(1)\n", &imports);
    assert!(
        diagnostic
            .message
            .contains("a call of `append` on a value the translation does not know to be a list"),
        "{diagnostic:?}"
    );
}

/// The declared collection is read on a `dynamic` result alone: an entry that
/// declares a list where its result is of another type gives the call
/// nothing.
#[test]
fn a_declared_collection_is_read_on_a_dynamic_result_alone() {
    let unit = Interface {
        module_name: "a/b/c".to_owned(),
        entries: vec![Entry {
            name: "make".to_owned(),
            params: Vec::new(),
            result: Type::Int,
            declared: Some(Declared::List),
        }],
    };
    let imports = Imports {
        entry: false,
        modules: BTreeMap::new(),
        names: BTreeMap::from([("make".to_owned(), unit)]),
        bodies: Vec::new(),
    };
    let translated = admitted("from a.b.c import make\n\n? make() + 1\n", &imports);
    assert_eq!(
        calls(function(&translated, MODULE_BODY)),
        vec![(MAKE.to_owned(), 0, Some(Type::Int))]
    );
    let diagnostic = refused_alone("from a.b.c import make\n\nmake().append(1)\n", &imports);
    assert!(
        diagnostic
            .message
            .contains("a call of `append` on a value the translation does not know to be a list"),
        "{diagnostic:?}"
    );
}

/// Two units that export one name give two declarations under two symbols
/// (T-7c), and the mangling keeps them apart.
#[test]
fn two_units_exporting_one_name_give_two_declarations() {
    let first = interface("x", UTIL);
    let second = interface("y", UTIL);
    let mut modules = BTreeMap::new();
    modules.insert("x".to_owned(), first);
    modules.insert("y".to_owned(), second);
    let imports = Imports {
        entry: false,
        modules,
        names: BTreeMap::new(),
        bodies: Vec::new(),
    };
    let translated = admitted(
        "import x\nimport y\n\n? x.double(1)\n? y.double(2)\n",
        &imports,
    );
    let symbols: Vec<&str> = declarations(&translated)
        .iter()
        .map(|f| f.name.as_str())
        .collect();
    assert_eq!(symbols, ["azro_fn_1_x_6_double", "azro_fn_1_y_6_double"]);
    verify_typed_ir(&translated.module).expect("the verifier admits the Typed IR");
}

/// A function a unit does not export is refused by name at the position of
/// the reference, through a module binding: called or read as an attribute,
/// at the top level or inside a function.
#[test]
fn a_function_a_unit_does_not_export_is_refused_at_the_reference() {
    let imports = imports_of("c", false, &[]);
    let aliased = imports_of("d", false, &[]);
    for (source, imports, function_at, line, column, message) in [
        (
            "import a.b.c\n\n? c.hidden()\n".to_owned(),
            &imports,
            MODULE_BODY,
            3,
            3,
            not_exported("c", "hidden"),
        ),
        (
            "import a.b.c\n\nx = c.hidden\n".to_owned(),
            &imports,
            MODULE_BODY,
            3,
            5,
            not_exported("c", "hidden"),
        ),
        (
            "import a.b.c\n\nfn f() -> int:\n    c.hidden()\n\n? f()\n".to_owned(),
            &imports,
            "f",
            4,
            5,
            not_exported("c", "hidden"),
        ),
        (
            "import a.b.c as d\n\n? d.nope(1)\n".to_owned(),
            &aliased,
            MODULE_BODY,
            3,
            3,
            not_exported("d", "nope"),
        ),
    ] {
        let diagnostic = if function_at == MODULE_BODY {
            refused_alone(&source, imports)
        } else {
            refused_in(&source, imports, function_at)
        };
        assert_eq!(diagnostic.function, function_at, "{source:?}");
        assert_eq!(
            (diagnostic.line, diagnostic.column),
            (line, column),
            "{source:?}"
        );
        assert_eq!(diagnostic.message, message, "{source:?}");
    }
}

/// A `from` import of a name the unit does not export is refused at the
/// import statement, with the same code.
#[test]
fn a_from_import_of_a_name_a_unit_does_not_export_is_refused_at_the_statement() {
    let imports = names_of("hidden");
    let diagnostic = refused_alone("from a.b.c import hidden\n", &imports);
    assert_eq!(diagnostic.function, MODULE_BODY);
    assert_eq!((diagnostic.line, diagnostic.column), (1, 1));
    assert_eq!(
        diagnostic.message,
        "the function `hidden` of the module `a.b.c`, which does not export it: a module exports \
         its functions by `export` (E-IMPORT-NOT-EXPORTED)\n  the module `a.b.c` exports `double`"
    );
}

/// A use of an imported function as a value is refused by name at its
/// position: a print, a `let`, an argument and an attribute of a module
/// binding.
#[test]
fn a_function_of_a_unit_used_as_a_value_is_refused_at_its_position() {
    for (source, function_at, line, column, name) in [
        (
            "from a.b.c import double\n\n? double\n".to_owned(),
            MODULE_BODY,
            3,
            3,
            "double",
        ),
        (
            "from a.b.c import double\n\nlet g = double\n".to_owned(),
            MODULE_BODY,
            3,
            9,
            "double",
        ),
        (
            "from a.b.c import double\n\nfn use(v: int) -> int:\n    v\n\n? use(double)\n"
                .to_owned(),
            MODULE_BODY,
            6,
            7,
            "double",
        ),
        (
            "import a.b.c\n\nlet g = c.double\n".to_owned(),
            MODULE_BODY,
            3,
            9,
            "c.double",
        ),
    ] {
        let imports = if source.starts_with("import") {
            imports_of("c", false, &[])
        } else {
            names_of("double")
        };
        let diagnostic = refused_alone(&source, &imports);
        assert_eq!(diagnostic.function, function_at, "{source:?}");
        assert_eq!(
            (diagnostic.line, diagnostic.column),
            (line, column),
            "{source:?}"
        );
        assert_eq!(diagnostic.message, used_as_a_value(name), "{source:?}");
    }
}

/// A module binding of a unit is no value either.
#[test]
fn a_module_binding_of_a_unit_used_as_a_value_is_refused() {
    let imports = imports_of("c", false, &[]);
    let diagnostic = refused_alone("import a.b.c\n\n? c\n", &imports);
    assert_eq!(diagnostic.function, MODULE_BODY);
    assert_eq!((diagnostic.line, diagnostic.column), (3, 3));
    assert_eq!(
        diagnostic.message,
        "`c`, which an import binds to the module `a/b/c`: the native path calls its functions \
         (`c.f(args)`) and gives no value to a module"
    );
}

/// The module body of the entry begins with one call of each body of the
/// program, in the order given, to a declaration of that body appended to
/// the Typed IR of the entry (R-I1); the rest of the body is the one of a
/// unit that is not the entry.
#[test]
fn the_module_body_of_the_entry_begins_with_the_calls_of_the_bodies() {
    let source = "import a.b.c\n\n? c.double(3)\n";
    let entry = admitted(source, &imports_of("c", true, &["x", "a/b"]));
    let body = function(&entry, MODULE_BODY);
    assert_eq!(
        calls(body),
        vec![
            ("azro_fn_1_x_6_module".to_owned(), 0, Some(Type::None)),
            ("azro_fn_6_a_2f_b_6_module".to_owned(), 0, Some(Type::None)),
            (DOUBLE.to_owned(), 1, Some(Type::Int)),
        ]
    );
    let symbols: Vec<&str> = declarations(&entry)
        .iter()
        .map(|f| f.name.as_str())
        .collect();
    assert_eq!(
        symbols,
        [
            "azro_fn_11_a_2f_b_2f_c_6_double",
            "azro_fn_1_x_6_module",
            "azro_fn_6_a_2f_b_6_module",
        ]
    );
    for declaration in declarations(&entry) {
        assert!(declaration.blocks.is_empty() && declaration.slots.is_empty());
        assert!(declaration.loc.is_none());
    }
    let other = admitted(source, &imports_of("c", false, &[]));
    let other_body = function(&other, MODULE_BODY);
    assert_eq!(
        body.blocks[0].instrs[2..],
        other_body.blocks[0].instrs[..],
        "after the bodies the entry runs its own body"
    );
    verify_translated(&entry).expect("the verifier admits the Typed IR");
}

/// A unit that is not the entry calls no body, whatever the bodies; the
/// entry calls none when the program has none.
#[test]
fn a_unit_that_is_not_the_entry_calls_no_body() {
    let source = "import a.b.c\n\n? c.double(3)\n";
    let other = admitted(source, &imports_of("c", false, &["x"]));
    assert_eq!(
        calls(function(&other, MODULE_BODY)),
        vec![(DOUBLE.to_owned(), 1, Some(Type::Int))]
    );
    assert_eq!(declarations(&other).len(), 1);
    let entry = admitted(source, &imports_of("c", true, &[]));
    assert_eq!(
        calls(function(&entry, MODULE_BODY)),
        vec![(DOUBLE.to_owned(), 1, Some(Type::Int))]
    );
}

/// The body of a unit is run by the initialization alone: it is neither
/// imported by name nor called through a module binding.
#[test]
fn the_body_of_a_unit_is_neither_imported_nor_called() {
    let diagnostic = refused_alone("from a.b.c import module\n", &names_of("module"));
    assert_eq!((diagnostic.line, diagnostic.column), (1, 1));
    assert_eq!(
        diagnostic.message,
        "the import of `module` from the unit `a/b/c`: the body of a unit is run by the \
         initialization of the program, once, and is not imported (E-RESERVED-NAME)"
    );
    let diagnostic = refused_alone(
        "import a.b.c\n\n? c.module()\n",
        &imports_of("c", false, &[]),
    );
    assert_eq!((diagnostic.line, diagnostic.column), (3, 3));
    assert_eq!(
        diagnostic.message,
        "`c.module`, the body of the unit `a/b/c`: the body of a unit is run by the initialization \
         of the program, once, and is not called from the source (E-RESERVED-NAME)"
    );
}

/// An `export` of a name an import of a unit bound is a re-export: refused
/// as one (R-V4).
#[test]
fn an_export_of_a_name_an_import_of_a_unit_bound_is_a_re_export() {
    let diagnostic = refused_alone(
        "from a.b.c import double\nexport double\n",
        &names_of("double"),
    );
    assert_eq!(diagnostic.function, MODULE_BODY);
    assert_eq!((diagnostic.line, diagnostic.column), (2, 1));
    assert_eq!(
        diagnostic.message,
        "the export of `double`, which an import bound: a module exports the functions it defines \
         (E-EXPORT-OF-IMPORT)"
    );
}

/// Another number of arguments than the entry takes, and a keyword argument,
/// are refused by name at the call.
#[test]
fn another_number_of_arguments_and_a_keyword_argument_are_refused() {
    let modules = imports_of("c", false, &[]);
    for (source, message) in [
        (
            "import a.b.c\n\n? c.double()\n".to_owned(),
            "a call of `c.double` with 0 arguments, which takes 1".to_owned(),
        ),
        (
            "import a.b.c\n\n? c.double(1, 2)\n".to_owned(),
            "a call of `c.double` with 2 arguments, which takes 1".to_owned(),
        ),
        (
            "import a.b.c\n\n? c.double(x=1)\n".to_owned(),
            "a call with keyword arguments".to_owned(),
        ),
    ] {
        let diagnostic = refused_alone(&source, &modules);
        assert_eq!(diagnostic.message, message, "{source:?}");
    }
    let names = names_of("double");
    let diagnostic = refused_alone("from a.b.c import double\n\n? double(1, 2)\n", &names);
    assert_eq!(
        diagnostic.message,
        "a call of `double` with 2 arguments, which takes 1"
    );
}

/// Inside a `mem explicit` function a call of a function of another unit is
/// refused by name: the body of the callee is not read, so it may put a
/// managed object on the call path.
#[test]
fn a_call_of_a_unit_inside_a_mem_explicit_function_is_refused() {
    let imports = imports_of("c", false, &[]);
    let source = "import a.b.c\n\nfn f() mem explicit:\n    c.double(1)\n\n? f()\n";
    let diagnostic = refused_in(source, &imports, "f");
    assert_eq!(diagnostic.function, "f");
    assert_eq!((diagnostic.line, diagnostic.column), (4, 5));
    assert_eq!(
        diagnostic.message,
        "a call of `c.double` inside a `mem explicit` function: `c.double` is a function of another \
         unit, whose body the translation does not read, so it may put a managed object on the call \
         path (E-MEM-MANAGED)"
    );
}

/// An import statement inside a block of the top level binds no unit, as it
/// binds no built-in module: it is refused by name as one of the top level
/// names it, not as a module the native path does not know.
#[test]
fn an_import_of_a_unit_inside_a_block_is_refused_as_inside_a_block() {
    let imports = imports_of("c", false, &[]);
    let diagnostic = refused_alone("if 1:\n    import a.b.c\n? c.double(1)\n", &imports);
    assert_eq!(diagnostic.function, MODULE_BODY);
    assert_eq!((diagnostic.line, diagnostic.column), (2, 5));
    assert_eq!(
        diagnostic.message,
        "an import inside a block of the top level: an import binds at the top level of the file \
         alone"
    );
}

/// A call of a unit from a function the translation lifts (a lambda, the
/// body of a `try`, the helper of a default value, a nested function) or
/// through the pipeline operator is a call of the same declaration, which
/// the unit holds once; the verifier admits each Typed IR.
#[test]
fn a_call_of_a_unit_from_a_lifted_function_is_a_call_of_the_declaration() {
    let imports = imports_of("c", false, &[]);
    for source in [
        "import a.b.c\n\nxs = [1, 2]\n? xs.map(x => c.double(x))\n",
        "import a.b.c\n\ntry:\n    ? c.double(1)\ncatch e:\n    ? 0\n",
        "import a.b.c\n\nfn f(x: int = c.double(1)) -> int:\n    x\n\n? f()\n",
        "import a.b.c\n\nfn outer() -> int:\n    fn inner(x: int) -> int:\n        c.double(x)\n    \
         inner(2)\n\n? outer()\n",
        "import a.b.c\n\n? 3 |> c.double\n",
    ] {
        let translated = admitted(source, &imports);
        assert_eq!(
            declarations(&translated)
                .iter()
                .map(|f| f.name.as_str())
                .collect::<Vec<_>>(),
            [DOUBLE],
            "{source:?}"
        );
        verify_typed_ir(&translated.module)
            .unwrap_or_else(|error| panic!("{source:?}: the verifier refuses: {error}"));
    }
}

/// The entry points that translate one file alone take no unit: an import
/// of a path of several names is refused as before, and a built-in module
/// binds its name as before.
#[test]
fn the_entry_points_without_units_behave_as_before() {
    let source = "import a.b.c\n\n? c.double(3)\n";
    let refusal = "an import: the module `a.b.c` is not known to the native path; `math` and \
                   `list` are";
    let alone = match translate_module_with_ownership(&parsed(source), "program", source)
        .expect_err("refused without the units")
    {
        TranslateError::Outside(diagnostics) => diagnostics,
        TranslateError::Ownership(refusal) => panic!("an ownership refusal: {refusal:?}"),
    };
    let none = match translated(source, &Imports::none()).expect_err("refused with no unit") {
        TranslateError::Outside(diagnostics) => diagnostics,
        TranslateError::Ownership(refusal) => panic!("an ownership refusal: {refusal:?}"),
    };
    assert_eq!(
        alone, none,
        "the same diagnostics with no unit as without the units"
    );
    assert!(
        alone
            .iter()
            .any(|diagnostic| diagnostic.function == MODULE_BODY && diagnostic.message == refusal),
        "{alone:?}"
    );
    let math = admitted("import math\n\n? math.sqrt(16)\n", &Imports::none());
    assert!(
        declarations(&math).is_empty(),
        "a built-in module is no unit"
    );
    verify_typed_ir(&math.module).expect("the verifier admits the Typed IR");
}
