//! The driver over the units of a program ([`azro_codegen::program`];
//! AZ-0307): from one entry file, the units are discovered, gated once each,
//! translated with the interfaces of their dependencies and ordered as the
//! build lowers them, dependencies first and the entry last. Needs no LLVM:
//! the lowering of the units and the link are proven by the native tests of
//! `azroc` (`tests/build_program.rs`).
//!
//! Each test builds its program in a folder it creates under the folder of
//! temporary files of the process, and removes the folder when it ends.

use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::{Mutex, MutexGuard};

use azro_codegen::abi::mangle_function;
use azro_codegen::interface::{Entry, Interface};
use azro_codegen::program::{
    ProgramError, TranslatedProgram, TranslatedUnit, translate_program, translate_program_admitted,
};
use azro_codegen::units::{E_ENTRY, E_IMPORT_UNRESOLVED, W_IMPORT_CANDIDATES};
use azro_ir::{Function, Op, Type};
use azro_verify_pipeline::{
    Declared, Edition, Imports, MODULE_BODY, TranslateError, TranslationDiagnostic, gate_runs,
    verify_module, verify_module_in_program,
};

/// `mathx.az`: `add`, which the unit exports.
const MATHX: &str = "fn add(a: int, b: int) -> int:\n    a + b\n\nexport add\n";

/// `util.az`: it imports `mathx` for `add`, which `greet` calls, and exports
/// `greet`.
const UTIL: &str = "import mathx\n\nfn greet(name: str) -> str:\n    let n = mathx.add(2, 3)\n    \
                    $\"Hello, $name! ${n}\"\n\nexport greet\n";

/// `main.az`: it imports `util` and calls `util.greet("world")`.
const MAIN: &str = "import util\n\n? util.greet(\"world\")\n";

/// A program under test: a folder of `.az` files, removed at the end.
struct Project {
    folder: PathBuf,
}

/// Counts the projects, so that no two tests share a folder.
static PROJECTS: AtomicU64 = AtomicU64::new(0);

/// The tests that translate a verified unit hold this lock: they read the
/// counter of the gate of the process, which counts every gate of every
/// thread.
static GATE: Mutex<()> = Mutex::new(());

fn gate_lock() -> MutexGuard<'static, ()> {
    GATE.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

impl Project {
    /// An empty project; its entry is `main.az` once written.
    fn new(tag: &str) -> Self {
        let count = PROJECTS.fetch_add(1, Ordering::Relaxed);
        let folder = std::env::temp_dir().join(format!(
            "azro-codegen-program-{tag}-{}-{count}",
            std::process::id()
        ));
        fs::create_dir_all(&folder).expect("the folder of the project is created");
        Self { folder }
    }

    /// Writes `source` into the file at `relative`, creating its folders.
    fn write(&self, relative: &str, source: &str) {
        let file = self.folder.join(relative);
        if let Some(parent) = file.parent() {
            fs::create_dir_all(parent).expect("the folders of the file are created");
        }
        fs::write(&file, source).expect("the file is written");
    }

    /// The path of a file of the project.
    fn file(&self, relative: &str) -> PathBuf {
        self.folder.join(relative)
    }

    /// The entry of the program, `main.az`.
    fn entry(&self) -> PathBuf {
        self.file("main.az")
    }
}

impl Drop for Project {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.folder);
    }
}

/// The program of three files, with two imports: `main.az` imports `util`,
/// which imports `mathx`.
fn three_files(tag: &str) -> Project {
    let project = Project::new(tag);
    project.write("mathx.az", MATHX);
    project.write("util.az", UTIL);
    project.write("main.az", MAIN);
    project
}

/// The translation of the program of `project`, which translates.
fn translated(entry: &Path) -> TranslatedProgram {
    translate_program(entry).unwrap_or_else(|error| panic!("the program translates: {error}"))
}

/// The refusal of the program of `entry`.
fn refused(entry: &Path) -> ProgramError {
    translate_program(entry).expect_err("the program is refused")
}

/// The module names of the units, in the order of the build.
fn names(program: &TranslatedProgram) -> Vec<&str> {
    program
        .units
        .iter()
        .map(|unit| unit.module_name.as_str())
        .collect()
}

/// The unit whose module name is `name`.
fn unit<'program>(program: &'program TranslatedProgram, name: &str) -> &'program TranslatedUnit {
    program
        .units
        .iter()
        .find(|unit| unit.module_name == name)
        .unwrap_or_else(|| panic!("no unit `{name}`"))
}

/// The function `name` of the Typed IR of `unit`.
fn function<'unit>(unit: &'unit TranslatedUnit, name: &str) -> &'unit Function {
    unit.translated
        .module
        .functions
        .iter()
        .find(|function| function.name.as_str() == name)
        .unwrap_or_else(|| panic!("no function `{name}` in `{}`", unit.module_name))
}

/// The names of the functions of the Typed IR of `unit` that are declarations
/// of a function of another unit: a mangled symbol.
fn declarations(unit: &TranslatedUnit) -> Vec<&str> {
    unit.translated
        .module
        .functions
        .iter()
        .filter(|function| function.name.as_str().starts_with("azro_fn_"))
        .map(|function| function.name.as_str())
        .collect()
}

/// The callees of the `call` instructions of `function`, in order.
fn calls(function: &Function) -> Vec<&str> {
    function
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .filter_map(|instruction| match &instruction.op {
            Op::Call { callee, .. } => Some(callee.as_str()),
            _ => None,
        })
        .collect()
}

/// The diagnostics of the refusal of the translation of a unit.
fn outside(error: &TranslateError) -> &Vec<TranslationDiagnostic> {
    match error {
        TranslateError::Outside(diagnostics) => diagnostics,
        TranslateError::Ownership(refusal) => {
            panic!("an ownership refusal, not a construct outside the subset: {refusal:?}")
        }
    }
}

/// The unit of the program the error is about, with the diagnostics of the
/// translation that refused it.
fn translated_unit(error: &ProgramError) -> (&Path, &Vec<TranslationDiagnostic>) {
    match error {
        ProgramError::Translate { file, error } => (file, outside(error)),
        other => panic!("a construct outside the subset refuses a unit: {other}"),
    }
}

/// Three files with two imports translate into three units in the order of
/// the build: `mathx`, which `util` imports, `util`, which `main` imports,
/// and `main`. The Typed IR of a unit holds the declaration of every
/// function of another unit it calls, named by the symbol of the function in
/// its unit, and the module body of the entry begins with one call of the
/// body of each other unit, in that order.
#[test]
fn three_files_translate_into_three_units_in_the_order_of_the_build() {
    let project = three_files("order");
    let program = translated(&project.entry());
    assert_eq!(names(&program), ["mathx", "util", "main"]);
    assert_eq!(
        program.root,
        fs::canonicalize(&project.folder).expect("the folder of the program")
    );
    assert!(program.warnings.is_empty(), "{:?}", program.warnings);

    let util = unit(&program, "util");
    assert_eq!(util.path, Path::new("util.az"));
    assert_eq!(util.translated.module.name, "util");
    assert_eq!(
        declarations(util),
        [mangle_function("mathx", "add").as_str()]
    );
    assert_eq!(
        calls(function(util, "greet")),
        [mangle_function("mathx", "add").as_str()]
    );
    assert!(
        calls(function(util, MODULE_BODY)).is_empty(),
        "a unit that is not the entry calls no body"
    );

    let main = unit(&program, "main");
    assert_eq!(main.path, Path::new("main.az"));
    let greet = mangle_function("util", "greet");
    let mathx_body = mangle_function("mathx", MODULE_BODY);
    let util_body = mangle_function("util", MODULE_BODY);
    assert_eq!(
        declarations(main),
        [greet.as_str(), util_body.as_str(), mathx_body.as_str()]
    );
    assert_eq!(
        calls(function(main, MODULE_BODY)),
        [mathx_body.as_str(), util_body.as_str(), greet.as_str()]
    );
    for declaration in main
        .translated
        .module
        .functions
        .iter()
        .filter(|f| f.name.as_str().starts_with("azro_fn_"))
    {
        assert!(declaration.blocks.is_empty() && declaration.slots.is_empty());
    }
}

/// The interface of a unit that is not the entry lists its exports with the
/// signature the Typed IR gives them after inference, and the body of the
/// unit; the entry has no interface.
#[test]
fn the_interface_of_a_unit_lists_its_exports_and_its_body_and_the_entry_has_none() {
    let project = three_files("interfaces");
    let program = translated(&project.entry());
    assert_eq!(
        unit(&program, "util").interface,
        Some(Interface {
            module_name: "util".to_owned(),
            entries: vec![
                Entry {
                    name: "greet".to_owned(),
                    params: vec![Type::Str],
                    result: Type::Str,
                    declared: None,
                },
                Entry {
                    name: MODULE_BODY.to_owned(),
                    params: Vec::new(),
                    result: Type::None,
                    declared: None,
                },
            ],
        })
    );
    assert_eq!(
        unit(&program, "mathx").interface,
        Some(Interface {
            module_name: "mathx".to_owned(),
            entries: vec![
                Entry {
                    name: "add".to_owned(),
                    params: vec![Type::Int, Type::Int],
                    result: Type::Int,
                    declared: None,
                },
                Entry {
                    name: MODULE_BODY.to_owned(),
                    params: Vec::new(),
                    result: Type::None,
                    declared: None,
                },
            ],
        })
    );
    assert_eq!(unit(&program, "main").interface, None);
}

/// A `from` import binds the function itself: the Typed IR of the entry
/// holds the declaration of the function of its unit under its mangled
/// symbol, and the call goes to that declaration; the alias of the statement
/// is the name the source calls.
#[test]
fn a_from_import_binds_the_function_in_the_names_of_the_unit() {
    let project = Project::new("from");
    project.write("mathx.az", MATHX);
    project.write("util.az", UTIL);
    project.write(
        "main.az",
        "from util import greet\nfrom mathx import add as plus\n\n? greet(\"world\")\n? plus(1, 2)\n",
    );
    let program = translated(&project.entry());
    assert_eq!(names(&program), ["mathx", "util", "main"]);
    let main = unit(&program, "main");
    let greet = mangle_function("util", "greet");
    let add = mangle_function("mathx", "add");
    assert_eq!(
        declarations(main),
        [
            greet.as_str(),
            mangle_function("util", MODULE_BODY).as_str(),
            add.as_str(),
            mangle_function("mathx", MODULE_BODY).as_str()
        ],
        "in the sorted order of the symbols"
    );
    assert_eq!(
        calls(function(main, MODULE_BODY)),
        [
            mangle_function("mathx", MODULE_BODY).as_str(),
            mangle_function("util", MODULE_BODY).as_str(),
            greet.as_str(),
            add.as_str(),
        ]
    );
}

/// A name a unit does not export refuses the program, by name and where it
/// stands (E-IMPORT-NOT-EXPORTED): at the `from` import and at a reference
/// through a module binding. The error names the file of the unit that
/// refers to the name, and its text prefixes each diagnostic with that file.
#[test]
fn a_name_a_unit_does_not_export_refuses_the_program_and_names_the_file_of_the_reference() {
    for main in [
        "from util import hidden\n\n? hidden(1)\n",
        "import util\n\n? util.hidden(1)\n",
    ] {
        let project = Project::new("not-exported");
        project.write(
            "util.az",
            "fn double(x: int) -> int:\n    x * 2\n\nfn hidden():\n    7\n\nexport double\n",
        );
        project.write("main.az", main);
        let error = refused(&project.entry());
        let (file, diagnostics) = translated_unit(&error);
        assert_eq!(
            file,
            Path::new("main.az"),
            "the entry under the root: {error}"
        );
        assert!(
            diagnostics.iter().any(|diagnostic| {
                diagnostic.message.contains("E-IMPORT-NOT-EXPORTED")
                    && diagnostic.message.contains("`hidden`")
            }),
            "{diagnostics:?}"
        );
        let text = error.to_string();
        assert!(
            text.starts_with("main.az:") && text.contains("E-IMPORT-NOT-EXPORTED"),
            "{text}"
        );
        // The note lists the exported names of the module (R-R2).
        assert!(
            diagnostics.iter().any(|diagnostic| diagnostic
                .message
                .ends_with("\n  the module `util` exports `double`")),
            "{diagnostics:?}"
        );
        assert!(
            text.contains("\n  the module `util` exports `double`"),
            "{text}"
        );
    }
}

/// The note of E-IMPORT-NOT-EXPORTED lists the exported names of the module
/// in the order of its interface, or says that the module exports nothing
/// (R-R2): one line after the message, indented by two spaces, at the `from`
/// import and at a reference through a module binding alike. The body of
/// the unit is not an exported name.
#[test]
fn the_note_of_a_name_a_unit_does_not_export_lists_the_exported_names_of_the_module() {
    for (unit, note) in [
        (
            "fn zeta():\n    1\n\nfn alpha():\n    2\n\nfn hidden():\n    3\n\nexport zeta\nexport \
             alpha\n",
            "the module `util` exports `alpha` and `zeta`",
        ),
        ("fn hidden():\n    7\n", "the module `util` exports nothing"),
    ] {
        for main in [
            "from util import hidden\n\n? hidden(1)\n",
            "import util\n\n? util.hidden(1)\n",
        ] {
            let project = Project::new("not-exported-note");
            project.write("util.az", unit);
            project.write("main.az", main);
            let error = refused(&project.entry());
            let (_, diagnostics) = translated_unit(&error);
            let diagnostic = diagnostics
                .iter()
                .find(|diagnostic| diagnostic.message.contains("E-IMPORT-NOT-EXPORTED"))
                .expect("the refusal of the name");
            assert_eq!(
                diagnostic.message,
                format!(
                    "the function `hidden` of the module `util`, which does not export it: a module \
                     exports its functions by `export` (E-IMPORT-NOT-EXPORTED)\n  {note}"
                ),
                "{unit:?} / {main:?}"
            );
            // The rendered error writes the diagnostic in the form of the
            // discovery: the code in its brackets, then the note that names
            // where the construct stands, then the note of the message, each
            // on its own line, indented by two spaces.
            assert!(
                error.to_string().contains(&format!(
                    "error[E-IMPORT-NOT-EXPORTED]: the function `hidden` of the module `util`, \
                     which does not export it: a module exports its functions by `export`\n  in \
                     the top level of the file\n  {note}"
                )),
                "{error}"
            );
        }
    }
}

/// A local of a function that hides a module binding of the unit hides it
/// in its scope, and the translation warns without refusing (the choice 19
/// of the design): one warning per parameter and per statement that binds
/// such a local, whose note names the hidden binding and the import
/// statement that binds it. A function without such a local, and a local
/// that hides a name a `from` import binds, give none.
#[test]
fn a_local_that_hides_a_module_binding_of_the_unit_warns_and_refuses_nothing() {
    let project = Project::new("hidden-module-binding");
    project.write(
        "util.az",
        "fn greet(name: str) -> str:\n    name\n\nexport greet\n",
    );
    let source = "import util as u\n\nfn f(u: int) -> int:\n    u\n\nfn g():\n    let u = 1\n    \
                  u\n\nfn h(u2: int) -> int:\n    u2\n\n? f(1)\n? u.greet(\"world\")\n";
    project.write("main.az", source);

    // No refusal: the local wins in its scope, as before. The program warns
    // of the two locals, as the tests below read.
    let program = translated(&project.entry());
    assert_eq!(names(&program), ["util", "main"]);
    assert_eq!(program.warnings.len(), 2, "{:?}", program.warnings);

    // The warnings of the entry unit, as its translation reads its imports.
    let module = azro_parser::parse(source).expect("the entry parses");
    let imports = Imports {
        entry: true,
        modules: std::collections::BTreeMap::from([(
            "u".to_owned(),
            azro_verify_pipeline::Interface {
                module_name: "util".to_owned(),
                entries: Vec::new(),
            },
        )]),
        names: std::collections::BTreeMap::new(),
        bodies: vec!["util".to_owned()],
    };
    let warnings = imports.hidden_module_warnings(&module, source);
    assert_eq!(warnings.len(), 2, "{warnings:?}");
    assert!(
        warnings
            .iter()
            .all(|warning| warning.code.starts_with("W-")),
        "{warnings:?}"
    );
    assert_eq!(
        warnings[0].to_string(),
        "3:1: warning[W-HIDDEN-MODULE-BINDING]: the parameter `u` of \
                 `f` hides the module binding `u` in its scope: `u.f(...)` calls no function of the \
                 unit there\n  `u` is bound to the module `util` by the import statement at 1:1: \
                 `import util as u`"
    );
    assert_eq!(warnings[1].line, 7, "{warnings:?}");
    assert_eq!(warnings[1].column, 5, "{warnings:?}");
    assert!(
        warnings[1].message.starts_with(
            "the local `u` of `g`, bound here, hides the module \
                binding `u` in its scope"
        ),
        "{warnings:?}"
    );
    assert_eq!(warnings[1].notes, warnings[0].notes, "{warnings:?}");

    // A local of another name hides nothing.
    let imports = Imports {
        entry: true,
        modules: std::collections::BTreeMap::new(),
        names: std::collections::BTreeMap::from([(
            "greet".to_owned(),
            azro_verify_pipeline::Interface {
                module_name: "util".to_owned(),
                entries: Vec::new(),
            },
        )]),
        bodies: vec!["util".to_owned()],
    };
    let source = "from util import greet\n\nfn f(greet: int) -> int:\n    greet\n";
    let module = azro_parser::parse(source).expect("the entry parses");
    assert!(imports.hidden_module_warnings(&module, source).is_empty());
}

/// The driver warns of the locals that hide a module binding with the file
/// of their unit (the choice 19 of the multi-file build): a program whose
/// functions hide a binding translates, nothing is refused, and its warnings
/// hold one diagnostic per local at the position of the statement that binds
/// it, or of the function for a parameter, with the message and the note of
/// the warning of the translation. The entry is warned of as a unit read
/// from its file by `translate_program` and as `translate_program_admitted`
/// holds it.
#[test]
fn the_program_warns_of_a_local_that_hides_a_module_binding_at_its_position() {
    let project = Project::new("hidden-in-program");
    project.write("mathx.az", MATHX);
    project.write(
        "util.az",
        "import mathx as m\n\nfn show() -> int:\n    let m = 1\n    m\n\nexport show\n",
    );
    let entry = "import util as u\n\nfn f(u: int) -> int:\n    u\n\n? f(1)\n? u.show()\n";
    project.write("main.az", entry);
    let module = azro_parser::parse(entry).expect("the entry parses");

    let held = translate_program_admitted(&project.entry(), entry, &module, None)
        .unwrap_or_else(|error| panic!("the program translates: {error}"));
    for program in [translated(&project.entry()), held] {
        assert_eq!(names(&program), ["mathx", "util", "main"]);
        assert_eq!(program.warnings.len(), 2, "{:?}", program.warnings);
        assert_eq!(
            program.warnings[0].to_string(),
            "main.az:3:1: warning[W-HIDDEN-MODULE-BINDING]: the parameter `u` of `f` hides the \
             module binding `u` in its scope: `u.f(...)` calls no function of the unit there\n  \
             `u` is bound to the module `util` by the import statement at 1:1: `import util as u`"
        );
        let local = &program.warnings[1];
        assert_eq!(local.code, "W-HIDDEN-MODULE-BINDING");
        assert_eq!(local.file, Path::new("util.az"));
        assert_eq!(
            (local.line, local.column),
            (4, 5),
            "the statement, not the function"
        );
        assert_eq!(
            local.to_string(),
            "util.az:4:5: warning[W-HIDDEN-MODULE-BINDING]: the local `m` of `show`, bound here, \
             hides the module binding `m` in its scope: `m.f(...)` calls no function of the unit \
             there\n  `m` is bound to the module `mathx` by the import statement at 1:1: \
             `import mathx as m`"
        );
    }
}

/// A program without a hidden binding holds no such warning: its units
/// import modules and bind locals of other names, the name of a unit under
/// an alias included, which hides nothing.
#[test]
fn a_program_without_a_hidden_binding_holds_no_such_warning() {
    let project = Project::new("no-hidden-binding");
    project.write("mathx.az", MATHX);
    project.write(
        "util.az",
        "import mathx as m\n\nfn twice(mathx: int) -> int:\n    let x = mathx\n    m.add(x, x)\n\n\
         export twice\n",
    );
    project.write(
        "main.az",
        "import util\nfrom mathx import add\n\n? util.twice(add(2, 3))\n",
    );
    let program = translated(&project.entry());
    assert_eq!(names(&program), ["mathx", "util", "main"]);
    assert!(program.warnings.is_empty(), "{:?}", program.warnings);
}

/// The warnings of the discovery and those of the translations of the units
/// come sorted together by (file, line, column) (R-R5): a local of a unit
/// whose file comes first is warned of before the warning of the discovery
/// on the entry, and a local of the entry after it.
#[test]
fn the_warnings_of_the_discovery_and_of_the_translations_come_sorted_together() {
    let project = Project::new("warnings-sorted");
    project.write("mathx.az", MATHX);
    project.write("util.az", UTIL);
    project.write(
        "util/lib.az",
        "fn greet(name: string) -> string:\n    \"other\"\n\nexport greet\n",
    );
    project.write(
        "alpha.az",
        "import mathx as b\n\nfn f(b: int) -> int:\n    b\n\nexport f\n",
    );
    project.write(
        "main.az",
        "import util\nimport alpha as a\n\nfn h(a: int) -> int:\n    a\n\n? h(1)\n? a.f(2)\n\
         ? util.greet(\"world\")\n",
    );
    let program = translated(&project.entry());
    let at: Vec<(&Path, u32, u32, &str)> = program
        .warnings
        .iter()
        .map(|warning| {
            (
                warning.file.as_path(),
                warning.line,
                warning.column,
                warning.code,
            )
        })
        .collect();
    assert_eq!(
        at,
        [
            (Path::new("alpha.az"), 3, 1, "W-HIDDEN-MODULE-BINDING"),
            (Path::new("main.az"), 1, 1, W_IMPORT_CANDIDATES),
            (Path::new("main.az"), 4, 1, "W-HIDDEN-MODULE-BINDING"),
        ],
        "{:?}",
        program.warnings
    );
}

/// A construct outside the subset in the second unit refuses the program,
/// and the error names that unit: the file of the unit, the position of the
/// construct, its message, then the function that holds it.
#[test]
fn a_construct_outside_the_subset_in_the_second_unit_names_that_unit() {
    let project = Project::new("outside");
    project.write("mathx.az", MATHX);
    project.write(
        "util.az",
        "import mathx\n\nfn show():\n    for x in \"a\" + \"b\"\n        ? x\n\nexport show\n",
    );
    project.write("main.az", "import util\n\n? util.show()\n");
    let error = refused(&project.entry());
    let (file, diagnostics) = translated_unit(&error);
    assert_eq!(file, Path::new("util.az"), "{error}");
    assert_eq!(diagnostics[0].function, "show", "{diagnostics:?}");
    assert!(
        diagnostics[0].message.contains("`for` loop"),
        "{diagnostics:?}"
    );
    let text = error.to_string();
    assert!(
        text.starts_with(&format!("util.az:{}: error: ", diagnostics[0].position()))
            && text.contains("`for` loop\n  in the function `show`"),
        "{text}"
    );
}

/// One spelling of the path of a unit in every diagnostic of a build, the
/// discovery's on every platform (AZ-0349): a unit in a folder is
/// `util/text.az`, `/` between its folders, in a refusal of the discovery,
/// of the translation and of the gate alike. The path of the unit on disk
/// carries the separator of the platform, `\` on Windows.
#[test]
fn a_unit_in_a_folder_is_spelled_with_a_slash_by_the_discovery_and_by_the_translation() {
    // The discovery refuses the program: the unit imports a file that is not.
    let project = Project::new("spelled-discovery");
    project.write(
        "util/text.az",
        "import nope\n\nfn f() -> int:\n    1\n\nexport f\n",
    );
    project.write("main.az", "import util.text\n\n? text.f()\n");
    let error = refused(&project.entry());
    assert!(
        error
            .to_string()
            .starts_with("util/text.az:1:1: error[E-IMPORT-UNRESOLVED]: `nope` names no file\n"),
        "the discovery: {error}"
    );

    // The translation refuses the program: a construct outside the subset in
    // the unit, which the entry imports through its dotted path.
    let project = Project::new("spelled-translation");
    project.write(
        "util/text.az",
        "fn show():\n    for x in \"a\" + \"b\"\n        ? x\n\nexport show\n",
    );
    project.write("main.az", "import util.text\n\n? text.show()\n");
    let error = refused(&project.entry());
    let (file, diagnostics) = translated_unit(&error);
    assert_eq!(file, Path::new("util/text.az"), "{error}");
    let text = error.to_string();
    assert!(
        text.starts_with(&format!(
            "util/text.az:{}: error: ",
            diagnostics[0].position()
        )) && text.contains("\n  in the function `show`"),
        "the translation: {text}"
    );

    // The gate refuses the program: a verified unit whose obligation is not
    // proved, named under the root in the header and in every line of its
    // report.
    let _guard = gate_lock();
    let project = Project::new("spelled-gate");
    project.write(
        "util/text.az",
        "@verify contracts\n\nfn double(x: int) -> int\n    requires x < 1000\n    ensures result == x + 2\n    \
         x + 1\n\nexport double\n",
    );
    project.write("main.az", "import util.text\n\n? text.double(1)\n");
    let error = refused(&project.entry());
    let ProgramError::Gate { file, .. } = &error else {
        panic!("the gate refuses the unit: {error}");
    };
    assert_eq!(file, Path::new("util/text.az"), "{error}");
    let text = error.to_string();
    assert!(
        text.starts_with(
            "`util/text.az`: a verified file that the verification refuses (a required obligation is \
             not proved)\n  util/text.az: ",
        ),
        "the gate: {text}"
    );
}

/// The diagnostics of the discovery come first: an import path that names no
/// file refuses the program before any unit is translated, even one whose
/// translation would refuse too, and the error is the diagnostics of the
/// discovery, with their file.
#[test]
fn the_diagnostics_of_the_discovery_come_first() {
    let project = Project::new("discovery");
    project.write(
        "util.az",
        "fn show():\n    for x in \"a\" + \"b\"\n        ? x\n\nexport show\n",
    );
    project.write("main.az", "import nope\nimport util\n\n? util.show()\n");
    let error = refused(&project.entry());
    let ProgramError::Discovery(diagnostics) = &error else {
        panic!("the discovery refuses the program first: {error}");
    };
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert_eq!(diagnostics[0].code, E_IMPORT_UNRESOLVED);
    assert_eq!(diagnostics[0].file, Path::new("main.az"));
    assert!(
        error
            .to_string()
            .starts_with("main.az:1:1: error[E-IMPORT-UNRESOLVED]: `nope` names no file"),
        "{error}"
    );
}

/// An entry that is no `.az` file refuses the program with the diagnostic of
/// the discovery.
#[test]
fn an_entry_that_is_no_file_is_refused_by_the_discovery() {
    let project = Project::new("no-entry");
    let ProgramError::Discovery(diagnostics) = refused(&project.file("missing.az")) else {
        panic!("the discovery refuses the entry");
    };
    assert_eq!(diagnostics.len(), 1);
    assert_eq!(diagnostics[0].code, E_ENTRY);
}

/// The warnings of the discovery come with the program, which translates:
/// an import path that names two files takes the first and warns.
#[test]
fn the_warnings_of_the_discovery_come_with_the_program() {
    let project = Project::new("warnings");
    project.write("mathx.az", MATHX);
    project.write("util.az", UTIL);
    project.write(
        "util/lib.az",
        "fn greet(name: string) -> string:\n    \"other\"\n\nexport greet\n",
    );
    project.write("main.az", MAIN);
    let program = translated(&project.entry());
    assert_eq!(names(&program), ["mathx", "util", "main"]);
    assert_eq!(
        unit(&program, "util").path,
        Path::new("util.az"),
        "the first candidate is read"
    );
    assert_eq!(program.warnings.len(), 1, "{:?}", program.warnings);
    assert_eq!(program.warnings[0].code, W_IMPORT_CANDIDATES);
    assert_eq!(program.warnings[0].file, Path::new("main.az"));
}

/// A verified unit the gate refuses refuses the program: the error names the
/// unit and carries the report of the gate; the gate ran once, on that unit
/// alone, and no unit after it is translated, the entry holding a construct
/// outside the subset included.
#[test]
fn a_verified_unit_the_gate_refuses_refuses_the_program_with_its_report() {
    let _guard = gate_lock();
    let project = Project::new("gate-refused");
    project.write("mathx.az", MATHX);
    project.write(
        "util.az",
        "@verify contracts\n\nfn double(x: int) -> int\n    requires x < 1000\n    ensures result == x + 2\n    \
         x + 1\n\nexport double\n",
    );
    project.write(
        "main.az",
        "import util\n\nfor x in \"a\" + \"b\"\n    ? x\n",
    );
    let before = gate_runs();
    let error = refused(&project.entry());
    assert_eq!(
        gate_runs(),
        before + 1,
        "the gate ran once, on the verified unit"
    );
    let ProgramError::Gate { file, report } = &error else {
        panic!("the gate refuses the unit: {error}");
    };
    assert_eq!(file, Path::new("util.az"));
    assert!(
        report.is_verified() && !report.artifact_permitted,
        "{error}"
    );
    assert!(
        !report.failed().is_empty(),
        "the report holds the violated obligation"
    );
    assert!(
        error.to_string().starts_with(&format!(
            "`{}`: a verified file that the verification refuses (a required obligation is not proved)",
            "util.az"
        )),
        "{error}"
    );
}

/// A verified unit the gate admits is translated as its ordinary twin: the
/// gate ran once on it, its export is in its interface with its signature,
/// and the entry calls it through the declaration of that function. The
/// verified unit imports no file here; a verified unit that imports one is
/// gated with it (AZ-0313).
#[test]
fn a_verified_unit_the_gate_admits_is_translated_and_gated_once() {
    let _guard = gate_lock();
    let project = Project::new("gate-admitted");
    project.write(
        "util.az",
        "@verify contracts\n\nfn double(x: int) -> int\n    requires x < 1000\n    ensures result == x + 1\n    \
         x + 1\n\nexport double\n",
    );
    project.write("main.az", "import util\n\n? util.double(1)\n");
    let before = gate_runs();
    let program = translated(&project.entry());
    assert_eq!(
        gate_runs(),
        before + 1,
        "the gate ran once, on the verified unit"
    );
    assert_eq!(names(&program), ["util", "main"]);
    let util = unit(&program, "util");
    assert_eq!(
        util.interface,
        Some(Interface {
            module_name: "util".to_owned(),
            entries: vec![
                Entry {
                    name: "double".to_owned(),
                    params: vec![Type::Int],
                    result: Type::Int,
                    declared: None,
                },
                Entry {
                    name: MODULE_BODY.to_owned(),
                    params: Vec::new(),
                    result: Type::None,
                    declared: None,
                },
            ],
        })
    );
    assert_eq!(
        calls(function(unit(&program, "main"), MODULE_BODY)),
        [
            mangle_function("util", MODULE_BODY).as_str(),
            mangle_function("util", "double").as_str(),
        ]
    );
}

/// A verified entry that imports a unit and calls its export: the file of the
/// tests below.
const VERIFIED_ENTRY: &str = "@verify contracts\n\nimport util\n\n? util.double(2)\n";

/// A verified entry that imports a unit and calls its export passes the gate
/// inside its program: the gate binds the units the driver resolved, so the
/// import of the unit is no construct outside the fragment and the call of
/// the exported function is translated and checked. The gate ran once, on
/// the entry, and the Typed IR of the entry holds the declaration of that
/// function.
#[test]
fn a_verified_entry_that_imports_a_unit_and_calls_its_export_passes_the_gate_once() {
    let _guard = gate_lock();
    let project = Project::new("gate-entry-units");
    project.write(
        "util.az",
        "fn double(x: int) -> int:\n    x + x\n\nexport double\n",
    );
    project.write("main.az", VERIFIED_ENTRY);
    let before = gate_runs();
    let program = translated(&project.entry());
    assert_eq!(gate_runs(), before + 1, "the gate ran once, on the entry");
    assert_eq!(names(&program), ["util", "main"]);
    let main = unit(&program, "main");
    let double = mangle_function("util", "double");
    assert!(
        declarations(main).contains(&double.as_str()),
        "the entry declares the function of its unit: {:?}",
        declarations(main)
    );
    assert!(
        calls(function(main, MODULE_BODY)).contains(&double.as_str()),
        "the module body of the entry calls the function of its unit"
    );
}

/// The same verified entry alone, without the unit it imports, is refused by
/// the discovery of the program (`E-IMPORT-UNRESOLVED`), before any gate
/// runs.
#[test]
fn a_verified_file_alone_that_imports_a_unit_is_refused_by_the_discovery() {
    let _guard = gate_lock();
    let project = Project::new("gate-entry-alone");
    project.write("main.az", VERIFIED_ENTRY);
    let before = gate_runs();
    let error = refused(&project.entry());
    assert_eq!(
        gate_runs(),
        before,
        "no gate ran: the discovery refuses first"
    );
    let ProgramError::Discovery(diagnostics) = &error else {
        panic!("the discovery refuses the entry: {error}");
    };
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.code == E_IMPORT_UNRESOLVED),
        "{error}"
    );
}

/// The gate alone on the same verified entry: without the units it refuses
/// the import as before, with the text of a module outside the subset; with
/// the units the driver resolved it admits the file, and no line of its
/// report names an import unknown to the native path or a callee outside the
/// file.
#[test]
fn the_gate_binds_the_units_it_is_given_and_refuses_the_import_without_them() {
    let _guard = gate_lock();
    let module = azro_parser::parse(VERIFIED_ENTRY).expect("the entry parses");
    let edition = Edition::open_default();
    let alone = verify_module(&module, &edition, VERIFIED_ENTRY);
    assert!(
        !alone.artifact_permitted,
        "a file alone keeps today's refusal"
    );
    assert!(
        alone
            .describe()
            .iter()
            .any(|line| line
                .contains("an import: the module `util` is not known to the native path")),
        "{}",
        alone.describe().join("\n")
    );
    let mut imports = azro_verify_pipeline::Imports::none();
    imports.entry = true;
    imports.modules.insert(
        "util".to_owned(),
        azro_verify_pipeline::Interface {
            module_name: "util".to_owned(),
            entries: vec![azro_verify_pipeline::Entry {
                name: "double".to_owned(),
                params: vec![Type::Int],
                result: Type::Int,
                declared: None,
            }],
        },
    );
    let bound = verify_module_in_program(&module, &edition, VERIFIED_ENTRY, &imports);
    assert!(
        bound.is_verified() && bound.artifact_permitted && bound.diagnostics.is_empty(),
        "{}",
        bound.describe().join("\n")
    );
    assert!(
        bound
            .describe()
            .iter()
            .all(|line| !line.contains("not known to the native path")
                && !line.contains("not in the file")),
        "{}",
        bound.describe().join("\n")
    );
}

/// A file alone is a program of one unit: the entry, with no interface, no
/// declaration of another unit and no body to call first.
#[test]
fn a_file_alone_is_a_program_of_one_unit() {
    let project = Project::new("alone");
    project.write("main.az", "fn inc(x: int) -> int:\n    x + 1\n\n? inc(1)\n");
    let program = translated(&project.entry());
    assert_eq!(names(&program), ["main"]);
    assert_eq!(
        program.root,
        fs::canonicalize(&project.folder).expect("the folder")
    );
    let main = unit(&program, "main");
    assert_eq!(main.path, Path::new("main.az"));
    assert_eq!(main.interface, None);
    assert!(declarations(main).is_empty());
    assert_eq!(calls(function(main, MODULE_BODY)), ["inc"]);
    assert!(program.warnings.is_empty());
}

/// The entry a command holds, with the report of the gate it ran, is not
/// gated again: the program of one unit translates from the text of the
/// command, and the gate ran once in all. Without a report, a verified entry
/// goes through the gate inside its translation, once as well.
#[test]
fn an_entry_a_command_admitted_is_not_gated_again() {
    let _guard = gate_lock();
    let source = "@verify contracts\n\nfn inc(x: int) -> int\n    requires x < 1000\n    ensures result == x + 1\n    \
                  x + 1\n\n? inc(1)\n";
    let project = Project::new("admitted");
    project.write("main.az", source);
    let entry = project.entry();
    let module = azro_parser::parse(source).expect("the entry parses");

    let before = gate_runs();
    let report = verify_module(&module, &Edition::open_default(), source);
    assert_eq!(gate_runs(), before + 1, "the command runs the gate once");
    let program = translate_program_admitted(&entry, source, &module, Some(&report))
        .unwrap_or_else(|error| panic!("the program translates: {error}"));
    assert_eq!(gate_runs(), before + 1, "the translation runs no gate");
    assert_eq!(names(&program), ["main"]);
    assert_eq!(
        calls(function(unit(&program, "main"), MODULE_BODY)),
        ["inc"]
    );

    let before = gate_runs();
    let program = translate_program_admitted(&entry, source, &module, None)
        .unwrap_or_else(|error| panic!("the program translates: {error}"));
    assert_eq!(
        gate_runs(),
        before + 1,
        "the gate runs inside the translation, once"
    );
    assert_eq!(names(&program), ["main"]);

    // A verified entry the gate refuses, handed to the translation without
    // the report of the gate: the refusal of the translation, as the routes
    // that hold no report know it.
    let refused = "@verify contracts\n\nfn inc(x: int) -> int\n    requires x < 1000\n    ensures result == x + 2\n    \
                   x + 1\n\n? inc(1)\n";
    let module = azro_parser::parse(refused).expect("the entry parses");
    let error = translate_program_admitted(&entry, refused, &module, None).expect_err("refused");
    let (file, diagnostics) = translated_unit(&error);
    assert_eq!(file, Path::new("main.az"));
    assert!(
        diagnostics[0]
            .message
            .contains("a verified file the verification refuses"),
        "{diagnostics:?}"
    );
}

/// An entry the command holds without a file is the program of that one
/// unit: its root is the folder of the entry as it was given, and nothing
/// is discovered.
#[test]
fn an_entry_without_a_file_is_the_program_of_its_one_unit() {
    let source = "fn inc(x: int) -> int:\n    x + 1\n\n? inc(1)\n";
    let module = azro_parser::parse(source).expect("the entry parses");
    let entry = Path::new("dir/alone.az");
    let program = translate_program_admitted(entry, source, &module, None)
        .unwrap_or_else(|error| panic!("the program translates: {error}"));
    assert_eq!(names(&program), ["alone"]);
    assert_eq!(program.root, Path::new("dir"));
    assert_eq!(unit(&program, "alone").path, Path::new("alone.az"));
    assert_eq!(unit(&program, "alone").interface, None);
    assert!(program.warnings.is_empty());
    let entry = Path::new("flat.az");
    let program = translate_program_admitted(entry, source, &module, None)
        .unwrap_or_else(|error| panic!("the program translates: {error}"));
    assert_eq!(program.root, Path::new(""));
    assert_eq!(names(&program), ["flat"]);
}

/// A unit exports `fn make() -> list` and `fn settings() -> dict`, and its
/// importer calls `make().append(1)` through a `from` import (AZ-0314): the
/// interface of the unit lists `make` and `settings` with the collection
/// their file declares beside the `dynamic` type of their definitions, the
/// Typed IR of the importer carries the declarations with that type (the
/// ABI), and the calls are translated as the calls on a list and on a dict
/// the translation knows. The entry of a function without an annotation is
/// unchanged.
#[test]
fn a_result_annotated_list_or_dict_reaches_the_importer_as_that_collection() {
    let project = Project::new("declared-list");
    project.write(
        "util.az",
        "fn make() -> list:\n    [1, 2]\n\nfn settings() -> dict:\n    {\"a\": 1}\n\n\
         fn seven():\n    7\n\nexport make\nexport settings\nexport seven\n",
    );
    project.write(
        "main.az",
        "from util import make\nfrom util import settings\nfrom util import seven\n\n\
         make().append(1)\nxs = make()\nxs.append(5)\n? len(xs)\n? len(settings())\n\
         ? settings()[\"a\"]\n? seven() + 1\n",
    );
    let program = translated(&project.entry());
    assert_eq!(names(&program), ["util", "main"]);
    let util = unit(&program, "util");
    let entry = |name: &str, result: Type, declared: Option<Declared>| Entry {
        name: name.to_owned(),
        params: Vec::new(),
        result,
        declared,
    };
    assert_eq!(
        util.interface,
        Some(Interface {
            module_name: "util".to_owned(),
            entries: vec![
                entry("make", Type::Dynamic, Some(Declared::List)),
                entry(MODULE_BODY, Type::None, None),
                entry("settings", Type::Dynamic, Some(Declared::Dict)),
                entry("seven", Type::Int, None),
            ],
        })
    );
    // The importer: one declaration per function, with the type of the
    // definition; the append and the two lengths on the results of the calls.
    let main = unit(&program, "main");
    let make = mangle_function("util", "make");
    let settings = mangle_function("util", "settings");
    let seven = mangle_function("util", "seven");
    assert_eq!(declarations(main).len(), 4, "three functions and the body");
    for (symbol, result) in [
        (&make, Type::Dynamic),
        (&settings, Type::Dynamic),
        (&seven, Type::Int),
    ] {
        let declaration = main
            .translated
            .module
            .functions
            .iter()
            .find(|function| function.name.as_str() == symbol.as_str())
            .unwrap_or_else(|| panic!("the declaration of `{symbol}`"));
        assert_eq!(declaration.result, result, "`{symbol}`");
    }
    let body = function(main, MODULE_BODY);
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
    let appends = ops
        .iter()
        .filter(|op| matches!(op, Op::ListAppend { .. }))
        .count();
    assert_eq!(appends, 2, "make().append(1) and xs.append(5): {ops:?}");
    assert!(
        ops.iter()
            .any(|op| matches!(op, Op::ListAppend { list, .. } if *list == result_of(&make))),
        "the first append takes the result of the call of `make` as its list: {ops:?}"
    );
    let lengths: Vec<&Op> = ops
        .iter()
        .copied()
        .filter(|op| matches!(op, Op::ListLen { .. } | Op::DictLen { .. }))
        .collect();
    assert_eq!(lengths.len(), 2, "len(xs) and len(settings()): {ops:?}");
    let dict = result_of(&settings);
    assert!(
        lengths
            .iter()
            .any(|op| matches!(op, Op::DictLen { dict: measured } if *measured == dict)),
        "the length of a dict the translation knows: {ops:?}"
    );
    assert!(
        calls(body).contains(&seven.as_str()),
        "the unannotated function is called as before: {:?}",
        calls(body)
    );
}

/// The interface of a unit is read from its Typed IR and the names its
/// translation exports: the interface of `util` is the one
/// [`azro_codegen::interface::interface_of`] builds from its translation.
#[test]
fn the_interface_of_a_unit_is_the_one_of_its_translation() {
    let project = three_files("interface-of");
    let program = translated(&project.entry());
    let util = unit(&program, "util");
    assert_eq!(
        util.interface,
        Some(
            azro_codegen::interface::interface_of(
                &util.translated.module,
                &util.translated.exports,
                &util.translated.annotations,
            )
            .expect("the interface is read")
        )
    );
}

/// The typed signature of the declaration `symbol` in the Typed IR of `unit`:
/// its parameter types and its result.
fn signature(unit: &TranslatedUnit, symbol: &str) -> (Vec<Type>, Type) {
    let declaration = unit
        .translated
        .module
        .functions
        .iter()
        .find(|function| function.name.as_str() == symbol)
        .unwrap_or_else(|| panic!("no declaration `{symbol}` in `{}`", unit.module_name));
    (
        declaration
            .params
            .iter()
            .map(|param| param.ty.clone())
            .collect(),
        declaration.result.clone(),
    )
}

/// R-V3 and R-IMP1: a caller holds the signature of the interface of the unit
/// it calls, and nothing else of that unit. The declaration of each imported
/// function in the Typed IR of the caller carries exactly the parameter types
/// and the result of the entry of the interface of its unit; the declaration
/// of the body of a unit carries no parameter and no result.
#[test]
fn the_declaration_a_caller_holds_carries_the_signature_of_the_interface_of_its_unit() {
    let project = three_files("signatures");
    let program = translated(&project.entry());
    let util = unit(&program, "util");
    let main = unit(&program, "main");

    let add = mangle_function("mathx", "add");
    let entry_of_add = unit(&program, "mathx")
        .interface
        .as_ref()
        .and_then(|interface| interface.entries.iter().find(|entry| entry.name == "add"))
        .expect("the entry of `add`");
    assert_eq!(
        signature(util, &add),
        (vec![Type::Int, Type::Int], Type::Int)
    );
    assert_eq!(
        signature(util, &add),
        (entry_of_add.params.clone(), entry_of_add.result.clone()),
        "the caller reads the signature of the interface and nothing else"
    );

    let greet = mangle_function("util", "greet");
    assert_eq!(signature(main, &greet), (vec![Type::Str], Type::Str));
    for body in [
        mangle_function("mathx", MODULE_BODY),
        mangle_function("util", MODULE_BODY),
    ] {
        assert_eq!(signature(main, &body), (Vec::new(), Type::None));
    }
}

/// R-D2 and R-D4 at the driver: a unit in a folder imports from its own
/// folder. `util/a.az` imports `b` and calls `b.fb()`: the call goes to the
/// unit `util/b` through its declaration, never to the `b` of the root of the
/// project, which the entry imports and calls on its own.
#[test]
fn a_unit_calls_the_sibling_of_its_folder_and_not_the_unit_of_the_root() {
    let project = Project::new("sibling");
    project.write("main.az", "import util.a\nimport b\n\n? a.fa()\n? b.fb()\n");
    project.write(
        "util/a.az",
        "import b\n\nfn fa() -> int:\n    b.fb()\n\nexport fa\n",
    );
    project.write("util/b.az", "fn fb() -> int:\n    2\n\nexport fb\n");
    project.write("b.az", "fn fb() -> int:\n    999\n\nexport fb\n");

    let program = translated(&project.entry());

    assert_eq!(names(&program), ["util/b", "b", "util/a", "main"]);
    let sibling = mangle_function("util/b", "fb");
    let of_the_root = mangle_function("b", "fb");
    assert_ne!(sibling, of_the_root);
    let a = unit(&program, "util/a");
    assert_eq!(declarations(a), [sibling.as_str()]);
    assert_eq!(calls(function(a, "fa")), [sibling.as_str()]);
    let main = unit(&program, "main");
    assert!(declarations(main).contains(&of_the_root.as_str()));
    assert!(calls(function(main, MODULE_BODY)).contains(&of_the_root.as_str()));
    assert!(
        !declarations(main).contains(&sibling.as_str()),
        "the entry does not import `util/b`: {:?}",
        declarations(main)
    );
}

/// R-V4: an export of a name the unit neither declares nor imports
/// (E-EXPORT-UNKNOWN) and an export of a name an import bound, a re-export
/// (E-EXPORT-OF-IMPORT), refuse the program at the unit that holds the
/// statement; the error names that unit and the code. An `import` binds the
/// name of its module alone: `export add` after `import mathx` names a name
/// the unit does not hold.
#[test]
fn an_export_of_an_unknown_or_of_an_imported_name_refuses_the_program() {
    for (source, code, name, line) in [
        (
            "fn f() -> int:\n    1\n\nexport f\nexport nope\n",
            "E-EXPORT-UNKNOWN",
            "nope",
            5,
        ),
        ("import mathx\n\nexport add\n", "E-EXPORT-UNKNOWN", "add", 3),
        (
            "from mathx import add\n\nfn g() -> int:\n    add(1, 2)\n\nexport g\nexport add\n",
            "E-EXPORT-OF-IMPORT",
            "add",
            7,
        ),
        (
            "import mathx\n\nfn g() -> int:\n    mathx.add(1, 2)\n\nexport g\nexport mathx\n",
            "E-EXPORT-OF-IMPORT",
            "mathx",
            7,
        ),
    ] {
        let project = Project::new("export-refused");
        project.write("mathx.az", MATHX);
        project.write("util.az", source);
        project.write("main.az", "import util\n\n? util.f()\n");
        let error = refused(&project.entry());
        let (file, diagnostics) = translated_unit(&error);
        assert_eq!(file, Path::new("util.az"), "{error}");
        let diagnostic = diagnostics
            .iter()
            .find(|diagnostic| diagnostic.message.contains(code))
            .unwrap_or_else(|| panic!("no {code} in {diagnostics:?}"));
        assert!(
            diagnostic.message.contains(&format!("`{name}`")),
            "{diagnostic:?}"
        );
        assert_eq!((diagnostic.line, diagnostic.column), (line, 1));
        assert!(error.to_string().contains(code), "{error}");
    }

    // In the entry, the same export refuses the program, and the entry is
    // named under the root of the program, as every unit is.
    let project = Project::new("export-refused-entry");
    project.write("mathx.az", MATHX);
    project.write("main.az", "import mathx\n\nexport nowhere\n");
    let error = refused(&project.entry());
    let (file, diagnostics) = translated_unit(&error);
    assert_eq!(file, Path::new("main.az"));
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("E-EXPORT-UNKNOWN")),
        "{diagnostics:?}"
    );
}

/// T-6d, R-INT (choice 15): a unit that exports a binding or a class is
/// refused by name (E-EXPORT-KIND) before any interface is read from it: the
/// signature of neither is defined, and a module exports its functions alone.
#[test]
fn an_export_of_a_binding_or_of_a_class_in_a_unit_refuses_the_program() {
    for (source, name, line) in [
        ("let x = 1\nexport x\n", "x", 2),
        ("class Point:\n    pass\nexport Point\n", "Point", 3),
    ] {
        let project = Project::new("export-kind");
        project.write("util.az", source);
        project.write("main.az", "import util\n\n? 1\n");
        let error = refused(&project.entry());
        let (file, diagnostics) = translated_unit(&error);
        assert_eq!(file, Path::new("util.az"), "{error}");
        let diagnostic = diagnostics
            .iter()
            .find(|diagnostic| diagnostic.message.contains("E-EXPORT-KIND"))
            .unwrap_or_else(|| panic!("no E-EXPORT-KIND in {diagnostics:?}"));
        assert!(
            diagnostic.message.contains(&format!("`{name}`")),
            "{diagnostic:?}"
        );
        assert_eq!((diagnostic.line, diagnostic.column), (line, 1));
    }
}

/// R-I1: a unit reached by two importers runs once. The entry imports `a`
/// and `b`, and both import `c`: the module body of the entry calls the body
/// of `c` once, before the bodies of `a` and `b`, in the order of R-D5, and
/// holds one declaration of the body of `c`.
#[test]
fn a_diamond_program_calls_the_body_of_its_base_once() {
    let project = Project::new("diamond");
    project.write("main.az", "import a\nimport b\n\n? \"main\"\n");
    project.write(
        "a.az",
        "import c\n\n? \"a\"\n\nfn fa() -> int:\n    1\n\nexport fa\n",
    );
    project.write(
        "b.az",
        "import c\n\n? \"b\"\n\nfn fb() -> int:\n    2\n\nexport fb\n",
    );
    project.write("c.az", "? \"c\"\n\nfn fc() -> int:\n    3\n\nexport fc\n");

    let program = translated(&project.entry());

    assert_eq!(names(&program), ["c", "a", "b", "main"]);
    let main = unit(&program, "main");
    let body_of = |name: &str| mangle_function(name, MODULE_BODY);
    let bodies = [body_of("c"), body_of("a"), body_of("b")];
    let bodies: Vec<&str> = bodies.iter().map(String::as_str).collect();
    assert_eq!(calls(function(main, MODULE_BODY)), bodies);
    for name in ["c", "a", "b"] {
        assert_eq!(
            declarations(main)
                .iter()
                .filter(|symbol| **symbol == body_of(name))
                .count(),
            1,
            "one declaration of the body of `{name}`"
        );
    }
    assert!(
        unit(&program, "c").interface.is_some(),
        "`c` is a unit like any other: one unit, one interface"
    );
}
