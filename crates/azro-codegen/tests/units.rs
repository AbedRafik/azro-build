//! The units of a program ([`azro_codegen::units`]): the `.az` files a build
//! reads, discovered from the entry through their imports (R-D1), with the
//! two candidates of an import path (R-D2), the refusal of a path that
//! leaves the project root (R-D3), no search from the current folder
//! (R-D4), the order of the units (R-D5), and every diagnostic of the
//! discovery in one run (R-R1, R-R3 to R-R5, R-C1, R-V5).
//!
//! Each test builds its program in a folder it creates under the folder of
//! temporary files of the process, with a name of its own, and removes the
//! folder when it ends.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use azro_codegen::units::{
    Diagnostic, E_ENTRY, E_IMPORT_UNRESOLVED, ImportKind, Program, W_IMPORT_CANDIDATES, discover,
};

/// A program under test: a folder of `.az` files, removed at the end.
struct Project {
    folder: PathBuf,
}

/// Counts the projects, so that no two tests share a folder.
static PROJECTS: AtomicU64 = AtomicU64::new(0);

/// Tells the second run of the test of the current folder where its program
/// is; see [`the_current_folder_is_never_searched`].
const CHILD_FOLDER: &str = "AZRO_UNITS_TEST_FOLDER";

impl Project {
    /// An empty project; its entry is `main.az` once written.
    fn new(tag: &str) -> Self {
        let count = PROJECTS.fetch_add(1, Ordering::Relaxed);
        let folder = std::env::temp_dir().join(format!(
            "azro-codegen-units-{tag}-{}-{count}",
            std::process::id()
        ));
        fs::create_dir_all(&folder).expect("the folder of the project is created");
        Self { folder }
    }

    /// Writes `source` into the file at `relative`, creating its folders.
    fn write(&self, relative: &str, source: impl AsRef<str>) {
        let file = self.folder.join(relative);
        if let Some(parent) = file.parent() {
            fs::create_dir_all(parent).expect("the folders of the file are created");
        }
        fs::write(&file, source.as_ref()).expect("the file is written");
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

/// A path as the diagnostics write it: `/` between its parts, a leading
/// `/` kept once.
fn shown(path: &Path) -> String {
    let mut text = String::new();
    for component in path.components() {
        let part = component.as_os_str().to_string_lossy();
        if part == "/" {
            text.push('/');
        } else {
            if !text.is_empty() && !text.ends_with('/') {
                text.push('/');
            }
            text.push_str(&part);
        }
    }
    text
}

/// The module names of the units, in the order of the program.
fn names(program: &Program) -> Vec<&str> {
    program
        .units
        .iter()
        .map(|unit| unit.module_name.as_str())
        .collect()
}

/// The code and the position of a diagnostic: `[E-…] at file:line:column`.
fn described(diagnostic: &Diagnostic) -> String {
    format!(
        "[{}] at {}:{}:{}",
        diagnostic.code,
        shown(&diagnostic.file),
        diagnostic.line,
        diagnostic.column
    )
}

/// The diagnostics of a discovery that failed, each described; the build
/// returns no program then.
fn failures(entry: &Path) -> Vec<String> {
    discover(entry)
        .expect_err("the discovery fails")
        .iter()
        .map(described)
        .collect()
}

/// The one diagnostic of a discovery that failed.
fn failure(entry: &Path) -> Diagnostic {
    let mut diagnostics = discover(entry).expect_err("the discovery fails");
    assert_eq!(diagnostics.len(), 1, "{diagnostics:#?}");
    diagnostics.remove(0)
}

/// A unit that imports nothing: the smallest dependency.
const LEAF: &str = "fn f()\n    return 1\n";

#[test]
fn two_dependencies_come_before_the_entry() {
    // T-3a: the entry imports `a.az` and `b.az`; the order is `a`, `b`, then
    // the entry (R-D1, R-D5).
    let project = Project::new("t3a");
    project.write("main.az", "import a\nimport b\n");
    project.write("a.az", LEAF);
    project.write("b.az", LEAF);

    let program = discover(&project.entry()).expect("no diagnostic");

    assert_eq!(names(&program), ["a", "b", "main"]);
    assert_eq!(
        program.root,
        fs::canonicalize(&project.folder).expect("the folder of the project")
    );
    let [a, b, main] = &program.units[..] else {
        panic!("three units: {:?}", names(&program));
    };
    assert_eq!(a.path, Path::new("a.az"));
    assert_eq!(b.path, Path::new("b.az"));
    assert_eq!(main.path, Path::new("main.az"));
    assert_eq!(main.module_name, "main");
    let imports: Vec<(&str, u32, u32, &str, ImportKind)> = main
        .imports
        .iter()
        .map(|import| {
            (
                program.units[import.unit].module_name.as_str(),
                import.line,
                import.column,
                import.binds.as_str(),
                import.kind,
            )
        })
        .collect();
    assert_eq!(
        imports,
        [
            ("a", 1, 1, "a", ImportKind::Import),
            ("b", 2, 1, "b", ImportKind::Import),
        ]
    );
    assert!(a.imports.is_empty() && b.imports.is_empty());
    assert!(program.warnings.is_empty(), "{:?}", program.warnings);
}

#[test]
fn the_longest_chain_decides_the_depth() {
    // T-9a: the entry imports `a`, `b` and `c`, and `b` imports `c`: `c` is
    // at depth 2 and comes first, then `a` and `b` by name, then the entry
    // (R-D5). The shortest chain would put `c` with `a` and `b`.
    let project = Project::new("t9a");
    project.write("main.az", "import a\nimport b\nimport c\n");
    project.write("a.az", LEAF);
    project.write("b.az", "import c\n");
    project.write("c.az", LEAF);

    let program = discover(&project.entry()).expect("no diagnostic");

    assert_eq!(names(&program), ["c", "a", "b", "main"]);
}

#[test]
fn the_order_follows_the_graph_not_the_statements() {
    // R-D5: the program of T-9a with its imports written in another order
    // gives the same order of units, and the index of every import follows
    // its unit into its new place.
    let project = Project::new("rd5");
    project.write("main.az", "import c\nimport a\nimport b\n");
    project.write("a.az", LEAF);
    project.write("b.az", "import c\n");
    project.write("c.az", LEAF);

    let program = discover(&project.entry()).expect("no diagnostic");

    assert_eq!(names(&program), ["c", "a", "b", "main"]);
    let imported: Vec<Vec<&str>> = program
        .units
        .iter()
        .map(|unit| {
            unit.imports
                .iter()
                .map(|import| program.units[import.unit].module_name.as_str())
                .collect()
        })
        .collect();
    assert_eq!(imported, [vec![], vec![], vec!["c"], vec!["c", "a", "b"]]);
}

#[test]
fn units_of_one_depth_are_sorted_by_the_bytes_of_their_names() {
    // R-D5: among the units of one depth, the order is by the bytes of the
    // module names, not by the order of the statements and not by a sort of
    // the locale or of the letters without their case. `B` (0x42) comes
    // before `_z` (0x5f) and `a` (0x61), whatever the order of the imports.
    for imports in [
        "import a\nimport _z\nimport B\n",
        "import B\nimport a\nimport _z\n",
    ] {
        let project = Project::new("rd5-bytes");
        project.write("main.az", imports);
        project.write("a.az", LEAF);
        project.write("B.az", LEAF);
        project.write("_z.az", LEAF);

        let program = discover(&project.entry()).expect("no diagnostic");

        assert_eq!(
            names(&program),
            ["B", "_z", "a", "main"],
            "the imports in the order {imports:?}"
        );
    }
}

#[test]
fn a_file_that_nothing_imports_is_not_a_unit() {
    // T-2b: a file of the project that no import reaches is never a unit.
    let project = Project::new("t2b");
    project.write("main.az", "import a\n");
    project.write("a.az", LEAF);
    project.write("orphan.az", "import b\n");
    project.write("util/orphan.az", LEAF);

    let program = discover(&project.entry()).expect("no diagnostic");

    assert_eq!(names(&program), ["a", "main"]);
}

#[test]
fn a_diamond_has_one_copy_of_its_base() {
    // R-D1: a dependency met twice is one unit, and both importers name it.
    let project = Project::new("diamond");
    project.write("main.az", "import a\nimport b\n");
    project.write("a.az", "import c\n");
    project.write("b.az", "import c\n");
    project.write("c.az", LEAF);

    let program = discover(&project.entry()).expect("no diagnostic");

    assert_eq!(names(&program), ["c", "a", "b", "main"]);
    let [c, a, b, _main] = &program.units[..] else {
        panic!("four units: {:?}", names(&program));
    };
    assert_eq!(program.units[a.imports[0].unit].path, c.path);
    assert_eq!(program.units[b.imports[0].unit].path, c.path);
}

#[test]
fn a_dotted_path_reads_folders_and_a_file() {
    // R-D2: `a.b.c` is read as `a/b/c.az`, and the module is `a/b/c`.
    let project = Project::new("dotted");
    project.write("main.az", "import a.b.c\n");
    project.write("a/b/c.az", LEAF);

    let program = discover(&project.entry()).expect("no diagnostic");

    assert_eq!(names(&program), ["a/b/c", "main"]);
    assert_eq!(program.units[0].path, Path::new("a/b/c.az"));
    assert_eq!(program.units[1].imports[0].segments, ["a", "b", "c"]);
}

/// One spelling of the path of a unit in every diagnostic of a build on
/// every platform (AZ-0349): `/` between its folders, as the discovery
/// writes it. The path is built with the separator of the platform, `\` on
/// Windows, and a leading `/` is kept once.
#[test]
fn a_path_is_spelled_with_a_slash_between_its_folders_on_every_platform() {
    let unit = Path::new("util").join("text.az");
    assert_eq!(unit.components().count(), 2, "a folder and a file");
    assert_eq!(azro_codegen::units::shown(&unit), "util/text.az");

    let deep = Path::new("a").join("b").join("c.az");
    assert_eq!(azro_codegen::units::shown(&deep), "a/b/c.az");

    let absolute = Path::new("/").join(&deep);
    assert_eq!(azro_codegen::units::shown(&absolute), "/a/b/c.az");
    assert_eq!(azro_codegen::units::shown(Path::new("")), "");
    assert_eq!(azro_codegen::units::shown(Path::new("main.az")), "main.az");
}

/// On Windows the separator of the platform is `\`: a path written with it,
/// as the discovery builds the path of a unit under the root, is spelled
/// with `/`, and a drive prefix is kept as `C:/`.
#[cfg(windows)]
#[test]
fn a_path_of_the_platform_is_spelled_with_a_slash_on_windows() {
    assert_eq!(
        azro_codegen::units::shown(Path::new(r"util\text.az")),
        "util/text.az"
    );
    assert_eq!(
        azro_codegen::units::shown(Path::new(r"C:\proj\util\text.az")),
        "C:/proj/util/text.az"
    );
}

#[test]
fn lib_is_taken_when_the_first_candidate_is_absent() {
    // R-D2: `util.az` does not exist and `util/lib.az` does: the second is
    // the unit, without a warning.
    let project = Project::new("lib-alone");
    project.write("main.az", "import util\n");
    project.write("util/lib.az", LEAF);

    let program = discover(&project.entry()).expect("no diagnostic");

    assert_eq!(names(&program), ["util/lib", "main"]);
    assert_eq!(program.units[0].path, Path::new("util/lib.az"));
    assert!(program.warnings.is_empty(), "{:?}", program.warnings);
}

#[test]
fn the_first_candidate_is_taken_with_a_warning() {
    // R-D2: both `util.az` and `util/lib.az` exist: the first is the unit,
    // the program is still returned, and a warning names the second.
    let project = Project::new("lib-both");
    project.write("main.az", "import util\n");
    project.write("util.az", LEAF);
    project.write("util/lib.az", LEAF);

    let program = discover(&project.entry()).expect("the program is returned");

    assert_eq!(names(&program), ["util", "main"]);
    assert_eq!(program.units[0].path, Path::new("util.az"));
    assert_eq!(program.warnings.len(), 1, "{:?}", program.warnings);
    let warning = &program.warnings[0];
    assert_eq!(described(warning), "[W-IMPORT-CANDIDATES] at main.az:1:1");
    assert!(warning.is_warning());
    assert_eq!(
        warning.to_string(),
        "main.az:1:1: warning[W-IMPORT-CANDIDATES]: `util` names two files: `util.az` is taken\n  \
         `util/lib.az` is not read"
    );
}

#[test]
fn a_third_spelling_of_a_module_is_no_candidate() {
    // R-D2, the other side: exactly two candidates are searched. A file a
    // project might keep a module in, `util/mod.az` or `util/index.az`, is
    // neither: the import is unresolved, and the diagnostic names the two
    // paths searched and no other.
    let project = Project::new("third-spelling");
    project.write("main.az", "import util\n");
    project.write("util/mod.az", LEAF);
    project.write("util/index.az", LEAF);

    let diagnostic = failure(&project.entry());

    assert_eq!(
        described(&diagnostic),
        "[E-IMPORT-UNRESOLVED] at main.az:1:1"
    );
    assert_eq!(
        diagnostic.notes,
        ["searched util.az", "searched util/lib.az"]
    );
}

#[test]
fn a_missing_file_is_unresolved_with_the_two_paths() {
    // T-4a, R-R1: no candidate exists; the diagnostic names the two paths
    // searched, relative to the folder of the importing unit.
    let project = Project::new("t4a");
    project.write("main.az", "import missing\n");

    let diagnostic = failure(&project.entry());

    assert_eq!(
        described(&diagnostic),
        "[E-IMPORT-UNRESOLVED] at main.az:1:1"
    );
    assert_eq!(
        diagnostic.to_string(),
        "main.az:1:1: error[E-IMPORT-UNRESOLVED]: `missing` names no file\n  \
         searched missing.az\n  \
         searched missing/lib.az"
    );
}

#[test]
fn the_candidates_are_relative_to_the_importing_unit() {
    // R-D2 and R-D4: a unit imports from its own folder. `b.az` is in the
    // root, and `util/a.az` does not find it: neither the root nor any
    // other folder is searched.
    let project = Project::new("unit-folder");
    project.write("main.az", "import util.a\n");
    project.write("b.az", LEAF);
    project.write("util/a.az", "import b\n");

    let diagnostic = failure(&project.entry());

    assert_eq!(
        described(&diagnostic),
        "[E-IMPORT-UNRESOLVED] at util/a.az:1:1"
    );
    assert_eq!(
        diagnostic.notes,
        ["searched util/b.az", "searched util/b/lib.az"]
    );
}

#[test]
fn the_current_folder_is_never_searched() {
    // R-D4: `x.az` is in the current folder of the process and the entry
    // imports `x`; the import is unresolved. The current folder is that of
    // the process, so the test runs itself once more in a child process
    // whose current folder is the one holding `x.az`.
    if let Some(folder) = std::env::var_os(CHILD_FOLDER) {
        let entry = PathBuf::from(folder).join("proj").join("main.az");
        let diagnostic = failure(&entry);
        assert_eq!(
            described(&diagnostic),
            "[E-IMPORT-UNRESOLVED] at main.az:1:1"
        );
        assert_eq!(diagnostic.notes, ["searched x.az", "searched x/lib.az"]);
        return;
    }
    let project = Project::new("current-folder");
    project.write("x.az", LEAF);
    project.write("proj/main.az", "import x\n");
    let output = Command::new(std::env::current_exe().expect("the test program"))
        .args(["--exact", "the_current_folder_is_never_searched"])
        .env(CHILD_FOLDER, &project.folder)
        .current_dir(&project.folder)
        .output()
        .expect("the test runs again in a child process");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        output.status.success(),
        "the test failed with `x.az` in the current folder:\n{text}"
    );
    assert!(text.contains("1 passed"), "{text}");
}

#[test]
fn a_unit_imports_from_its_own_folder_and_never_from_the_root() {
    // R-D2 and R-D4, the other side: a unit in a folder imports from that
    // folder. `util/a.az` imports `b` and gets `util/b.az`; the `b.az` of the
    // root, which the entry imports too, is another unit: neither the root of
    // the project nor the folder of any other unit is searched. The order is
    // the one of R-D5: `util/b` at depth 2, then `b` and `util/a` at depth 1
    // by the bytes of their names, then the entry.
    let project = Project::new("own-folder");
    project.write("main.az", "import util.a\nimport b\n");
    project.write("util/a.az", "import b\n");
    project.write("util/b.az", LEAF);
    project.write("b.az", LEAF);

    let program = discover(&project.entry()).expect("no diagnostic");

    assert_eq!(names(&program), ["util/b", "b", "util/a", "main"]);
    let [util_b, root_b, util_a, _main] = &program.units[..] else {
        panic!("four units: {:?}", names(&program));
    };
    assert_eq!(util_a.imports.len(), 1, "one import: `b` of its own folder");
    assert_eq!(
        program.units[util_a.imports[0].unit].path, util_b.path,
        "`util/a.az` imports `util/b.az`"
    );
    assert_ne!(util_b.path, root_b.path);
    assert!(program.warnings.is_empty(), "{:?}", program.warnings);
}

/// Tells the second run of the test of the installed packages where to put
/// them; see [`an_installed_package_is_not_searched`].
const PACKAGE_FOLDER: &str = "AZRO_UNITS_TEST_PACKAGE_FOLDER";

#[test]
fn an_installed_package_is_not_searched() {
    // R-D4: the installed packages are not read in this slice. `x.az` stands
    // as an installed package, `<home>/.azro/packages/x/lib.az`, and the entry
    // imports `x`: the import is unresolved, as if nothing were installed.
    // The home folder is read from the environment of the process, so the
    // test runs itself once more in a child process whose home is a folder it
    // created.
    if let Some(home) = std::env::var_os(PACKAGE_FOLDER) {
        let project = Project::new("package-child");
        project.write("main.az", "import x\n");
        let home = PathBuf::from(home);
        let package = home.join(".azro").join("packages").join("x");
        fs::create_dir_all(&package).expect("the folder of the package is created");
        fs::write(package.join("lib.az"), LEAF).expect("the package is written");
        assert!(package.join("lib.az").is_file());
        let diagnostic = failure(&project.entry());
        assert_eq!(
            described(&diagnostic),
            "[E-IMPORT-UNRESOLVED] at main.az:1:1"
        );
        assert_eq!(diagnostic.notes, ["searched x.az", "searched x/lib.az"]);
        return;
    }
    let home = Project::new("package-home");
    let output = Command::new(std::env::current_exe().expect("the test program"))
        .args(["--exact", "an_installed_package_is_not_searched"])
        .env(PACKAGE_FOLDER, &home.folder)
        // The variables a program reads the home folder from, on the platforms
        // of the tests.
        .env("HOME", &home.folder)
        .env("USERPROFILE", &home.folder)
        .output()
        .expect("the test runs again in a child process");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        output.status.success(),
        "the test failed with the package installed:\n{text}"
    );
    assert!(text.contains("1 passed"), "{text}");
}

#[test]
fn two_imports_binding_one_name_are_refused() {
    // T-5a, R-R3: two import statements of one unit bind `a`.
    let project = Project::new("t5a-imports");
    project.write("main.az", "import a\nimport b as a\n");
    project.write("a.az", LEAF);
    project.write("b.az", LEAF);

    let diagnostic = failure(&project.entry());

    assert_eq!(
        described(&diagnostic),
        "[E-IMPORT-DUPLICATE] at main.az:2:1"
    );
    assert_eq!(diagnostic.message, "two imports bind `a`");
    assert_eq!(
        diagnostic.notes,
        ["main.az:1:1: import a", "main.az:2:1: import b as a"]
    );
}

#[test]
fn an_import_and_a_from_import_binding_one_name_are_refused() {
    // T-5a, R-R3: the two forms of an import bind one name in either order;
    // the name a `from` import binds is the one it imports, or its alias.
    for main in [
        "from u import f\nimport v as f\n",
        "import v as f\nfrom u import f\n",
        "from u import f\nfrom v import g as f\n",
    ] {
        let project = Project::new("t5a-two-forms");
        project.write("main.az", main);
        project.write("u.az", "fn f() -> int:\n    1\n\nexport f\n");
        project.write("v.az", "fn g() -> int:\n    2\n\nexport g\n");

        let diagnostic = failure(&project.entry());

        assert_eq!(
            described(&diagnostic),
            "[E-IMPORT-DUPLICATE] at main.az:2:1",
            "{main:?}"
        );
        assert_eq!(diagnostic.message, "two imports bind `f`", "{main:?}");
        assert_eq!(
            diagnostic.notes,
            [
                format!("main.az:1:1: {}", main.lines().next().expect("a line")),
                format!("main.az:2:1: {}", main.lines().nth(1).expect("a line"))
            ],
            "{main:?}"
        );
    }
}

#[test]
fn an_import_and_a_declaration_binding_one_name_are_refused() {
    // T-5a, R-R3: an import binds the name of a top-level declaration, and
    // a declaration takes the name of an import: a function, a class, a
    // `let`, a plain assignment, a destructuring `let` and a `for` variable.
    let project = Project::new("t5a-declarations");
    project.write(
        "main.az",
        [
            "import u",
            "import u as w",
            "let w = 1",
            "fn f()",
            "    return 1",
            "import u as f",
            "class C:",
            "    pass",
            "import u as C",
            "let x = 1",
            "import u as x",
            "p = 2",
            "import u as p",
            "let [d1, d2] = [1, 2]",
            "import u as d2",
            "for i in [1, 2]:",
            "    pass",
            "import u as i",
            "",
        ]
        .join("\n"),
    );
    project.write("u.az", LEAF);

    let diagnostics = discover(&project.entry()).expect_err("the discovery fails");

    let described: Vec<String> = diagnostics.iter().map(described).collect();
    assert_eq!(
        described,
        [
            "[E-IMPORT-DUPLICATE] at main.az:3:1",
            "[E-IMPORT-DUPLICATE] at main.az:6:1",
            "[E-IMPORT-DUPLICATE] at main.az:9:1",
            "[E-IMPORT-DUPLICATE] at main.az:11:1",
            "[E-IMPORT-DUPLICATE] at main.az:13:1",
            "[E-IMPORT-DUPLICATE] at main.az:15:1",
            "[E-IMPORT-DUPLICATE] at main.az:18:1",
        ]
    );
    // The declaration that takes the name of an import: at the declaration.
    assert_eq!(
        diagnostics[0].message,
        "an import and a declaration bind `w`"
    );
    assert_eq!(
        diagnostics[0].notes,
        ["main.az:2:1: import u as w", "main.az:3:1: let w = 1"]
    );
    // An import that takes the name of a declaration: at the import.
    assert_eq!(
        diagnostics[1].message,
        "an import and a declaration bind `f`"
    );
    assert_eq!(
        diagnostics[1].notes,
        ["main.az:4:1: fn f()", "main.az:6:1: import u as f"]
    );
    assert_eq!(
        diagnostics[5].message,
        "an import and a declaration bind `d2`"
    );
    assert_eq!(
        diagnostics[5].notes,
        [
            "main.az:14:1: let [d1, d2] = [1, 2]",
            "main.az:15:1: import u as d2"
        ]
    );
    assert_eq!(
        diagnostics[6].message,
        "an import and a declaration bind `i`"
    );
    assert_eq!(
        diagnostics[6].notes,
        [
            "main.az:16:1: for i in [1, 2]:",
            "main.az:18:1: import u as i"
        ]
    );
}

#[test]
fn two_declarations_of_one_name_are_not_this_diagnostic() {
    // R-R3 reads imports alone: two declarations of one name give no
    // `E-IMPORT-DUPLICATE` here.
    let project = Project::new("two-declarations");
    project.write("main.az", "fn f()\n    return 1\nlet f = 1\n");

    let program = discover(&project.entry()).expect("no diagnostic");

    assert_eq!(names(&program), ["main"]);
}

#[cfg(unix)]
#[test]
fn two_spellings_of_one_file_are_refused() {
    // T-5b, R-R4: `./lib.az` is a symbolic link to `lib/lib.az`, so
    // `import lib` and `import lib.lib` name one file under two module
    // names. Both candidates of `import lib` exist: its warning comes with
    // the error.
    let project = Project::new("t5b");
    project.write("main.az", "import lib\nimport lib.lib as inner\n");
    project.write("lib/lib.az", LEAF);
    std::os::unix::fs::symlink("lib/lib.az", project.file("lib.az"))
        .expect("the symbolic link is created");

    let diagnostics = discover(&project.entry()).expect_err("the discovery fails");

    assert_eq!(
        diagnostics.iter().map(described).collect::<Vec<_>>(),
        [
            "[W-IMPORT-CANDIDATES] at main.az:1:1",
            "[E-MODULE-DUPLICATE] at main.az:2:1",
        ]
    );
    let diagnostic = &diagnostics[1];
    assert_eq!(
        diagnostic.message,
        "`lib.lib` names the file of the unit `lib` under a second module name"
    );
    assert_eq!(
        diagnostic.notes,
        [
            "the module `lib`",
            "the module `lib/lib`, the same file `lib/lib.az`",
        ]
    );
}

#[cfg(unix)]
#[test]
fn a_symbolic_link_leaving_the_root_is_refused() {
    // R-D3: a candidate whose real path leaves the project root, through a
    // linked file or through a linked folder, is refused.
    let outside = Project::new("outside");
    outside.write("far.az", LEAF);
    let project = Project::new("rd3");
    project.write("main.az", "import escape\nimport alias.far\n");
    std::os::unix::fs::symlink(outside.file("far.az"), project.file("escape.az"))
        .expect("the linked file is created");
    std::os::unix::fs::symlink(&outside.folder, project.file("alias"))
        .expect("the linked folder is created");

    let diagnostics = discover(&project.entry()).expect_err("the discovery fails");

    assert_eq!(
        diagnostics.iter().map(described).collect::<Vec<_>>(),
        [
            "[E-IMPORT-ESCAPE] at main.az:1:1",
            "[E-IMPORT-ESCAPE] at main.az:2:1",
        ]
    );
    assert_eq!(
        diagnostics[0].message,
        "`escape` leaves the project root: `escape.az` resolves outside it"
    );
    assert_eq!(
        diagnostics[0].notes,
        [
            "the path `escape` is read relative to the folder of its unit",
            "imported by `main.az`",
        ]
    );
    assert_eq!(
        diagnostics[1].message,
        "`alias.far` leaves the project root: `alias/far.az` resolves outside it"
    );
}

#[cfg(unix)]
#[test]
fn a_symbolic_link_whose_target_is_inside_the_root_is_a_unit() {
    // R-D3, the other side: the rule refuses a link whose target is outside
    // the root, so a link whose target is inside it is a unit like any file,
    // under the name of its own path. `alias.az` names `real.az` in the same
    // folder: `import alias` resolves without a diagnostic, and the unit is
    // `alias`. Both spellings of the one file are still one file (R-R4): the
    // canonical paths are compared once the root is checked.
    let project = Project::new("rd3-inside");
    project.write("main.az", "import alias\n");
    project.write("real.az", LEAF);
    std::os::unix::fs::symlink("real.az", project.file("alias.az"))
        .expect("the symbolic link is created");

    let program = discover(&project.entry()).expect("no diagnostic");

    assert_eq!(names(&program), ["alias", "main"]);
    assert_eq!(program.units[0].path, Path::new("alias.az"));
    assert!(program.warnings.is_empty(), "{:?}", program.warnings);

    project.write("main.az", "import alias\nimport real\n");
    let diagnostics = discover(&project.entry()).expect_err("one file, two names");
    assert_eq!(
        diagnostics.iter().map(described).collect::<Vec<_>>(),
        ["[E-MODULE-DUPLICATE] at main.az:2:1"]
    );
}

#[test]
fn a_cycle_is_named_edge_by_edge() {
    // T-8a: `main` imports `a`, `a` imports `b`, `b` imports `a`.
    let project = Project::new("t8a");
    project.write("main.az", "import a\n");
    project.write("a.az", "\nimport b\n");
    project.write("b.az", "import a\n");

    let diagnostic = failure(&project.entry());

    assert_eq!(described(&diagnostic), "[E-IMPORT-CYCLE] at b.az:1:1");
    assert_eq!(diagnostic.message, "`a` closes a dependency cycle");
    assert_eq!(
        diagnostic.to_string(),
        "b.az:1:1: error[E-IMPORT-CYCLE]: `a` closes a dependency cycle\n  \
         a.az:2:1: imports b\n  \
         b.az:1:1: imports a\n  \
         the cycle is a -> b -> a"
    );
}

#[test]
fn a_self_import_is_a_cycle() {
    // T-8b: a unit imports itself.
    let project = Project::new("t8b");
    project.write("main.az", "import a\n");
    project.write("a.az", "import a\n");

    let diagnostic = failure(&project.entry());

    assert_eq!(described(&diagnostic), "[E-IMPORT-CYCLE] at a.az:1:1");
    assert_eq!(
        diagnostic.notes,
        ["a.az:1:1: imports a", "the cycle is a -> a"]
    );
}

#[test]
fn a_cycle_through_the_entry_is_named_from_it() {
    // R-C1: the entry is a unit of the cycle like any other.
    let project = Project::new("cycle-entry");
    project.write("main.az", "import a\n");
    project.write("a.az", "import main\n");

    let diagnostic = failure(&project.entry());

    assert_eq!(described(&diagnostic), "[E-IMPORT-CYCLE] at a.az:1:1");
    assert_eq!(
        diagnostic.notes,
        [
            "main.az:1:1: imports a",
            "a.az:1:1: imports main",
            "the cycle is main -> a -> main",
        ]
    );
}

#[test]
fn the_diagnostics_of_three_files_come_sorted() {
    // R-R5: every unit is read before anything is returned, and the
    // diagnostics come by (file, line, column).
    let project = Project::new("rr5");
    project.write("main.az", "import a\nimport b\nimport missing\n");
    project.write(
        "a.az",
        "import missing_a\nimport b as dup\nimport b as dup\n",
    );
    project.write("b.az", "fn module()\n    return 1\nimport missing_b\n");

    assert_eq!(
        failures(&project.entry()),
        [
            "[E-IMPORT-UNRESOLVED] at a.az:1:1",
            "[E-IMPORT-DUPLICATE] at a.az:3:1",
            "[E-RESERVED-NAME] at b.az:1:1",
            "[E-IMPORT-UNRESOLVED] at b.az:3:1",
            "[E-IMPORT-UNRESOLVED] at main.az:3:1",
        ]
    );
}

#[test]
fn a_parse_error_is_one_diagnostic_at_its_position() {
    // R-R5: a unit the parser refuses is one diagnostic at the position of
    // the fault with the text of the parser; the other units are still read.
    let project = Project::new("parse");
    project.write("main.az", "import bad\nimport missing\n");
    let source = "let = 3\n";
    project.write("bad.az", source);

    let diagnostics = discover(&project.entry()).expect_err("the discovery fails");

    assert_eq!(
        diagnostics.iter().map(described).collect::<Vec<_>>(),
        [
            format!("[E-PARSE] at bad.az:{}", position_of(source)),
            "[E-IMPORT-UNRESOLVED] at main.az:2:1".to_owned(),
        ]
    );
    assert_eq!(diagnostics[0].message, text_of(source));
    assert!(diagnostics[0].notes.is_empty());
}

/// The position of the fault of a unit the parser refuses, as the parser
/// prints it: `line:column`.
fn position_of(source: &str) -> String {
    parser_text(source).0
}

/// The text of the fault of a unit the parser refuses, without its
/// position.
fn text_of(source: &str) -> String {
    parser_text(source).1
}

/// The parser's own report of a unit it refuses: `(line:column, text)`.
fn parser_text(source: &str) -> (String, String) {
    let report = azro_parser::parse(source)
        .expect_err("the parser refuses the unit")
        .to_string();
    let report = report
        .strip_prefix("parse error: ")
        .or_else(|| report.strip_prefix("lex error: "))
        .expect("the kind of the fault");
    let (position, text) = report
        .split_once(": ")
        .expect("the position, then the text");
    (position.to_owned(), text.to_owned())
}

#[test]
fn a_unit_that_is_not_text_is_unreadable() {
    let project = Project::new("unreadable");
    project.write("main.az", "import a\n");
    fs::write(project.file("a.az"), [0xff, 0xfe, 0x00, 0x81]).expect("the bytes are written");

    let diagnostic = failure(&project.entry());

    assert_eq!(described(&diagnostic), "[E-UNIT-UNREADABLE] at a.az:1:1");
    assert!(
        diagnostic
            .message
            .starts_with("the unit cannot be read as UTF-8 text: "),
        "{}",
        diagnostic.message
    );
}

#[test]
fn a_function_named_module_is_refused() {
    // R-V5: in any unit, the entry included.
    let project = Project::new("reserved");
    project.write("main.az", "import util\nfn module()\n    return 1\n");
    project.write("util.az", "fn module()\n    return 2\n");

    let diagnostics = discover(&project.entry()).expect_err("the discovery fails");

    assert_eq!(
        diagnostics.iter().map(described).collect::<Vec<_>>(),
        [
            "[E-RESERVED-NAME] at main.az:2:1",
            "[E-RESERVED-NAME] at util.az:1:1",
        ]
    );
    assert_eq!(diagnostics[1].notes, ["the name `module`"]);
}

/// The note of the refusal of a name of the reserved prefix: the prefix and
/// the rule.
const RESERVED_NOTE: &str = "a name of that shape would meet the declaration of an imported function, `azro_fn_<n>_<module>_<n>_<name>`: a call is looked up by the name of its callee, so the unit would hold two functions of one name";

/// The program of the probe of VERIFY-B7: a unit exports `double`, and the
/// entry declares a function named as the declaration of that imported
/// function. The discovery refuses the function by name, at its position,
/// before any declaration is built (R-IMP1, its last sentence): one
/// diagnostic, `E-RESERVED-NAME`, whose message names the reserved prefix
/// and whose note states the rule.
#[test]
fn a_function_named_as_the_declaration_of_an_imported_function_is_refused_by_the_discovery() {
    let project = Project::new("reserved-shape");
    project.write(
        "x.az",
        "fn double(x: int) -> int:\n    x * 2\n\nexport double\n",
    );
    project.write(
        "main.az",
        "import x\nfn azro_fn_1_x_6_double(y: int) -> int:\n    y + 1\n\n? x.double(1)\n? \
         azro_fn_1_x_6_double(2)\n",
    );

    let diagnostic = failure(&project.entry());

    assert_eq!(described(&diagnostic), "[E-RESERVED-NAME] at main.az:2:1");
    assert_eq!(
        diagnostic.message,
        "no function can be named `azro_fn_1_x_6_double`: the name starts with `azro_fn_`, the \
         prefix of every declaration of an imported function"
    );
    assert_eq!(diagnostic.notes, [RESERVED_NOTE]);
}

/// A binding, a name an import binds and a class are refused on the reserved
/// prefix as a function is, in any unit: the prefix decides, whatever
/// follows it. Every diagnostic carries the note of the rule.
#[test]
fn a_binding_an_import_and_a_class_of_the_reserved_prefix_are_refused_too() {
    let project = Project::new("reserved-binding-class");
    project.write(
        "main.az",
        [
            "import u",
            "let azro_fn_1_u_3_add = 1",
            "class azro_fn_1_c_1_m:",
            "    pass",
            "import u as azro_fn_1_u",
            "",
        ]
        .join("\n"),
    );
    project.write(
        "u.az",
        "fn azro_fn_add(a: int, b: int) -> int:\n    a + b\n",
    );

    let diagnostics = discover(&project.entry()).expect_err("the discovery fails");

    assert_eq!(
        diagnostics.iter().map(described).collect::<Vec<_>>(),
        [
            "[E-RESERVED-NAME] at main.az:2:1",
            "[E-RESERVED-NAME] at main.az:3:1",
            "[E-RESERVED-NAME] at main.az:5:1",
            "[E-RESERVED-NAME] at u.az:1:1",
        ]
    );
    for (diagnostic, what, name) in [
        (&diagnostics[0], "binding", "azro_fn_1_u_3_add"),
        (&diagnostics[1], "class", "azro_fn_1_c_1_m"),
        (&diagnostics[2], "binding", "azro_fn_1_u"),
        (&diagnostics[3], "function", "azro_fn_add"),
    ] {
        assert_eq!(
            diagnostic.message,
            format!(
                "no {what} can be named `{name}`: the name starts with `azro_fn_`, the prefix of \
                 every declaration of an imported function"
            )
        );
        assert_eq!(diagnostic.notes, [RESERVED_NOTE]);
    }
}

/// The prefix alone is refused, without the rest of the shape of a mangled
/// symbol; a name that merely contains the prefix elsewhere builds as
/// before.
#[test]
fn the_prefix_alone_is_refused_and_a_name_that_merely_contains_it_is_not() {
    let refused = Project::new("reserved-prefix-alone");
    refused.write(
        "main.az",
        "fn azro_fn_add(a: int, b: int) -> int:\n    a + b\n",
    );
    assert_eq!(
        failures(&refused.entry()),
        ["[E-RESERVED-NAME] at main.az:1:1"]
    );

    let admitted = Project::new("reserved-elsewhere");
    admitted.write(
        "main.az",
        "fn x_azro_fn_y(a: int) -> int:\n    a\n\n? x_azro_fn_y(1)\n",
    );
    let program = discover(&admitted.entry()).expect("the discovery admits the name");
    assert_eq!(names(&program), ["main"]);
    assert!(program.warnings.is_empty(), "{:?}", program.warnings);
    azro_codegen::program::translate_program(&admitted.entry()).expect("the program translates");
}

/// The reserved prefix is the one of the mangling: the symbol the ABI gives
/// a function of a unit starts with it, in the code generation as in its
/// twin of the translation, for the body of a unit as for any function.
#[test]
fn the_reserved_prefix_is_the_one_of_the_mangling() {
    for (module, function) in [("x", "double"), ("util/text", "helper"), ("x", "module")] {
        for symbol in [
            azro_codegen::abi::mangle_function(module, function),
            azro_verify_pipeline::translate::mangle_function(module, function),
        ] {
            assert!(
                symbol
                    .strip_prefix(azro_codegen::units::RESERVED_PREFIX)
                    .is_some(),
                "{symbol}"
            );
        }
    }
}

#[test]
fn a_folder_is_not_an_entry() {
    let project = Project::new("entry-folder");
    project.write("main.az", "pass\n");

    let diagnostic = failure(&project.folder);

    assert_eq!(diagnostic.code, E_ENTRY);
    assert_eq!(diagnostic.file, project.folder);
    assert_eq!(
        diagnostic.message,
        format!(
            "`{}` is a folder: the entry is not a regular `.az` file",
            shown(&project.folder)
        )
    );
    assert_eq!(diagnostic.notes.len(), 1);
    assert!(
        diagnostic.notes[0].starts_with("this version reads one `.az` file as its entry"),
        "{}",
        diagnostic.notes[0]
    );
    assert_eq!(diagnostic.line, 1);
    assert_eq!(diagnostic.column, 1);
}

#[test]
fn a_file_without_the_suffix_is_not_an_entry() {
    let project = Project::new("entry-suffix");
    project.write("main.txt", "pass\n");

    let diagnostic = failure(&project.file("main.txt"));

    assert_eq!(diagnostic.code, E_ENTRY);
    assert_eq!(
        diagnostic.message,
        format!(
            "`{}` has no suffix `.az`: the entry is not a regular `.az` file",
            shown(&project.file("main.txt"))
        )
    );
}

#[test]
fn an_absent_file_is_not_an_entry() {
    let project = Project::new("entry-absent");
    let entry = project.file("absent.az");

    let diagnostic = failure(&entry);

    assert_eq!(diagnostic.code, E_ENTRY);
    assert_eq!(
        diagnostic.message,
        format!(
            "`{}` does not exist: the entry is not a regular `.az` file",
            shown(&entry)
        )
    );
}

#[test]
fn the_position_and_the_bound_name_of_each_form() {
    // The position is that of the statement, one-based; `import a.b.c as d`
    // binds `d`, `import a.b.c` binds `c`, `from a.b.c import f as g` binds
    // `g` and `from a.b.c import f` binds `f`.
    let project = Project::new("forms");
    project.write(
        "main.az",
        "# coût: é\nimport a.b.c as d\nimport a.b.c\nfrom a.b.c import f as g\nfrom a.b.c import f\n",
    );
    project.write("a/b/c.az", LEAF);

    let program = discover(&project.entry()).expect("no diagnostic");

    let bound: Vec<(u32, u32, &str, ImportKind)> = program.units[1]
        .imports
        .iter()
        .map(|import| {
            (
                import.line,
                import.column,
                import.binds.as_str(),
                import.kind,
            )
        })
        .collect();
    assert_eq!(
        bound,
        [
            (2, 1, "d", ImportKind::Import),
            (3, 1, "c", ImportKind::Import),
            (4, 1, "g", ImportKind::From),
            (5, 1, "f", ImportKind::From),
        ]
    );
    for import in &program.units[1].imports {
        assert_eq!(import.segments, ["a", "b", "c"]);
        assert_eq!(program.units[import.unit].module_name, "a/b/c");
    }
}

#[test]
fn a_diagnostic_prints_the_form_of_the_design() {
    // `file:line:column: error[CODE]: message`, one note per line after it,
    // indented by two spaces; a warning writes `warning`.
    let error = Diagnostic {
        code: E_IMPORT_UNRESOLVED,
        file: PathBuf::from("util").join("a.az"),
        line: 3,
        column: 1,
        message: "`x` names no file".to_owned(),
        notes: vec!["searched x.az".to_owned(), "searched x/lib.az".to_owned()],
    };
    assert!(!error.is_warning());
    assert_eq!(
        error.to_string(),
        "util/a.az:3:1: error[E-IMPORT-UNRESOLVED]: `x` names no file\n  \
         searched x.az\n  \
         searched x/lib.az"
    );
    let warning = Diagnostic {
        code: W_IMPORT_CANDIDATES,
        file: PathBuf::from("main.az"),
        line: 1,
        column: 1,
        message: "`util` names two files".to_owned(),
        notes: vec!["`util/lib.az` is not read".to_owned()],
    };
    assert!(warning.is_warning());
    assert_eq!(
        warning.to_string(),
        "main.az:1:1: warning[W-IMPORT-CANDIDATES]: `util` names two files\n  \
         `util/lib.az` is not read"
    );
}

/// The built-in modules are not units of a program (AZ-0306): an import
/// whose path is one name the native path knows, in either form, binds no
/// file. The walk reads no candidate for it, gives no diagnostic, makes no
/// unit, even when a file of that name stands beside the entry; a path of
/// several names is still read as a file.
#[test]
fn a_known_module_is_not_a_unit() {
    let project = Project::new("known-modules");
    project.write(
        "main.az",
        "import math\nimport math as m\nfrom math import sqrt\nfrom list import sum\n\n? m.sqrt(16)\n? \
         sqrt(25)\n? sum([1, 2])\nimport util.math\n",
    );
    // A file of the name of a built-in module is never read for the import.
    project.write("math.az", "fn pi():\n    3\n");
    project.write("util/math.az", "fn pi():\n    3\n");

    let program = discover(&project.entry()).expect("no diagnostic");

    // The order of the design (R-D5): the dependency first, the entry last.
    assert_eq!(names(&program), ["util/math", "main"]);
    // The entry keeps the one import that names a file: a path of several
    // names is not a built-in module.
    let entry = program.units.last().expect("the entry");
    assert_eq!(entry.imports.len(), 1, "the known modules bind no unit");
    assert_eq!(entry.imports[0].segments, ["util", "math"]);
    assert!(program.warnings.is_empty());
    assert_eq!(program.units[0].module_name, "util/math");
}

/// The symbol the translation gives a declaration of a unit is the one the
/// ABI gives the function it names (`abi::mangle_function`): the translation
/// writes the mangling itself, since its crate reads no code generation, and
/// the two must agree on every name.
#[test]
fn the_mangling_of_the_translation_is_the_one_of_the_abi() {
    for (module, function) in [
        ("a/b/c", "double"),
        ("util/text", "helper"),
        ("math", "sqrt"),
        ("x", "module"),
        ("main", "module"),
        ("a b", "f-g"),
        ("_2f_", "a_2f_b"),
        ("é", "ü"),
        ("", ""),
        ("a/b/c", ""),
        ("", "f"),
        ("azro_fn_1_x_6_module", "azro_fn"),
        ("日本", "日本"),
    ] {
        assert_eq!(
            azro_verify_pipeline::translate::mangle_function(module, function),
            azro_codegen::abi::mangle_function(module, function),
            "{module:?} / {function:?}"
        );
    }
    // The shape itself: `azro_fn_<n>_<module>_<n>_<name>`, each name
    // escaped byte by byte.
    assert_eq!(
        azro_verify_pipeline::translate::mangle_function("util/text", "helper"),
        "azro_fn_12_util_2f_text_6_helper"
    );
    assert_eq!(
        azro_verify_pipeline::translate::mangle_function("x", "module"),
        "azro_fn_1_x_6_module"
    );
}
