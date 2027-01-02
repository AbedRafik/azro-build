//! The built-ins the translation recognises by name and what an import statement of the top level
//! binds (AZ-0121): the names of the built-in functions and of the modules `math` and `list`, the
//! table [`BUILTINS`] no import re-binds, and [`Imported`], [`BoundImports`] and [`imported`], the
//! binding of an import. It hands the names, `Imported`, `BoundImports`, [`is_known_module`],
//! [`imported`], [`is_range`] and [`module_calls`] to the translation and to the crate; it reads no
//! field of `Builder`.

use std::collections::BTreeMap;

use azro_ast::{Stmt, StmtKind};

/// The name of the release of the explicit domain: a call of that name
/// inside a `mem explicit` function, recognised as `print` is (AZ-0145,
/// section 1.4, item 1).
pub(super) const RELEASE: &str = "release";

/// The one built-in of the slice, the print service of the ABI (TYPE_MODEL,
/// T27 step 6): an instruction of the Typed IR, never a function of a module.
pub(super) const PRINT: &str = "print";

/// The conversion of the interpreter the native entry translates (slice
/// R1d): `float(x)` of an `int` value or of a string literal.
pub(super) const FLOAT_CONVERSION: &str = "float";

/// The built-in `int` (AZ-0165): `int(x)` of a number is the conversion of
/// today; of a string the parse of R58.
pub(super) const INT_CONVERSION: &str = "int";

/// The built-in `str` (AZ-0165): `str(x)` is the text of the value (R51).
pub(super) const STR_CONVERSION: &str = "str";

/// The built-in `type` (AZ-0165): `type(x)` is the name of the kind of the
/// value (R57).
pub(super) const TYPE_NAME: &str = "type";

/// The built-in `ord` (AZ-0325): `ord(s)` is the code point of the first
/// scalar value of the string (R63).
pub(super) const ORD: &str = "ord";

/// The built-ins `chr` and `hex` (AZ-0342): `chr(n)` is the string of the
/// UTF-8 encoding of the code point (R64) and `hex(n)` the `0x` of the
/// lowercase hexadecimal of the magnitude (R65).
pub(super) const CHR: &str = "chr";
pub(super) const HEX: &str = "hex";

/// The built-in `len` (AZ-0099, slice 4b): the length of a list the
/// translation knows is the service R24; of any other value it stays a call
/// of a built-in function, which no service answers.
pub(super) const LEN: &str = "len";

/// The built-in `range` (AZ-0066): `range(n)`, `range(a, b)` and
/// `range(a, b, step)` build the list of their integers at run time, as the
/// literal `a..b` does.
pub(super) const RANGE: &str = "range";

/// The built-ins the translation recognises by the name of a call: an import
/// never binds one of their names (AZ-0121; one name, one binding), since the
/// statement `print(1)` and the expression `print(1)` would otherwise resolve
/// two ways, the built-in and the import.
const BUILTINS: &[&str] = &[
    PRINT,
    LEN,
    FLOAT_CONVERSION,
    INT_CONVERSION,
    STR_CONVERSION,
    TYPE_NAME,
    ORD,
    CHR,
    HEX,
    RELEASE,
    RANGE,
];

/// The identifier of the warning of the translation on a local of a function
/// that hides a module binding of its unit (the choice 19 of the multi-file
/// build): the local hides the binding in its scope and the program is
/// translated; a note names the hidden binding.
pub const W_HIDDEN_MODULE_BINDING: &str = "W-HIDDEN-MODULE-BINDING";

/// The modules the native path knows and the names an import of them binds
/// (AZ-0121): `math` holds `pi` and `sqrt` (slice 1); `list` holds `filter`,
/// `map` and `sum` (slice 2). A module outside this table is refused by name,
/// with the table.
const KNOWN_MODULES: &[(&str, &[&str])] = &[
    ("math", &["pi", "sqrt"]),
    ("list", &["filter", "map", "sum"]),
];

/// The module `math`: its two names the native path lowers, `sqrt` and `pi`.
pub(super) const MATH: &str = "math";
pub(super) const SQRT: &str = "sqrt";
pub(super) const PI: &str = "pi";

/// The module `list` (AZ-0121, slice 2): its three names the native path
/// lowers. `map` and `filter` take a list and a function; `sum` a list.
pub(super) const LIST: &str = "list";
pub(super) const MAP: &str = "map";
pub(super) const FILTER: &str = "filter";
pub(super) const SUM: &str = "sum";

/// What an import statement of the top level of a file binds a name to
/// (AZ-0121): a binding of the translation, never an instruction of the
/// Typed IR.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Imported {
    /// `import math` or `import math as m`: the name is bound to the module.
    Module(&'static str),
    /// `from math import sqrt` or `from math import sqrt as root`: the name
    /// is bound to the function `name` of the module `module`.
    Function {
        module: &'static str,
        name: &'static str,
    },
}

/// The names the import statements of the top level of a file bind to the
/// built-in modules, by name: the table the native entry hands to every
/// function of the file and to its module body. A name bound twice keeps its
/// last binding. The bindings of the units of the program are apart, in the
/// table `file_imports::FileImports` the native entry builds beside this one.
pub type BoundImports = BTreeMap<String, Imported>;

/// Whether `module` is a built-in module the native path knows, one of
/// `math` and `list`. A built-in module is not a unit of a program: the
/// discovery of the units reads no file for an import of one (AZ-0306).
#[must_use]
pub fn is_known_module(module: &str) -> bool {
    KNOWN_MODULES.iter().any(|(known, _)| *known == module)
}

/// The names an import of the module `module` binds.
pub(super) fn names_of(module: &str) -> &'static [&'static str] {
    match KNOWN_MODULES.iter().find(|(known, _)| *known == module) {
        Some((_, names)) => names,
        None => &[],
    }
}

/// `` `a`, `b` and `c` ``: the names a refusal lists.
pub(super) fn quoted_list(names: &[&str]) -> String {
    prose_list(
        &names
            .iter()
            .map(|name| format!("`{name}`"))
            .collect::<Vec<_>>(),
    )
}

/// `` `a`, `b` and `c` `` of parts already written: the list of a refusal.
fn prose_list(parts: &[String]) -> String {
    match parts {
        [] => String::new(),
        [one] => one.clone(),
        [head @ .., last] => format!("{} and {last}", head.join(", ")),
    }
}

/// The calls of the functions of `module` a refusal names, through the name
/// `name` an import bound to it, in the order of [`KNOWN_MODULES`]:
/// `math.sqrt(x)` and `math.pi()` under `math`; `list.filter(xs, f)`,
/// `list.map(xs, f)` and `list.sum(xs)` under `list`.
pub(super) fn module_calls(module: &str, name: &str) -> String {
    let calls: Vec<String> = names_of(module)
        .iter()
        .map(|function| {
            let args = match (module, *function) {
                (MATH, SQRT) => "x",
                (MATH, PI) => "",
                (LIST, FILTER | MAP) => "xs, f",
                (LIST, SUM) => "xs",
                _ => "...",
            };
            format!("`{name}.{function}({args})`")
        })
        .collect();
    prose_list(&calls)
}

/// `is` for one name, `are` for more: the verb of the list of a refusal.
pub(super) fn verb_of(count: usize) -> &'static str {
    if count == 1 { "is" } else { "are" }
}

/// What the import statement `stmt` binds: the name and what it names. The
/// path of the module is one name (`math`); a path of several names
/// (`a.b`) is a module the native path does not know. `Err` is the construct
/// of the refusal of the statement: the module, with the list of what is
/// known; a name the module does not hold, with the names it holds; or the
/// bound name, when a built-in carries it ([`BUILTINS`]).
pub fn imported(stmt: &Stmt) -> Result<(String, Imported), String> {
    let (path, name, alias) = match &stmt.node {
        StmtKind::Import { path, alias } => (path, None, alias),
        StmtKind::FromImport { path, name, alias } => (path, Some(name), alias),
        _ => unreachable!("an import statement"),
    };
    let written = path.join(".");
    let (module, names): (&'static str, &'static [&'static str]) = KNOWN_MODULES
        .iter()
        .find(|(known, _)| *known == written)
        .copied()
        .ok_or_else(|| {
            let known: Vec<&str> = KNOWN_MODULES.iter().map(|(known, _)| *known).collect();
            format!(
                "an import: the module `{written}` is not known to the native path; {} {}",
                quoted_list(&known),
                verb_of(known.len())
            )
        })?;
    let Some(name) = name else {
        let bound = alias.clone().unwrap_or_else(|| module.to_owned());
        return bound_import(bound, Imported::Module(module));
    };
    let function = names
        .iter()
        .copied()
        .find(|known| *known == name.as_str())
        .ok_or_else(|| {
            format!(
                "an import: `{name}` is not a name of the module `{module}`; {} {}",
                quoted_list(names),
                verb_of(names.len())
            )
        })?;
    let bound = alias.clone().unwrap_or_else(|| name.clone());
    bound_import(
        bound,
        Imported::Function {
            module,
            name: function,
        },
    )
}

/// The binding of an import under the name `bound`: refused when a built-in
/// carries the name ([`BUILTINS`]), with `Err` the construct of the refusal.
fn bound_import(bound: String, imported: Imported) -> Result<(String, Imported), String> {
    if BUILTINS.contains(&bound.as_str()) {
        return Err(format!(
            "an import: `{bound}` is a name of the built-ins; the native path does not re-bind it"
        ));
    }
    Ok((bound, imported))
}

/// Whether a call of the name `name`, with `arity` arguments and no keyword
/// argument, has the shape of the built-in `range` (AZ-0066).
pub(super) fn is_range(name: &str, arity: usize, no_keyword: bool) -> bool {
    name == RANGE && no_keyword && (1..=3).contains(&arity)
}
