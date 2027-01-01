//! The import of a file (AZ-0306; the design of the multi-file build, its
//! sections 3, 4 and 6: the rules R-R2, R-IMP1, R-V3 and R-I1).
//!
//! A unit of a program imports the functions another unit exports, in two
//! forms. `import a.b.c [as d]` binds a module: `d.f(args)` calls the
//! function `f` of that unit. `from a.b.c import f [as g]` binds the function
//! itself: `g(args)` calls it. The caller of [`crate::translate_unit`]
//! resolved the imports of the program and hands their bindings in an
//! [`Imports`]: for each statement of the unit, the name it binds and the
//! [`Interface`] of the unit it names, which lists the functions the unit
//! exports with the signature its Typed IR gives them.
//!
//! A call of an imported function is a call of a declaration (R-IMP1, R-V3):
//! the Typed IR of the caller gains one [`Function`] without block, without
//! slot and without location, named by the symbol of the function in its
//! unit ([`mangle_function`]) and carrying the parameters and the result of
//! the entry. The verifier admits it as a declaration (V17) and checks every
//! call of it against that signature. The lowering emits it as an external
//! declaration and no definition.
//!
//! The result a function declares where its Typed IR says `dynamic` (AZ-0314)
//! stands in the entry ([`Entry::declared`]): the result of a call of a
//! function declared `-> list` or `-> dict` is a list or a dict the
//! translation knows, so `make().append(1)` is translated as it is on a
//! list literal. The declaration keeps the type of the definition, which
//! decides how the result crosses the boundary of the function.
//!
//! What is refused, by name and where it stands: a name a unit does not
//! export, at the import statement or at the reference
//! ([`IMPORT_NOT_EXPORTED`]), with a note that lists the names the module
//! exports; a use of an imported function as a value, since a function of
//! another unit is called and never passed in this slice; the body of a
//! unit, which the initialization of the program alone runs; and a call from
//! a `mem explicit` function, whose callee is not read here.
//!
//! What is admitted with a warning: a local of a function that hides a
//! module binding of the unit (the choice 19 of the multi-file build). The
//! local hides the binding in its scope, as it does without units, and the
//! translation names the hidden binding and the import statement that binds
//! it ([`Imports::hidden_module_warnings`], [`Warning`]); nothing is
//! refused.
//!
//! The module body of the entry unit begins with one call of the body of
//! every other unit of the program, in the order the caller gives them
//! (R-I1), each to the declaration of that body.

use std::collections::BTreeMap;
use std::fmt;
use std::iter::once;

use azro_ast::{DestructPattern, Expr, ExprKind, FnDef, Module, Span, Stmt, StmtKind};
use azro_ir::{FnName, Function, Instruction, Op, Param, SourceLoc, Type, ValueId};

use super::imports::W_HIDDEN_MODULE_BINDING;
use super::{Builder, Script, describe_type};
use crate::{Declared, MODULE_BODY, Outside, lines::Lines};

/// The identifier of the refusal of a function a unit does not export
/// (R-R2).
pub const IMPORT_NOT_EXPORTED: &str = "E-IMPORT-NOT-EXPORTED";

/// The identifier of the refusal of the body of a unit, imported or called
/// from the source (R-V5: the name `module` is reserved).
pub const RESERVED_NAME: &str = "E-RESERVED-NAME";

/// An entry of the interface of a unit: a function of the unit with the
/// signature an importer calls it by, the one its Typed IR holds after
/// inference.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Entry {
    /// The name of the function in its unit, without the sigil of the Typed
    /// IR.
    pub name: String,
    /// The types of its parameters, in order.
    pub params: Vec<Type>,
    /// The type of its result: the one of its definition in the Typed IR,
    /// which fixes how the result crosses the boundary of the function.
    pub result: Type,
    /// The collection the function declares as its result (`-> list`,
    /// `-> dict`) where [`Self::result`] is `dynamic` (AZ-0314): the box the
    /// call gives is a list or a dict the translation knows. `None` for any
    /// other result.
    pub declared: Option<Declared>,
}

/// The interface of a unit: what its importers read of it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Interface {
    /// The name of the unit: the name of its module in the program, its
    /// path without the suffix `.az` and `/` between its folders.
    pub module_name: String,
    /// The entries: one per function the unit exports, and `module` when
    /// the Typed IR of the unit holds its module body, since the
    /// initialization of a program calls it.
    pub entries: Vec<Entry>,
}

impl Interface {
    /// The entry named `name`.
    #[must_use]
    pub fn entry(&self, name: &str) -> Option<&Entry> {
        self.entries.iter().find(|entry| entry.name == name)
    }
}

/// The units of the program a unit imports, as its translation reads them:
/// the bindings of its import statements and, for the entry alone, the
/// bodies its module body calls first.
///
/// The keys are the names the statements bind: the alias when there is one,
/// or else the last segment of the path for `import` and the name for
/// `from`. A statement whose binding stands in neither table names no unit
/// here, and is decided as it is without the units: a built-in module binds
/// its name, and any other module is refused by name.
#[derive(Debug, Clone, Default, PartialEq, Eq)]
pub struct Imports {
    /// The unit is the entry of the program: its module body calls the
    /// bodies of the other units before its own statements. A unit that is
    /// not the entry calls no body.
    pub entry: bool,
    /// The bindings of the `import` statements of the unit: the bound name
    /// and the interface of the unit resolved.
    pub modules: BTreeMap<String, Interface>,
    /// The bindings of its `from` imports: the bound name and the interface
    /// of the unit resolved.
    pub names: BTreeMap<String, Interface>,
    /// The module names of the units whose body the entry calls, in the
    /// order the program runs them: dependencies first.
    pub bodies: Vec<String>,
}

impl Imports {
    /// No unit: what the entry points that translate one file alone hand to
    /// the translation.
    #[must_use]
    pub fn none() -> Self {
        Self::default()
    }

    /// The warnings of the translation of the unit `module`, parsed from
    /// `source`, on the locals of its functions that hide a module binding
    /// of the unit (the choice 19 of the multi-file build): a parameter, or
    /// a name a statement of the body binds (`let`, with or without a
    /// destructuring, `for`, the clause of a `catch`, `own`), named as a
    /// key of [`Self::modules`]. The local hides the binding in its scope,
    /// so `m.f(...)` calls no function of the unit there; the program is
    /// translated as before and nothing is refused.
    ///
    /// One [`Warning`] per parameter and per statement that binds such a
    /// name, in the order of the source, in every function of the top level,
    /// every method of a class and every function nested in a body: at the
    /// position of the function for a parameter, at that of the statement
    /// otherwise. Its note names the hidden binding and the import
    /// statement of the unit that binds it. A function without such a local
    /// gives none, and a unit that imports no unit gives none; a local that
    /// hides a name a `from` import binds, or a built-in module, is outside
    /// the choice and gives none. The caller writes the file of the unit
    /// before the position when it prints them.
    #[must_use]
    pub fn hidden_module_warnings(&self, module: &Module, source: &str) -> Vec<Warning> {
        if self.modules.is_empty() {
            return Vec::new();
        }
        let lines = Lines::new(source);
        let statements = import_statements(module, self, &lines, source);
        let hidden = Hidden {
            imports: self,
            lines: &lines,
            statements,
        };
        let mut warnings = Vec::new();
        for stmt in &module.stmts {
            match &stmt.node {
                StmtKind::FnDef(def) => hidden.in_function(def, stmt.span.start, &mut warnings),
                StmtKind::ClassDef(class) => {
                    for method in &class.body {
                        if let StmtKind::FnDef(def) = &method.node {
                            hidden.in_function(def, method.span.start, &mut warnings);
                        }
                    }
                }
                _ => {}
            }
        }
        warnings
    }
}

/// A warning of the translation of a unit: what the translation admits and
/// names, as a local that hides a module binding
/// ([`Imports::hidden_module_warnings`]). Its fields are those of a
/// diagnostic of the discovery of the units, without the file: the unit is
/// the file, and the driver of the program writes it first.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Warning {
    /// The identifier of the warning, which starts with `W-`.
    pub code: &'static str,
    /// The line, from 1.
    pub line: u32,
    /// The column, from 1.
    pub column: u32,
    /// What is admitted.
    pub message: String,
    /// One line each, printed after the message and indented by two spaces.
    pub notes: Vec<String>,
}

impl fmt::Display for Warning {
    /// `line:column: warning[CODE]: message`, then one note per line,
    /// indented by two spaces: the form of a diagnostic of the discovery of
    /// the units, without the file.
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}:{}: warning[{}]: {}",
            self.line, self.column, self.code, self.message
        )?;
        for note in &self.notes {
            write!(f, "\n  {note}")?;
        }
        Ok(())
    }
}

/// What the search for the locals that hide a module binding reads: the
/// bindings of the unit, the lines of its source and its import statements.
struct Hidden<'a> {
    imports: &'a Imports,
    lines: &'a Lines,
    /// For each module binding, the import statement that binds it: its
    /// line, its column and its first line as written.
    statements: BTreeMap<&'a str, (u32, u32, String)>,
}

impl Hidden<'_> {
    /// The warnings of the function `def`, whose definition starts at the
    /// byte `start`: one per parameter named as a module binding, then one
    /// per statement of its body that binds such a name. A function nested
    /// in the body is read as a function of its own.
    fn in_function(&self, def: &FnDef, start: usize, warnings: &mut Vec<Warning>) {
        for param in &def.params {
            if let Some(unit) = self.imports.modules.get(&param.name) {
                let (line, column) = self.at(start);
                warnings.push(Warning {
                    code: W_HIDDEN_MODULE_BINDING,
                    line,
                    column,
                    message: format!(
                        "the parameter `{}` of `{}` hides the module binding `{}` in its scope: \
                         `{}.f(...)` calls no function of the unit there",
                        param.name, def.name, param.name, param.name
                    ),
                    notes: vec![self.note(&param.name, &unit.module_name)],
                });
            }
        }
        self.in_statements(&def.body, &def.name, warnings);
    }

    /// The warnings of the statements `stmts` of the function `function`.
    fn in_statements(&self, stmts: &[Stmt], function: &str, warnings: &mut Vec<Warning>) {
        for stmt in stmts {
            if let StmtKind::FnDef(def) = &stmt.node {
                self.in_function(def, stmt.span.start, warnings);
                continue;
            }
            for name in bound_by(stmt) {
                if let Some(unit) = self.imports.modules.get(name) {
                    let (line, column) = self.at(stmt.span.start);
                    warnings.push(Warning {
                        code: W_HIDDEN_MODULE_BINDING,
                        line,
                        column,
                        message: format!(
                            "the local `{name}` of `{function}`, bound here, hides the module \
                             binding `{name}` in its scope: `{name}.f(...)` calls no function of \
                             the unit there"
                        ),
                        notes: vec![self.note(name, &unit.module_name)],
                    });
                }
            }
            for block in blocks_of(stmt) {
                self.in_statements(block, function, warnings);
            }
        }
    }

    /// The line and the column of the byte `offset`.
    fn at(&self, offset: usize) -> (u32, u32) {
        let (line, column) = self.lines.line_column(offset);
        (
            u32::try_from(line).unwrap_or(u32::MAX),
            u32::try_from(column).unwrap_or(u32::MAX),
        )
    }

    /// The note of the warning on the local `name`: the binding it hides
    /// and the import statement that binds it, with its position and its
    /// text when the unit holds the statement.
    fn note(&self, name: &str, unit: &str) -> String {
        match self.statements.get(name) {
            Some((line, column, text)) => format!(
                "`{name}` is bound to the module `{unit}` by the import statement at {line}:{column}: \
                 `{text}`"
            ),
            None => format!("`{name}` is bound to the module `{unit}` by an import statement"),
        }
    }
}

/// The names a statement binds in the body of a function: `let` (with or
/// without a destructuring), `for`, the clause of a `catch` and `own`. An
/// assignment binds nothing; a function nested in the body binds its own
/// parameters and locals, which [`Hidden::in_function`] reads.
fn bound_by(stmt: &Stmt) -> Vec<&str> {
    match &stmt.node {
        StmtKind::Let { name, .. }
        | StmtKind::For { name, .. }
        | StmtKind::OwnAlloc { name, .. }
        | StmtKind::OwnDecl { name, .. } => vec![name],
        StmtKind::LetDestruct { pattern, .. } => destructured(pattern),
        StmtKind::Try {
            catch_clause: Some(catch),
            ..
        } => catch.err_var.as_deref().into_iter().collect(),
        _ => Vec::new(),
    }
}

/// The names a destructuring `let` binds.
fn destructured(pattern: &DestructPattern) -> Vec<&str> {
    match pattern {
        DestructPattern::List { names, rest } => names
            .iter()
            .map(String::as_str)
            .chain(rest.as_deref())
            .collect(),
        DestructPattern::Dict { entries, rest } => entries
            .iter()
            .map(|(_, name)| name.as_str())
            .chain(rest.as_deref())
            .collect(),
    }
}

/// The lists of statements that `stmt` holds directly.
fn blocks_of(stmt: &Stmt) -> Vec<&[Stmt]> {
    match &stmt.node {
        StmtKind::FnDef(def) => vec![def.body.as_slice()],
        StmtKind::ClassDef(class) => vec![class.body.as_slice()],
        StmtKind::If {
            then_body,
            elif_clauses,
            else_body,
            ..
        } => once(then_body.as_slice())
            .chain(elif_clauses.iter().map(|(_, body)| body.as_slice()))
            .chain(else_body.as_deref())
            .collect(),
        StmtKind::Unless {
            body, else_body, ..
        } => once(body.as_slice()).chain(else_body.as_deref()).collect(),
        StmtKind::While { body, .. }
        | StmtKind::Until { body, .. }
        | StmtKind::For { body, .. }
        | StmtKind::Repeat { body, .. } => vec![body.as_slice()],
        StmtKind::Match {
            arms, else_body, ..
        } => arms
            .iter()
            .map(|arm| arm.body.as_slice())
            .chain(else_body.as_deref())
            .collect(),
        StmtKind::Try {
            body,
            catch_clause,
            finally_body,
        } => once(body.as_slice())
            .chain(catch_clause.iter().map(|catch| catch.body.as_slice()))
            .chain(finally_body.as_deref())
            .collect(),
        _ => Vec::new(),
    }
}

/// For each module binding of `imports`, the import statement of the top
/// level of `module` that binds it, when the unit holds it: its line, its
/// column and its first line as written.
fn import_statements<'a>(
    module: &'a Module,
    imports: &Imports,
    lines: &Lines,
    source: &str,
) -> BTreeMap<&'a str, (u32, u32, String)> {
    module
        .stmts
        .iter()
        .filter_map(|stmt| match &stmt.node {
            StmtKind::Import { path, alias } => {
                let name = alias
                    .as_deref()
                    .or_else(|| path.last().map(String::as_str))?;
                imports.modules.contains_key(name).then(|| {
                    let (line, column) = lines.line_column(stmt.span.start);
                    (
                        name,
                        (
                            u32::try_from(line).unwrap_or(u32::MAX),
                            u32::try_from(column).unwrap_or(u32::MAX),
                            first_line(source, stmt.span.start),
                        ),
                    )
                })
            }
            _ => None,
        })
        .collect()
}

/// The first line of the statement that starts at `start`, as written.
fn first_line(source: &str, start: usize) -> String {
    source
        .get(start..)
        .and_then(|rest| rest.lines().next())
        .unwrap_or("")
        .trim_end()
        .to_owned()
}

/// The binding of an import statement that names a unit of [`Imports`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum Binding {
    /// `import a.b.c [as d]`: the name bound and the interface of the unit.
    Module {
        /// The name the statement binds.
        name: String,
        /// The interface of the unit.
        unit: Interface,
    },
    /// `from a.b.c import f [as g]`: the name bound, the interface of the
    /// unit and the function of the unit it names.
    Function {
        /// The name the statement binds.
        name: String,
        /// The interface of the unit.
        unit: Interface,
        /// The name of the function in its unit: `f`.
        function: String,
    },
}

impl Binding {
    /// The name the statement binds.
    pub(crate) fn name(&self) -> &str {
        match self {
            Self::Module { name, .. } | Self::Function { name, .. } => name,
        }
    }
}

/// What the import statement `stmt` binds among the units of `imports`.
///
/// `Some(Ok(binding))` when the statement names a unit: its binding stands
/// in the table of its form, under the name it binds. `Some(Err(construct))`
/// when a `from` import names a function its unit does not export
/// ([`IMPORT_NOT_EXPORTED`]) or imports the body of a unit
/// ([`RESERVED_NAME`]): `construct` is the refusal of the statement. `None`
/// when the statement names no unit of `imports`: the caller decides the
/// statement as it does without the units.
pub(crate) fn binding(stmt: &Stmt, imports: &Imports) -> Option<Result<Binding, String>> {
    match &stmt.node {
        StmtKind::Import { path, alias } => {
            let name = alias.clone().or_else(|| path.last().cloned())?;
            let unit = imports.modules.get(&name)?.clone();
            Some(Ok(Binding::Module { name, unit }))
        }
        StmtKind::FromImport { path, name, alias } => {
            let bound = alias.clone().unwrap_or_else(|| name.clone());
            let unit = imports.names.get(&bound)?.clone();
            if name == MODULE_BODY {
                return Some(Err(format!(
                    "the import of `{MODULE_BODY}` from the unit `{}`: the body of a unit is run by \
                     the initialization of the program, once, and is not imported ({RESERVED_NAME})",
                    unit.module_name
                )));
            }
            if unit.entry(name).is_none() {
                let written = path.join(".");
                return Some(Err(not_exported(&unit, &written, name)));
            }
            Some(Ok(Binding::Function {
                name: bound,
                unit,
                function: name.clone(),
            }))
        }
        _ => None,
    }
}

/// The bindings of the import statements of a unit that name units of the
/// program, as its functions and its module body read them. The translation
/// of the unit records them before anything translates
/// ([`Builder::unit_module`], [`Builder::unit_function`]).
#[derive(Debug, Default)]
pub(crate) struct FileImports {
    /// `import a.b.c [as d]`: the name bound and the interface of the unit.
    modules: BTreeMap<String, Interface>,
    /// `from a.b.c import f [as g]`: the name bound, the interface of the
    /// unit and the function it names.
    functions: BTreeMap<String, ImportedFunction>,
}

impl FileImports {
    /// Records `binding`, the binding of an import statement of the unit.
    pub(crate) fn record(&mut self, binding: &Binding) {
        match binding {
            Binding::Module { name, unit } => {
                self.modules.insert(name.clone(), unit.clone());
            }
            Binding::Function {
                name,
                unit,
                function,
            } => {
                self.functions.insert(
                    name.clone(),
                    ImportedFunction {
                        unit: unit.clone(),
                        function: function.clone(),
                    },
                );
            }
        }
    }

    /// The unit the module binding `name` names.
    fn module(&self, name: &str) -> Option<&Interface> {
        self.modules.get(name)
    }

    /// The function an import of a unit bound `name` to.
    fn function(&self, name: &str) -> Option<&ImportedFunction> {
        self.functions.get(name)
    }
}

/// A function of a unit bound by a `from` import of the unit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) struct ImportedFunction {
    /// The interface of the unit.
    pub unit: Interface,
    /// The name of the function in its unit.
    pub function: String,
}

/// The symbol of the function `function` of the module `module`:
/// `azro_fn_<n>_<module>_<n>_<function>`, each name escaped byte by byte and
/// preceded by its length in bytes.
///
/// This is the symbol of `abi::mangle_function` of the code generation,
/// written here as well because this crate reads no code generation: the
/// two agree on every name (the test of the crate `azro-codegen` compares
/// them). Each byte of a name that is not an ASCII letter or a digit becomes
/// `_`, two hexadecimal digits and `_`, so that no separator built from `_`
/// can be read as a byte of a name and two functions of two units never
/// share a symbol.
#[must_use]
pub fn mangle_function(module: &str, function: &str) -> String {
    let module = escape_name(module);
    let function = escape_name(function);
    format!(
        "azro_fn_{}_{}_{}_{}",
        module.len(),
        module,
        function.len(),
        function
    )
}

/// The bytes of `name`, each that is not an ASCII letter or a digit written
/// as `_`, two hexadecimal digits and `_`.
fn escape_name(name: &str) -> String {
    let mut escaped = String::with_capacity(name.len());
    for byte in name.bytes() {
        if byte.is_ascii_alphanumeric() {
            escaped.push(char::from(byte));
        } else {
            use std::fmt::Write as _;
            let _ = write!(escaped, "_{byte:02x}_");
        }
    }
    escaped
}

/// The refusal of the function `function` of the unit `unit`, which does
/// not export it (R-R2). `module` is the module as the source names it
/// where the refusal stands: the name of a module binding at a reference,
/// the path of the statement at a `from` import. The message ends with the
/// note of the code: the names the unit exports, in the order of its
/// interface, or the sentence that says it exports nothing; the note is a
/// line of its own, indented by two spaces, as a note of the discovery of
/// the units is.
fn not_exported(unit: &Interface, module: &str, function: &str) -> String {
    format!(
        "the function `{function}` of the module `{module}`, which does not export it: a module \
         exports its functions by `export` ({IMPORT_NOT_EXPORTED})\n  {}",
        exported(unit, module)
    )
}

/// The note of [`IMPORT_NOT_EXPORTED`]: the names `unit` exports, in the
/// order of its interface, which is the sorted order of the names; the body
/// of the unit stands in the interface for the initialization of the program
/// alone and is not one of them. A unit without an export says so.
fn exported(unit: &Interface, module: &str) -> String {
    let names: Vec<&str> = unit
        .entries
        .iter()
        .map(|entry| entry.name.as_str())
        .filter(|name| *name != MODULE_BODY)
        .collect();
    if names.is_empty() {
        format!("the module `{module}` exports nothing")
    } else {
        format!(
            "the module `{module}` exports {}",
            super::imports::quoted_list(&names)
        )
    }
}

/// The refusal of the use of `written` as a value: a function of the unit
/// `unit`.
fn used_as_a_value(written: &str, unit: &str) -> String {
    format!(
        "`{written}`, a function of the unit `{unit}`, used as a value: a function of another unit \
         is called, not passed, in this slice"
    )
}

/// The declaration of the entry `entry`, the function of a unit whose symbol
/// is `symbol`, in the Typed IR of a unit that calls it (R-IMP1): a function
/// without block, without slot and without location, with the parameters
/// and the result of the entry.
fn declaration(symbol: &str, entry: &Entry) -> Function {
    Function {
        name: FnName::new(symbol.to_owned()),
        params: entry
            .params
            .iter()
            .enumerate()
            .map(|(index, ty)| Param {
                name: ValueId::new(format!("p{index}")),
                ty: ty.clone(),
            })
            .collect(),
        result: entry.result.clone(),
        loc: None,
        slots: Vec::new(),
        blocks: Vec::new(),
    }
}

/// The entry of the module body of a unit: no parameter, the result `none`,
/// as the verifier fixes the module body (R6).
fn body_entry() -> Entry {
    Entry {
        name: MODULE_BODY.to_owned(),
        params: Vec::new(),
        result: Type::None,
        declared: None,
    }
}

/// Puts at the top of the module body `body` of the entry one call of the
/// body of each unit of `bodies`, in order (R-I1): a call of the declaration
/// of the body of that unit, whose result nothing reads. Each declaration is
/// added to `declarations` when it stands there not yet. The calls precede
/// the statements of the entry, so that every body of the program runs
/// before them, each once.
pub(crate) fn call_bodies(
    body: &mut Function,
    bodies: &[String],
    declarations: &mut BTreeMap<String, Function>,
) {
    let entry = body_entry();
    let mut calls = Vec::with_capacity(bodies.len());
    for (index, unit) in bodies.iter().enumerate() {
        let symbol = mangle_function(unit, MODULE_BODY);
        declarations
            .entry(symbol.clone())
            .or_insert_with(|| declaration(&symbol, &entry));
        calls.push(Instruction {
            result: Some(ValueId::new(format!("body{index}"))),
            ty: Some(Type::None),
            op: Op::Call {
                callee: FnName::new(symbol),
                args: Vec::new(),
                catch: None,
            },
            loc: SourceLoc::new(1, 1),
        });
    }
    if let Some(entry) = body.blocks.first_mut() {
        entry.instrs.splice(0..0, calls);
    }
}

/// A function of a unit as a call names it: the unit and the function, with
/// the two names a refusal writes.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Callee<'a> {
    /// The interface of the unit.
    pub unit: &'a Interface,
    /// The name of the function in its unit.
    pub function: String,
    /// The callee as the source writes it at the call: `c.f`, `d.f` or `f`.
    pub written: String,
    /// The module as the source names it at the call: the name of the
    /// module binding, or the name of the unit for a `from` import.
    pub module: String,
}

impl<'a> Builder<'a> {
    /// The unit the module binding `name` names, when an import of a unit
    /// bound it; `None` without units, for the verification and for a
    /// function translated alone.
    pub(super) fn unit_module(&self, name: &str) -> Option<&'a Interface> {
        self.units?.module(name)
    }

    /// The function an import of a unit bound `name` to.
    pub(super) fn unit_function(&self, name: &str) -> Option<&'a ImportedFunction> {
        self.units?.function(name)
    }

    /// Why `name`, which an import of a unit bound, is no value of the
    /// function: a function of a unit is called and never passed, and a
    /// module binding is called through and is no value.
    pub(super) fn unit_unbound(&self, name: &str) -> Option<String> {
        let units = self.units?;
        if let Some(imported) = units.function(name) {
            return Some(used_as_a_value(name, &imported.unit.module_name));
        }
        units
            .module(name)
            .map(|unit| format!("`{name}`, which an import binds to the module `{}`: the native path calls its functions (`{name}.f(args)`) and gives no value to a module", unit.module_name))
    }

    /// The refusal of the attribute `object.field` of a module binding
    /// `object` of a unit, read as a value: the function it names is called
    /// and never passed, a name the unit does not export is refused as at a
    /// call, and the body of the unit is never read.
    pub(super) fn unit_attribute(
        &self,
        unit: &'a Interface,
        object: &str,
        field: &str,
        span: Span,
    ) -> Outside {
        let written = format!("{object}.{field}");
        if let Some(construct) = unit_refusal(unit, field, &written, object) {
            return Outside::new(&construct, span);
        }
        Outside::new(&used_as_a_value(&written, &unit.module_name), span)
    }

    /// A call of the function `callee.function` of the unit `callee.unit`
    /// (R-IMP1): `call @<symbol>` with the result type of the entry, and the
    /// declaration of that symbol appended to the Typed IR of the unit. The
    /// arguments are translated as those of a call of a function of the
    /// file. Where the entry declares a collection ([`Entry::declared`],
    /// AZ-0314), the result of the call is a list or a dict the translation
    /// knows. Refused by name, at the call: the body of a unit, a function
    /// the unit does not export, a keyword argument (the interface holds the
    /// types of the parameters, not their names), a call inside a `mem
    /// explicit` function and another number of arguments than the entry
    /// takes.
    pub(super) fn unit_call(
        &mut self,
        callee: Callee<'a>,
        args: &[Expr],
        kwargs: &[(String, Expr)],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        if !kwargs.is_empty() {
            return Err(Outside::new("a call with keyword arguments", span));
        }
        if let Some(construct) = unit_refusal(
            callee.unit,
            &callee.function,
            &callee.written,
            &callee.module,
        ) {
            return Err(Outside::new(&construct, span));
        }
        let entry = callee
            .unit
            .entry(&callee.function)
            .expect("a function a unit exports");
        if self.explicit {
            return Err(Outside::new(
                &format!(
                    "a call of `{}` inside a `mem explicit` function: `{}` is a function of another \
                     unit, whose body the translation does not read, so it may put a managed object \
                     on the call path ({})",
                    callee.written,
                    callee.written,
                    super::MEM_MANAGED
                ),
                span,
            ));
        }
        let takes = entry.params.len();
        if args.len() != takes {
            return Err(Outside::new(
                &format!(
                    "a call of `{}` with {} argument{}, which takes {takes}",
                    callee.written,
                    args.len(),
                    if args.len() == 1 { "" } else { "s" }
                ),
                span,
            ));
        }
        let mut values = Vec::with_capacity(args.len());
        for (position, arg) in args.iter().enumerate() {
            let value = self.expr(arg, script)?;
            // AZ-0145, section 3.6, rule 4: an owner or a reference is no
            // argument of a call in this slice.
            let ty = self.type_of(&value);
            if ty.is_explicit() {
                return Err(Outside::new(
                    &format!(
                        "{}, as an argument of the call of `{}`: a value of the explicit memory domain \
                         does not cross a function boundary",
                        describe_type(&ty),
                        callee.written
                    ),
                    arg.span,
                ));
            }
            // A box given to a parameter annotated `str` (AZ-0140, AZ-0324):
            // proved a string box on every edge by the string analysis of the
            // Typed IR when the function is built, as the lowering decides it.
            if entry.params.get(position) == Some(&Type::Str) && self.is_box(&value) {
                self.note_string_argument(
                    value.clone(),
                    position + 1,
                    &format!("`{}`", callee.written),
                    arg.span,
                );
            }
            values.push(value);
        }
        // The arguments the call reads by their name alone, for the
        // ownership facts, as for a function of the file.
        let arguments = args
            .iter()
            .filter_map(|arg| match &arg.node {
                ExprKind::Name(name) if self.holds_a_place(name) => Some(name.clone()),
                _ => None,
            })
            .collect();
        let symbol = mangle_function(&callee.unit.module_name, &callee.function);
        script.call(&symbol, arguments, self.lines.position(span.start));
        // The callee may change the elements of a list it receives.
        self.call_takes_lists(&values);
        let call = Op::Call {
            callee: FnName::new(symbol.clone()),
            args: values,
            catch: None,
        };
        let value = self.compute_typed("t", call, entry.result.clone(), span);
        // The collection the function declares as its result (AZ-0314): the
        // box the call gives is a list or a dict the translation knows, as
        // the result of a callee of the file annotated `-> dict` is.
        if self.type_of(&value) == Type::Dynamic {
            match entry.declared {
                Some(Declared::List) => {
                    self.lists.insert(value.clone());
                }
                Some(Declared::Dict) => {
                    self.dicts.insert(value.clone());
                }
                None => {}
            }
        }
        self.declarations.push(declaration(&symbol, entry));
        Ok(value)
    }
}

/// The refusal of a reference to the function `function` of `unit`, when the
/// source names the callee `written` and the module `module`: the body of a
/// unit, which the initialization alone runs, or a function the unit does
/// not export, whose refusal ends with the names it exports. `None` for a
/// function the unit exports.
fn unit_refusal(unit: &Interface, function: &str, written: &str, module: &str) -> Option<String> {
    if function == MODULE_BODY {
        return Some(format!(
            "`{written}`, the body of the unit `{}`: the body of a unit is run by the \
             initialization of the program, once, and is not called from the source \
             ({RESERVED_NAME})",
            unit.module_name
        ));
    }
    unit.entry(function)
        .is_none()
        .then(|| not_exported(unit, module, function))
}
