//! The top level of a file as its `export` statements read it (AZ-0304)
//! and as the gate names a statement of it: [`ExportNames`] decides an
//! export, and [`describe_top_level`] and its companions name the construct
//! of a statement the native entry refuses before translating anything, at
//! a statement or at a span. It hands its public functions, the identifiers
//! of the refusals and `ExportNames` to the crate; it reads no field of
//! `Builder`.

use std::collections::BTreeSet;

use azro_ast::{ExprKind, Span, Stmt, StmtKind};

use super::{
    MEM_EXIT, bindings_of, describe_stmt, explicit_statement, file_imports, imported, is_range,
};

/// The identifier of the refusal of the export of a name that is neither a
/// function of the file nor a binding, a class or a name an import of the
/// file bound (AZ-0304).
pub const EXPORT_UNKNOWN: &str = "E-EXPORT-UNKNOWN";

/// The identifier of the refusal of the export of a binding or of a class
/// (AZ-0304): the signature of neither is defined, so a module exports its
/// functions alone.
pub const EXPORT_KIND: &str = "E-EXPORT-KIND";

/// The identifier of the refusal of the export of a name an import bound
/// (AZ-0304): a re-export.
pub const EXPORT_OF_IMPORT: &str = "E-EXPORT-OF-IMPORT";

/// The names of the top level of a file as its `export` statements read them
/// (AZ-0304; the rules R-INT and R-V4 of the multi-file build): the
/// functions of the file, its bindings, its classes and the names its
/// imports bound. The native entry and the gate build it once, before they
/// decide the `export` statements of the file.
#[derive(Debug, Default)]
pub struct ExportNames {
    /// The functions of the file: the `fn` definitions of the top level,
    /// wherever they stand in the text. A method or a lambda lifted into a
    /// function of the module is not one: `export` names a top-level `fn`.
    functions: BTreeSet<String>,
    /// The bindings of the top level, at any depth of its blocks.
    bindings: BTreeSet<String>,
    /// The classes declared at the top level, admitted by the scan or not.
    classes: BTreeSet<String>,
    /// The names the import statements of the top level bind.
    imports: BTreeSet<String>,
}

impl ExportNames {
    /// The names of the top level of `module`.
    pub fn of(module: &azro_ast::Module) -> Self {
        let mut names = Self::default();
        for stmt in &module.stmts {
            match &stmt.node {
                StmtKind::FnDef(def) => {
                    names.functions.insert(def.name.clone());
                }
                StmtKind::ClassDef(class) => {
                    names.classes.insert(class.name.clone());
                }
                StmtKind::Import { .. } | StmtKind::FromImport { .. } => {
                    if let Ok((bound, _)) = imported(stmt) {
                        names.imports.insert(bound);
                    }
                }
                _ => {}
            }
        }
        names.bindings = bindings_of(&module.stmts)
            .into_iter()
            .map(|(name, _)| name)
            .collect();
        names
    }

    /// Records `name` as bound by an import statement of the file: the
    /// bindings of the units of the program are decided by the caller
    /// (AZ-0306; [`file_imports::binding`]), which hands them here.
    pub fn bind_import(&mut self, name: &str) {
        self.imports.insert(name.to_owned());
    }

    /// The decision on `export name` at the top level of the file: `Ok(())`
    /// when `name` is a function of the file; otherwise `Err` is the
    /// construct of the refusal, which names the rule and its identifier.
    /// A name that is both a binding and bound by an import is refused as a
    /// binding, and one that is both a class and bound by an import as a
    /// class: the file declares it.
    pub fn export(&self, name: &str) -> Result<(), String> {
        if self.functions.contains(name) {
            return Ok(());
        }
        let (which, rule, code) = if self.bindings.contains(name) {
            (
                "which is a binding",
                "a module exports its functions alone",
                EXPORT_KIND,
            )
        } else if self.classes.contains(name) {
            (
                "which is a class",
                "a module exports its functions alone",
                EXPORT_KIND,
            )
        } else if self.imports.contains(name) {
            (
                "which an import bound",
                "a module exports the functions it defines",
                EXPORT_OF_IMPORT,
            )
        } else {
            (
                "which is not a function of the file",
                "a module exports its functions alone",
                EXPORT_UNKNOWN,
            )
        };
        Err(format!("the export of `{name}`, {which}: {rule} ({code})"))
    }
}

/// Names the construct of a statement of the top level of a file that the
/// native entry refuses before translating anything. `None` for a statement
/// the translation of the module body decides (`while` included) and for a
/// function definition, which is a function of the module.
pub fn describe_top_level(stmt: &Stmt) -> Option<String> {
    match &stmt.node {
        StmtKind::FnDef(_)
        | StmtKind::Let { .. }
        | StmtKind::Assign { .. }
        | StmtKind::AugAssign { .. }
        | StmtKind::Return(_)
        | StmtKind::Expr(_)
        | StmtKind::If { .. }
        | StmtKind::While { .. }
        | StmtKind::Pass => None,
        StmtKind::Until { .. } | StmtKind::Repeat { .. } | StmtKind::Unless { .. } => None,
        // A `try` statement and a `raise` (AZ-0157): the translation of the
        // module body decides them, as it decides a `while`.
        StmtKind::Try { .. } | StmtKind::Raise(_) => None,
        // A destructuring assignment (AZ-0156): the translation of the body
        // decides it, as it decides a `let`.
        StmtKind::LetDestruct { .. } => None,
        // A `for` loop over a list literal (AZ-0099, slice 4c): the translation
        // of the module body decides. Over anything else the statement is
        // refused here, before the body translates, so that the refusal names
        // the loop where it stands.
        StmtKind::For { iter, .. } => match &iter.node {
            ExprKind::List(_) | ExprKind::Tuple(_) | ExprKind::Range { .. } => None,
            // A loop over `range(..)` (AZ-0066): the translation of the body
            // decides, as for the literal.
            ExprKind::Call {
                callee,
                args,
                kwargs,
            } => match &callee.node {
                ExprKind::Name(name) if is_range(name, args.len(), kwargs.is_empty()) => None,
                _ => Some(describe_stmt(stmt)),
            },
            // A dict: the loop over the snapshot of its keys, as the body
            // decides it (AZ-0165).
            ExprKind::Dict(_) => None,
            // A string literal (AZ-0178, the decision (533)): as for a dict,
            // the translation of the body decides, and decides as it does
            // inside a function (AZ-0164): an index loop over `str.len` whose
            // body reads its scalar value through `str.get`, never a list
            // built from the characters. A string that is not a literal (a
            // concatenation, an interpolated string) is refused here as any
            // other iterable.
            ExprKind::Str(_) => None,
            // A name: the translation of the body decides (a list, a tuple
            // or a dict it knows, AZ-0165 for the dict) and refuses it there
            // as ``a `for` loop``.
            ExprKind::Name(_) => None,
            _ => Some(describe_stmt(stmt)),
        },
        // An import of a module the native path knows binds its name for the
        // file (AZ-0121): the pre-scan of the file records the binding and
        // never asks here. Inside a block of the top level the statement is
        // refused, named as one of the top level since the gate asks here
        // for it; an import the native path refuses keeps the name of its
        // refusal.
        StmtKind::Import { .. } | StmtKind::FromImport { .. } => Some(match imported(stmt) {
            Ok(_) => "an import inside a block of the top level: an import binds at the top \
                      level of the file alone"
                .to_owned(),
            Err(construct) => construct,
        }),
        // An export statement of the top level is decided by the names of the
        // file ([`ExportNames`]), never here: the native entry and the gate
        // record the functions it exports and refuse the others by name, and
        // the module body holds no export statement. The statement reaches
        // the body of the gate inside a block of the top level alone, which
        // is refused there: an export marks a function of the file at the
        // top level alone (AZ-0304).
        StmtKind::Export { .. } => Some(
            "an export inside a block of the top level: an export marks a function of the \
                  file at the top level alone"
                .to_owned(),
        ),
        // A class declared at the top level of the file (AZ-0158): the
        // pre-scan of the file decides it, and the translation of the body
        // declares it; the verification refuses it there by name.
        StmtKind::ClassDef(_) => None,
        // An owner at the top level of the file: outside a `mem explicit`
        // function, as in any ordinary function (E-MEM-EXIT).
        StmtKind::OwnAlloc { .. } | StmtKind::OwnDecl { .. } => Some(format!(
            "{}, outside a `mem explicit` function ({MEM_EXIT})",
            explicit_statement(stmt)
        )),
        _ => Some(describe_stmt(stmt)),
    }
}

/// Names the construct that the translation of the module body refused at
/// `span`: the statement of `body`, the statements of the top level of a file,
/// that spans `span`, or the one nested in a block of a statement of `body`,
/// named as [`describe_top_level`] names it: a construct of the top level is
/// not inside a function. `None` when no statement spans `span`, or when the
/// top level has no name of its own for the statement: the name of the
/// translation of a function body is then right at the top level too (a
/// `while` loop).
pub fn describe_top_level_at(body: &[Stmt], span: Span) -> Option<String> {
    statement_at(body, span).and_then(describe_top_level)
}

/// Names the import statement that the translation of the module body
/// refused at `span`, as [`describe_top_level`] names it: an import inside a
/// block of the top level, with the text of the gate, or the refusal of the
/// import itself when the native path refuses it. `None` for any other
/// statement: the name of the translation of a function body stands for it.
pub fn describe_import_at(body: &[Stmt], span: Span) -> Option<String> {
    statement_at(body, span)
        .filter(|stmt| {
            matches!(
                stmt.node,
                StmtKind::Import { .. } | StmtKind::FromImport { .. }
            )
        })
        .and_then(describe_top_level)
}

/// Names the import statement that the translation of the module body
/// refused at `span` when it names a unit of the program (AZ-0306;
/// [`file_imports::binding`]): an import inside a block of the top level
/// binds no unit, as it binds no built-in module, and is named as one; an
/// import whose binding the units refuse keeps the name of that refusal.
/// `None` for any other statement, which [`describe_import_at`] names.
pub fn describe_unit_import_at(
    body: &[Stmt],
    span: Span,
    imports: &file_imports::Imports,
) -> Option<String> {
    let stmt = statement_at(body, span)?;
    if !matches!(
        stmt.node,
        StmtKind::Import { .. } | StmtKind::FromImport { .. }
    ) {
        return None;
    }
    match file_imports::binding(stmt, imports)? {
        Ok(_) => Some(
            "an import inside a block of the top level: an import binds at the top \
             level of the file alone"
                .to_owned(),
        ),
        Err(construct) => Some(construct),
    }
}

/// The refusal of the export statement that spans `span` in `body`, decided
/// by the names of the top level of `module` ([`ExportNames`]): the
/// construct of its refusal, or `None` when the statement is not an export
/// or names a function of the file (AZ-0304).
pub fn describe_export_at(exported: &ExportNames, body: &[Stmt], span: Span) -> Option<String> {
    match &statement_at(body, span)?.node {
        StmtKind::Export { name } => exported.export(name).err(),
        _ => None,
    }
}

/// The statement of `stmts` that spans `span`, or the one nested in a block
/// of a statement of `stmts`, at any depth.
fn statement_at(stmts: &[Stmt], span: Span) -> Option<&Stmt> {
    if let Some(found) = stmts.iter().find(|stmt| stmt.span == span) {
        return Some(found);
    }
    stmts.iter().find_map(|stmt| {
        blocks_of(stmt)
            .into_iter()
            .find_map(|block| statement_at(block, span))
    })
}

/// The blocks of statements that `stmt` holds directly.
fn blocks_of(stmt: &Stmt) -> Vec<&[Stmt]> {
    match &stmt.node {
        StmtKind::If {
            then_body,
            elif_clauses,
            else_body,
            ..
        } => {
            let mut blocks = vec![then_body.as_slice()];
            blocks.extend(elif_clauses.iter().map(|(_, body)| body.as_slice()));
            blocks.extend(else_body.iter().map(Vec::as_slice));
            blocks
        }
        StmtKind::Unless {
            body, else_body, ..
        } => {
            let mut blocks = vec![body.as_slice()];
            blocks.extend(else_body.iter().map(Vec::as_slice));
            blocks
        }
        StmtKind::While { body, .. }
        | StmtKind::Until { body, .. }
        | StmtKind::For { body, .. }
        | StmtKind::Repeat { body, .. } => vec![body.as_slice()],
        StmtKind::Match {
            arms, else_body, ..
        } => {
            let mut blocks: Vec<&[Stmt]> = arms.iter().map(|arm| arm.body.as_slice()).collect();
            blocks.extend(else_body.iter().map(Vec::as_slice));
            blocks
        }
        StmtKind::Try {
            body,
            catch_clause,
            finally_body,
        } => {
            let mut blocks = vec![body.as_slice()];
            blocks.extend(catch_clause.iter().map(|catch| catch.body.as_slice()));
            blocks.extend(finally_body.iter().map(Vec::as_slice));
            blocks
        }
        StmtKind::FnDef(def) => vec![def.body.as_slice()],
        StmtKind::ClassDef(def) => vec![def.body.as_slice()],
        _ => Vec::new(),
    }
}
