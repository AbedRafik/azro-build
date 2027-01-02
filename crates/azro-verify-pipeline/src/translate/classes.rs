//! The classes of a file (AZ-0158): the pre-scan of the native entry builds [`Classes`] from the
//! declarations of the top level before anything translates — the descriptor of each class, its
//! methods lifted as functions of the module ([`LiftedMethod`]) and the signature of each function
//! of the top level. It hands `Classes`, `LiftedMethod` and the methods of `Classes` to the
//! translation and to the crate; it reads no field of `Builder`.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};

use azro_ast::{
    AssignTarget, ClassDef, Expr, ExprKind, FnDef, Span, Stmt, StmtKind, TypeExpr, UnaryOp,
};
use azro_ir::{ClassDesc, ClassName, FnName, Param, Type, ValueId};

use super::{MEM_MANAGED, bindings_of, check_signature, defaults};

/// A method of a class of the file, lifted as a function of the module
/// (AZ-0158): `self` stays the first parameter of the definition and is the
/// first parameter of the function as a box of `dynamic` type, the rule the
/// lambdas received in AZ-0066.
#[derive(Debug, Clone)]
pub struct LiftedMethod {
    /// The class the method belongs to.
    pub class: String,
    /// The name of the method.
    pub method: String,
    /// The parameters of the function, `self.p` first.
    pub params: Vec<Param>,
    /// The definition, named as its function `@<class K>.m`.
    pub def: FnDef,
    /// The span of the definition in the file.
    pub span: Span,
}

/// The classes of a file (AZ-0158): the pre-scan of the native entry
/// ([`crate::translate_module_with_ownership`]) builds it from the
/// declarations of the top level before anything translates. A class the
/// scan refuses is absent here and its refusal is a diagnostic of the file; a
/// class declared inside a function or inside a block of the top level is no
/// class of the file, and the translation of the body refuses it by name.
#[derive(Debug, Default)]
pub struct Classes {
    /// The descriptor of each class, in source order: its shape, and its
    /// table of methods, which is the table of its base with the methods of
    /// the class replacing those of the same name.
    pub descriptors: Vec<ClassDesc>,
    /// The methods of the classes, in source order.
    pub methods: Vec<LiftedMethod>,
    /// The span of every declaration of the top level, admitted or refused.
    pub declared: Vec<Span>,
    /// The signature of each function of the top level whose parameters
    /// [`check_signature`] admits (AZ-0167): what a call binds its arguments
    /// by, the keyword arguments by name and a missing argument to its
    /// default.
    signatures: BTreeMap<String, defaults::Signature>,
    /// The functions of the file annotated `-> str`: their call is typed `str`
    /// where the result of the callee is not known (AZ-0191).
    pub(super) string_results: BTreeSet<String>,
    /// The functions of the file annotated `-> list` (AZ-0320): the result of
    /// a call of one of them is a list the translation knows, as the result
    /// of a callee annotated `-> dict` is a dict it knows. Kept by the scan,
    /// which every translation of the file receives; the native entry fills
    /// no table of its own for it.
    pub(super) list_callees: BTreeSet<String>,
    /// The fields each class states to hold an `int` (AZ-0366): a field every
    /// assignment of which through `self.f = ...` in the methods of the
    /// table of the class is an `int` literal, and whose statement no
    /// subclass of the file withdraws ([`Classes::admit`]). Such a field is
    /// read as an `int`; any other is a box the translation does not prove.
    int_fields: BTreeMap<String, BTreeSet<String>>,
    /// The signature of each lambda of the file, by the name of its lifted
    /// function, which the translation that creates the lambda registers
    /// when it translates: the module body translates before the functions in
    /// each pass, so a function finds there the lambdas a module-level
    /// binding holds.
    lambdas: RefCell<BTreeMap<String, defaults::Signature>>,
    /// The function whose value every `return` of a function of the top level
    /// gives (AZ-0357; the decision (B-71)): a function whose every `return`
    /// is one lambda or one named function of the file publishes that
    /// function as the signature of its result. The translation of the
    /// function registers it at its end ([`Classes::note_result`]), as the
    /// translation that lifts a lambda registers its signature, and removes
    /// it when the function publishes none. A call of the function then
    /// names the function its result holds (`Builder::call`).
    result_functions: RefCell<BTreeMap<String, String>>,
}

impl Classes {
    /// The classes of the declarations of the top level of `module`, and the
    /// refusal of each class the scan does not admit with its span: a base
    /// that is no class of the file declared before it, a statement of the
    /// body that is neither a method nor `pass`, a method whose first
    /// parameter is not `self`, a method under `mem explicit`, and what
    /// [`check_signature`] refuses in the parameters of a method. The scan
    /// also keeps the signature of each function of the top level, and the
    /// names of those annotated `-> str` and of those annotated `-> list`.
    pub fn scan(module: &azro_ast::Module) -> (Self, Vec<(String, Span)>) {
        let mut classes = Classes::default();
        let mut refusals = Vec::new();
        for (index, stmt) in module.stmts.iter().enumerate() {
            match &stmt.node {
                StmtKind::ClassDef(class) => {
                    classes.declared.push(stmt.span);
                    if let Err(refusal) = classes.admit(class, stmt.span) {
                        refusals.push(refusal);
                    }
                }
                StmtKind::FnDef(def) => {
                    // A definition written after a binding of its name (AZ-0192,
                    // the decision (548)): the binding shadows the function from
                    // the binding on. The retired interpreter rebound the scope
                    // at the definition and the translation reads the binding,
                    // so the two would disagree: refused by name, at the
                    // definition, by the bindings the top level made before it
                    // in the text (not by the functions the scan records, which
                    // stay callable before their text).
                    if bindings_of(&module.stmts[..index])
                        .iter()
                        .any(|(name, _)| *name == def.name)
                    {
                        refusals.push((
                            format!(
                                "the function `{}` is defined after a binding of `{}` at the top level of the file: \
                                 the binding shadows the function from the binding on; declare the function \
                                 under another name, or bind the name after its definition",
                                def.name, def.name
                            ),
                            stmt.span,
                        ));
                    }
                    // The annotation `-> list` is read as `-> dict` is read by
                    // the native entry (AZ-0320): a caller of the file knows
                    // the collection the function declares, as an importer
                    // of the unit does (AZ-0314).
                    if matches!(&def.return_ty, Some(TypeExpr::Name(kind)) if kind == "list") {
                        classes.list_callees.insert(def.name.clone());
                    }
                    if let Ok(params) = check_signature(def, stmt.span) {
                        classes.signatures.insert(
                            def.name.clone(),
                            defaults::Signature::new(
                                &def.params,
                                params.iter().map(|param| param.ty.clone()),
                                Vec::new(),
                            ),
                        );
                        if matches!(&def.return_ty, Some(TypeExpr::Name(kind)) if kind == "str") {
                            classes.string_results.insert(def.name.clone());
                        }
                    }
                }
                _ => {}
            }
        }
        (classes, refusals)
    }

    /// The signature of the function `function` of the top level.
    pub(super) fn signature(&self, function: &str) -> Option<&defaults::Signature> {
        self.signatures.get(function)
    }

    /// The signature of the method lifted as the function `function`, or of
    /// the constructor of the class `class`.
    pub(super) fn method_signature(&self, function: &FnName) -> Option<defaults::Signature> {
        let method = self
            .methods
            .iter()
            .find(|method| method.def.name.as_str() == function.as_str())?;
        Some(defaults::Signature::new(
            &method.def.params,
            method.params.iter().map(|param| param.ty.clone()),
            Vec::new(),
        ))
    }

    /// The signature of the lambda lifted as the function `lambda`, which the
    /// translation that creates it registered ([`Self::note_lambda`]).
    pub(super) fn lambda(&self, lambda: &str) -> Option<defaults::Signature> {
        self.lambdas.borrow().get(lambda).cloned()
    }

    /// Registers the signature of the lambda `lambda`, a function of the
    /// module named by the position of its arrow.
    pub(super) fn note_lambda(&self, lambda: &str, signature: defaults::Signature) {
        self.lambdas
            .borrow_mut()
            .insert(lambda.to_owned(), signature);
    }

    /// The function whose value every `return` of the function `function` of
    /// the top level gives, when it publishes one ([`Self::note_result`]).
    pub(super) fn result_function(&self, function: &str) -> Option<String> {
        self.result_functions.borrow().get(function).cloned()
    }

    /// Registers the function `result` whose value every `return` of the
    /// function `function` of the top level gives, or that the function
    /// publishes none (`None`), as its translation states it
    /// ([`returned_function`]).
    pub(super) fn note_result(&self, function: &str, result: Option<String>) {
        let mut functions = self.result_functions.borrow_mut();
        match result {
            Some(result) => {
                functions.insert(function.to_owned(), result);
            }
            None => {
                functions.remove(function);
            }
        }
    }

    /// The descriptor of the class `name`, when the scan admitted it.
    pub fn class(&self, name: &str) -> Option<&ClassDesc> {
        self.descriptors
            .iter()
            .find(|class| class.name.as_str() == name)
    }

    /// The function of the method `name` of the class `class` or of one of
    /// its bases: the flat table of the class names it.
    pub fn method(&self, class: &str, name: &str) -> Option<&FnName> {
        self.class(class)?
            .methods
            .iter()
            .find(|(method, _)| method == name)
            .map(|(_, function)| function)
    }

    /// Whether `field` is in the shape of the class `class`: a method of the
    /// class or of one of its bases assigns it through `self`.
    pub fn holds(&self, class: &str, field: &str) -> bool {
        self.class(class)
            .is_some_and(|class| class.fields.iter().any(|f| f == field))
    }

    /// Whether the class `class` states that its field `field` holds an
    /// `int` (AZ-0366): a read of the field is an `int`.
    pub fn states_int(&self, class: &str, field: &str) -> bool {
        self.int_fields
            .get(class)
            .is_some_and(|fields| fields.contains(field))
    }

    /// The class whose method is lifted as the function `function`.
    pub(super) fn method_class(&self, function: &str) -> Option<&ClassDesc> {
        self.methods
            .iter()
            .find(|method| method.def.name == function)
            .and_then(|method| self.class(&method.class))
    }

    /// Whether a class is declared at `span` of the top level of the file.
    pub fn declares_at(&self, span: Span) -> bool {
        self.declared.contains(&span)
    }

    /// Admits the class declared at `span`: its base is a class admitted
    /// before it, its body holds methods and `pass` alone, and each method
    /// has `self` first. The table of its methods starts as the one of its
    /// base, and the method of the class replaces that of the base of the
    /// same name; its shape starts as the shape of its base.
    fn admit(&mut self, class: &ClassDef, span: Span) -> Result<(), (String, Span)> {
        if self.class(&class.name).is_some() {
            return Err((
                format!("a class `{}`, declared twice in the file", class.name),
                span,
            ));
        }
        let mut methods: Vec<(String, FnName)> = Vec::new();
        let mut shape: Vec<String> = Vec::new();
        if let Some(base) = &class.base {
            let Some(base) = self.class(base) else {
                return Err((
                    format!("a base class `{base}`, which is not a class of the file"),
                    span,
                ));
            };
            methods = base.methods.clone();
            shape = base.fields.clone();
        }
        let mut own: BTreeSet<String> = BTreeSet::new();
        for stmt in &class.body {
            match &stmt.node {
                StmtKind::Pass => {}
                StmtKind::FnDef(def) => {
                    self.admit_method(class, def, stmt.span, &mut own, &mut methods, &mut shape)?;
                }
                _ => {
                    return Err((
                        "a statement of the body of a class other than a method definition or \
                         `pass`: a class attribute waits for a later slice"
                            .to_owned(),
                        stmt.span,
                    ));
                }
            }
        }
        // The fields the class states to hold an `int` (AZ-0366): those its
        // table assigns an `int` literal and nothing else. A field the table
        // assigns another value withdraws the statement of every base of the
        // class: a method of a base runs on the instances of its subclasses.
        let (stated, unstated) = stated_fields(&methods, &self.methods);
        let mut base = class.base.as_deref().map(str::to_owned);
        while let Some(name) = base {
            if let Some(fields) = self.int_fields.get_mut(&name) {
                fields.retain(|field| !unstated.contains(field));
            }
            base = self
                .class(&name)
                .and_then(|class| class.base.as_ref())
                .map(|base| base.as_str().to_owned());
        }
        self.int_fields.insert(class.name.clone(), stated);
        self.descriptors.push(ClassDesc {
            name: ClassName::from(class.name.as_str()),
            base: class.base.as_deref().map(ClassName::from),
            fields: shape,
            methods,
        });
        Ok(())
    }

    /// Admits the method `def` of `class`: its first parameter is `self`, and
    /// its other parameters and its result are those [`check_signature`]
    /// admits. The names it assigns through `self` join the shape.
    fn admit_method(
        &mut self,
        class: &ClassDef,
        def: &FnDef,
        span: Span,
        own: &mut BTreeSet<String>,
        methods: &mut Vec<(String, FnName)>,
        shape: &mut Vec<String>,
    ) -> Result<(), (String, Span)> {
        let Some(first) = def.params.first() else {
            return Err((
                format!(
                    "the method `{}` of the class `{}`, which has no parameter: its first \
                     parameter is `self`",
                    def.name, class.name
                ),
                span,
            ));
        };
        if first.name != "self" {
            return Err((
                format!(
                    "the method `{}` of the class `{}`, whose first parameter is not `self`: a \
                     static method waits for a later slice",
                    def.name, class.name
                ),
                span,
            ));
        }
        if def.is_async {
            return Err(("an `async` function".to_owned(), span));
        }
        if def.mem_explicit.is_some() {
            return Err((
                format!(
                    "the method `{}` of a class under `mem explicit`: the method receives an \
                     instance as `self`, a managed object on the managed heap, and a `mem \
                     explicit` function creates no managed object, so that its call path does \
                     no work of the collector ({MEM_MANAGED})",
                    def.name
                ),
                span,
            ));
        }
        if !def.contracts.is_empty() {
            return Err((
                "a contract clause without the directive `@verify` (E-VFY-DIRECTIVE)".to_owned(),
                span,
            ));
        }
        if !own.insert(def.name.clone()) {
            return Err((
                format!(
                    "the method `{}` of the class `{}`, declared twice",
                    def.name, class.name
                ),
                span,
            ));
        }
        // The parameters after `self` are those of a function of the file.
        let mut reduced = def.clone();
        reduced.params.remove(0);
        let mut params = vec![Param {
            name: ValueId::new("self.p".to_owned()),
            ty: Type::Dynamic,
        }];
        params
            .extend(check_signature(&reduced, span).map_err(|outside| (outside.construct, span))?);
        // The constructor receives its arguments as boxes and stores them
        // into fields, which hold boxes: a parameter of `__init__` without
        // annotation is a box of any kind (TYPES-23), as a lambda's is. The
        // arguments of `instance.new` reach it at run time, where no call
        // site compares them to the signature, so `Point(1, 2)` and
        // `Dog("Rex")` both store what they receive.
        if def.name == "__init__" {
            for (param, declared) in params.iter_mut().skip(1).zip(&reduced.params) {
                if declared.ty.is_none() && param.ty == Type::Int {
                    param.ty = Type::Dynamic;
                }
            }
        }
        through_self(&def.body, &mut |field, _| {
            if !shape.iter().any(|name| name == field) {
                shape.push(field.to_owned());
            }
        });
        let function = FnName::new(format!("<class {}>.{}", class.name, def.name));
        methods.retain(|(name, _)| name != &def.name);
        methods.push((def.name.clone(), function.clone()));
        let method = def.name.clone();
        let def = FnDef {
            name: function.as_str().to_owned(),
            ..def.clone()
        };
        self.methods.push(LiftedMethod {
            class: class.name.clone(),
            method,
            params,
            def,
            span,
        });
        Ok(())
    }
}

/// The function whose value every `return` of a body gives, when the body
/// publishes one (AZ-0357; the decision (B-71)). `named` holds, for each
/// `return` with a value in the order of the walk, the function its
/// expression names ([`Builder::return_value`]): the function a lambda is
/// lifted into, or a function of the file a name resolves to; `None` for a
/// `return` that is a call, a parameter, a local, a value read from a
/// module-level binding or any other expression, and for one whose type is
/// open. `None` when a `return` gives no value, when the body can end
/// without one, or when the `return`s do not name the same function: a call
/// through the result of the function then keeps `dyn.call`.
pub(super) fn returned_function(
    named: &[Option<String>],
    returned_none: bool,
    falls_off: bool,
) -> Option<String> {
    if returned_none || falls_off {
        return None;
    }
    let [first, rest @ ..] = named else {
        return None;
    };
    let function = first.as_deref()?;
    rest.iter()
        .all(|other| other.as_deref() == Some(function))
        .then(|| function.to_owned())
}

/// The fields the table `methods` states to hold an `int`, and those it
/// assigns a value that is not an `int` literal (AZ-0366): every
/// assignment through `self.f = ...` in the body of each method of the
/// table counts, in source order.
fn stated_fields(
    methods: &[(String, FnName)],
    lifted: &[LiftedMethod],
) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut stated = BTreeSet::new();
    let mut unstated = BTreeSet::new();
    for (_, function) in methods {
        let Some(body) = lifted
            .iter()
            .find(|method| method.def.name.as_str() == function.as_str())
            .map(|method| &method.def.body)
        else {
            continue;
        };
        through_self(body, &mut |field, value| {
            if int_literal(value) {
                if !unstated.contains(field) {
                    stated.insert(field.to_owned());
                }
            } else {
                stated.remove(field);
                unstated.insert(field.to_owned());
            }
        });
    }
    (stated, unstated)
}

/// Whether `expr` is an `int` literal, or the negation of one.
fn int_literal(expr: &Expr) -> bool {
    match &expr.node {
        ExprKind::Int(_) => true,
        ExprKind::UnaryOp {
            op: UnaryOp::Neg,
            operand,
        } => matches!(operand.node, ExprKind::Int(_)),
        _ => false,
    }
}

/// The names assigned through `self.f = ...` in `stmts`, each once, in source
/// order: what the methods of a class assign through `self` is the shape of
/// the class (AZ-0158). The bodies of the conditionals and of the loops are
/// walked; a nested function definition is refused by its own translation.
/// `visit` receives each field with the value assigned to it (AZ-0366).
fn through_self(stmts: &[Stmt], visit: &mut impl FnMut(&str, &Expr)) {
    for stmt in stmts {
        match &stmt.node {
            StmtKind::Assign {
                target: AssignTarget::Attr { object, field },
                value,
                ..
            } if matches!(&object.node, ExprKind::Name(name) if name == "self") => {
                visit(field, value);
            }
            StmtKind::If {
                then_body,
                elif_clauses,
                else_body,
                ..
            } => {
                through_self(then_body, visit);
                for (_, body) in elif_clauses {
                    through_self(body, visit);
                }
                if let Some(body) = else_body {
                    through_self(body, visit);
                }
            }
            StmtKind::Unless {
                body, else_body, ..
            } => {
                through_self(body, visit);
                if let Some(body) = else_body {
                    through_self(body, visit);
                }
            }
            // The arms and the `else` of a `match` (AZ-0169) are walked as
            // the arms of an `if` are.
            StmtKind::Match {
                arms, else_body, ..
            } => {
                for arm in arms {
                    through_self(&arm.body, visit);
                }
                if let Some(body) = else_body {
                    through_self(body, visit);
                }
            }
            StmtKind::While { body, .. }
            | StmtKind::Until { body, .. }
            | StmtKind::For { body, .. }
            | StmtKind::Repeat { body, .. } => through_self(body, visit),
            StmtKind::Try {
                body,
                catch_clause,
                finally_body,
            } => {
                through_self(body, visit);
                if let Some(catch) = catch_clause {
                    through_self(&catch.body, visit);
                }
                if let Some(body) = finally_body {
                    through_self(body, visit);
                }
            }
            _ => {}
        }
    }
}
