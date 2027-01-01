//! A function defined inside a function (AZ-0168, the decision (529)).
//!
//! `fn inner(..)` written in the body of an ordinary function lifts into a
//! function of the module, `@<fn inner L:C>`, built as a lambda is
//! ([`Builder::lambda`]): a parameter or a local of the enclosing function
//! that its body reads is captured by value where the definition stands,
//! through the environment a `fn.closure` builds; a nested function that
//! reads nothing of the enclosing function is `fn.ref` of its lifted
//! function, as a lambda without captures is. The enclosing function binds
//! the name to that value, so a call of the name is a call through a value,
//! as a lambda's is, and the name can be returned, passed and stored.
//!
//! The scopes. A name the body binds is a local of the nested function, never
//! a capture: the retired interpreter defines it in the scope of the call
//! (`assign_target`: a new binding that shadows the enclosing name, never
//! `nonlocal`). A read of such a name before its binding is refused where it
//! stands, as a name the function does not bind. An augmented assignment to a
//! local of the enclosing function is refused the same way: the interpreter
//! writes it through the scopes to the enclosing function, and a value
//! received by value cannot carry the write. A name the body reads and never
//! binds keeps the value it held at the definition; a change of the name in
//! the enclosing function afterwards is not seen, as for a lambda.
//!
//! The recursion follows the rule of a lambda, which refuses it: the name of
//! the nested function is bound in the enclosing function after its
//! definition, so the body reading its own name would read, as a lambda
//! does, the binding the definition meets — a local of the enclosing function
//! from before, a function of the file, a module-level binding — and never
//! the nested function itself, which the interpreter reaches through its
//! live scope. A nested function that reads its own name is refused by name:
//! a recursion waits for a self-reference in the environment.
//!
//! Refused by name, at the position: the definition inside a `mem explicit`
//! function (E-MEM-MANAGED); a nested function declared `async`, under
//! `mem explicit`, or carrying a contract clause without the directive; what
//! [`check_signature`] refuses; a definition that shadows a parameter of the
//! enclosing function, or that reads its own name; a definition inside the
//! lifted body or the `finally` of a `try` ([`Builder::try_statement`]),
//! which would bind the name in that lifted function alone.

use std::collections::BTreeSet;

use azro_ast::{FnDef, Span, Stmt, StmtKind};
use azro_ir::{FnName, Op, Param, Type, ValueId};

use super::{
    Builder, Script, bindings_of, check_signature, translate_in, uses_of, uses_of_expression,
};
use crate::Outside;

/// The refusal of a function definition inside the lifted body of a `try`.
pub(super) const IN_TRY_BODY: &str = "a nested function definition inside the body of a `try`: the body is \
                                     lifted into a function of its own, which would bind the name in that \
                                     function alone; a function definition inside a `try` is outside this \
                                     slice";

/// The refusal of a function definition inside the body of a `finally`.
pub(super) const IN_FINALLY: &str = "a nested function definition inside the body of a `finally`: the \
                                    `finally` runs on the two paths of its `try`, so the definition would \
                                    run on both; a function definition inside a `finally` is outside this \
                                    slice";

/// The span of the first function definition of `list`: the statement
/// itself, or one at any depth of the blocks of its statements (the arms of
/// an `if` or an `unless`, the body of a loop, the three blocks of a `try`).
/// The body of a function or of a class is not walked: its definitions
/// belong to it.
pub(super) fn definition_in(list: &[Stmt]) -> Option<Span> {
    list.iter().find_map(|stmt| match &stmt.node {
        StmtKind::FnDef(_) => Some(stmt.span),
        StmtKind::If {
            then_body,
            elif_clauses,
            else_body,
            ..
        } => definition_in(then_body)
            .or_else(|| {
                elif_clauses
                    .iter()
                    .find_map(|(_, body)| definition_in(body))
            })
            .or_else(|| else_body.as_deref().and_then(definition_in)),
        StmtKind::Unless {
            body, else_body, ..
        } => definition_in(body).or_else(|| else_body.as_deref().and_then(definition_in)),
        StmtKind::While { body, .. }
        | StmtKind::Until { body, .. }
        | StmtKind::Repeat { body, .. }
        | StmtKind::For { body, .. } => definition_in(body),
        StmtKind::Match {
            arms, else_body, ..
        } => arms
            .iter()
            .find_map(|arm| definition_in(&arm.body))
            .or_else(|| else_body.as_deref().and_then(definition_in)),
        StmtKind::Try {
            body,
            catch_clause,
            finally_body,
        } => definition_in(body)
            .or_else(|| {
                catch_clause
                    .as_ref()
                    .and_then(|catch| definition_in(&catch.body))
            })
            .or_else(|| finally_body.as_deref().and_then(definition_in)),
        _ => None,
    })
}

impl<'a> Builder<'a> {
    /// The statement `fn name(..) ..` defined in the body of an ordinary
    /// function: the definition lifts into a function of the module, its
    /// environment when the body captures preceding its parameters, and the
    /// enclosing function binds `name` to the value of the definition.
    pub(super) fn nested_function(
        &mut self,
        def: &FnDef,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        if self.explicit {
            return Err(Outside::new(
                &format!(
                    "a nested function inside a `mem explicit` function, which holds owners and \
                     references alone: the value of the nested function is a function whose call may put \
                     a managed object on the call path ({})",
                    super::MEM_MANAGED
                ),
                span,
            ));
        }
        if def.is_async {
            return Err(Outside::new("a nested function declared `async`", span));
        }
        if def.mem_explicit.is_some() {
            return Err(Outside::new(
                "a nested function under the `mem explicit` modifier: the ownership analysis of the \
                 explicit domain runs on the functions of the file alone, so a nested function under the \
                 modifier waits for a later slice",
                span,
            ));
        }
        if !def.contracts.is_empty() {
            return Err(Outside::new(
                "a contract clause without the directive `@verify` (the error E-VFY-DIRECTIVE)",
                span,
            ));
        }
        // The signature of a function of the file: an annotation among `int`,
        // `str`, `list` and `dict` or none (a parameter with a default value
        // binds the calls as a function of the file does, AZ-0167), and a
        // result `int`, `list`, `dict` or absent.
        let params: Vec<Param> = check_signature(def, span)?;
        if self.is_parameter(&def.name) {
            return Err(Outside::new(
                &format!(
                    "a nested function `{}` that shadows the parameter `{}`",
                    def.name, def.name
                ),
                span,
            ));
        }
        // The capture, as a lambda's (AZ-0066, slice 2): a name the body reads
        // that is a parameter or a local of the enclosing function, read where
        // the definition stands. A parameter of the nested function and a
        // name its body binds are its own: never a capture. A name the
        // enclosing function does not bind is left to the lifted function: a
        // module-level binding is loaded there, a function of the file
        // resolves to its value, anything else is refused there by name.
        let own: BTreeSet<&str> = def.params.iter().map(|param| param.name.as_str()).collect();
        let bound: BTreeSet<String> = bindings_of(&def.body)
            .into_iter()
            .map(|(name, _)| name)
            .collect();
        let (mut read, _) = uses_of(&def.body);
        // The names the defaults read are captured too (AZ-0167): the helper
        // of a default takes them as parameters.
        for default in def.params.iter().filter_map(|param| param.default.as_ref()) {
            read.extend(uses_of_expression(default).0);
        }
        // A parameter or a local of the nested function carrying its own name
        // shadows it; any other read of the name in the body reads what the
        // definition meets, never the nested function.
        if read.contains(&def.name)
            && !own.contains(def.name.as_str())
            && !bound.contains(&def.name)
        {
            return Err(Outside::new(
                &format!(
                    "a nested function `{}` that reads its own name: its name is bound in the enclosing \
                     function after its definition, and the nested function receives the locals of the \
                     enclosing function by value there; a recursion of a nested function is outside this \
                     slice",
                    def.name
                ),
                span,
            ));
        }
        let mut captured: Vec<(String, ValueId)> = Vec::new();
        for name in &read {
            if own.contains(name.as_str()) || bound.contains(name) {
                continue;
            }
            if let Some(value) = self.env.get(name) {
                captured.push((name.clone(), value.clone()));
            }
        }
        // The nested function may run any number of times after its
        // definition, and its body may give a captured list to a call that
        // changes its elements: the elements of a captured list are no
        // longer known to the enclosing function ([`Self::value_given_away`]).
        for (_, value) in &captured {
            self.value_given_away(value);
        }
        let captured_values: Vec<ValueId> = captured
            .iter()
            .map(|(_, value)| {
                let ty = self.type_of(value);
                // A box (a `function` value is one) is captured as it is; a
                // scalar takes its box.
                if matches!(ty, Type::Dynamic | Type::Union(_) | Type::Function) {
                    value.clone()
                } else {
                    self.boxed(value, span)
                }
            })
            .collect();
        let capture_types: Vec<(String, Type)> = captured
            .iter()
            .map(|(name, value)| (name.clone(), self.type_of(value)))
            .collect();
        let at = self.lines.loc(span.start);
        let name = format!("<fn {} {}:{}>", def.name, at.line, at.column);
        // The signature of the nested function (AZ-0167), as a lambda's: a
        // call through its value binds its arguments by it; the captures are
        // those a default may read.
        let signature = super::defaults::Signature::new(
            &def.params,
            params.iter().map(|param| param.ty.clone()),
            capture_types.clone(),
        );
        if let Some(classes) = self.classes {
            classes.note_lambda(&name, signature);
        }
        let lifted = FnDef {
            name: name.clone(),
            params: def.params.clone(),
            return_ty: def.return_ty.clone(),
            body: def.body.clone(),
            mem_explicit: None,
            is_async: false,
            contracts: Vec::new(),
        };
        // The environment precedes the parameters of the lifted function
        // when it captures; a nested function without captures keeps the
        // form of a lambda without captures.
        let environment = (!captured.is_empty()).then(|| {
            let env = Param {
                name: ValueId::new(format!("{name}.env")),
                ty: Type::Function,
            };
            (env, capture_types)
        });
        // The body reads the functions of the file, its imports, its
        // module-level bindings and its classes as the enclosing function
        // does, and a call of a function of the file inside it gives a list
        // to no parameter annotated `dict`, as anywhere else.
        let callees = self.callees.clone();
        let translated = translate_in(
            &lifted,
            span,
            params,
            &callees,
            self.results,
            self.provisional,
            self.lines,
            false,
            &self.dict_callees,
            &self.dict_params,
            self.imports,
            self.units,
            self.module_bindings,
            environment,
            self.classes,
        )
        .map_err(|refusal| match refusal {
            super::Refusal::Outside(outside) => outside,
            super::Refusal::Ownership(_) => {
                unreachable!("a nested function is never under the modifier")
            }
        })?;
        self.lambdas.extend(translated.lambdas);
        self.declarations.extend(translated.declarations);
        self.lambdas.push(translated.function);
        let op = if captured.is_empty() {
            Op::FnRef {
                callee: FnName::new(name.clone()),
            }
        } else {
            Op::FnClosure {
                callee: FnName::new(name.clone()),
                captured: captured_values,
            }
        };
        let value = self.compute_typed("f", op, Type::Function, span);
        // The value holds that one function: a call through it binds its
        // arguments by the signature (AZ-0167).
        self.function_of.insert(value.clone(), name);
        self.env.insert(def.name.clone(), value);
        script.local(&def.name, self.lines.position(span.start));
        Ok(())
    }
}
