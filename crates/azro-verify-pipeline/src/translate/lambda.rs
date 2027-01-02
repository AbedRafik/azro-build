//! A lambda (AZ-0066), lifted into a function of the module named by the position of its arrow
//! (`lambda`), and the binding of the names it captures to the environment the lifted function
//! receives (`bind_captures`). A nested function is built as a lambda is (`nested_function`).
//! It hands these methods to the translation; it reads the types, the lambdas, the lifted
//! functions and the classes of `Builder`.

use std::collections::{BTreeSet, HashMap};

use azro_ast::{Expr, FnDef, Param as AstParam, Span, Spanned, StmtKind};
use azro_ir::{FnName, Op, Param, Type, ValueId};

use super::{
    Builder, MEM_MANAGED, Outside, Refusal, Script, defaults, lambda_parameter, lifted,
    translate_in, uses_of_expression,
};

impl<'a> Builder<'a> {
    /// Binds every name a lifted lambda captures (AZ-0066, slice 2) to a
    /// read of its environment, the first parameter `env` of the lifted
    /// function: `%n = closure.get %env, i` for the captured value `i`, in
    /// the order the `fn.closure` lists them. The environment holds boxes; a
    /// name the enclosing function typed as a scalar is read back as that
    /// scalar through an `unbox`, whose check the box of the arrow always
    /// passes; a box (a list, a built string) is bound as the box read; a
    /// captured value whose type at its capture is `function` is read back
    /// as `function` (AZ-0185, the decision (540)): the box is a function
    /// box, so a call of the name is a `dyn.call` of it, as the call of a
    /// function value held by a local is. The verifier ties `dynamic` and
    /// `function` to the read and no other type (R1).
    pub(super) fn bind_captures(&mut self, env: &Param, captures: &[(String, Type)], span: Span) {
        self.types.insert(env.name.clone(), Type::Function);
        for (index, (name, ty)) in captures.iter().enumerate() {
            let read = self.compute_typed(
                "n",
                Op::ClosureGet {
                    env: env.name.clone(),
                    index: index as u32,
                },
                if *ty == Type::Function {
                    Type::Function
                } else {
                    Type::Dynamic
                },
                span,
            );
            let value = match ty {
                Type::Int | Type::Float | Type::Bool => {
                    let scalar = self.fresh_value("c");
                    self.types.insert(scalar.clone(), ty.clone());
                    self.emit(
                        Some(scalar.clone()),
                        Some(ty.clone()),
                        Op::Unbox { operand: read },
                        span,
                    );
                    scalar
                }
                _ => read,
            };
            // A `str` the lambda captures is read as the string box the
            // environment holds: a string for `len` and an index (AZ-0200).
            if *ty == Type::Str {
                self.note_captured_string(value.clone());
            }
            self.env.insert(name.clone(), value);
        }
    }
    /// A lambda (AZ-0066, slice 1), lifted into a function of the module
    /// named by the position of its arrow: its parameters are those of the
    /// lambda, and its body is the return of the expression. The value of the
    /// lambda is `fn.ref` of that function. A lambda that reads a parameter or
    /// a local of the enclosing function captures it: refused by name, since a
    /// function of the module receives `ctx` and its parameters only (T23;
    /// RUNTIME_ABI 4.4: `env` is zero). A parameter with a default value is
    /// admitted (AZ-0167): the default is evaluated by its helper
    /// (`translate/defaults.rs`), which takes as parameters the names of
    /// the enclosing function the default reads, as a capture of the lambda.
    ///
    /// A lambda written in a `finally` is translated on both paths of the
    /// `try` of the `finally` and lifted once: the path after the first
    /// builds its closure of the function the first lifted
    /// ([`Self::lift_once`], AZ-0182); when the two paths do not give its
    /// captures the same names of the same types, the lambda is refused by
    /// name at its position.
    ///
    /// The type of a parameter (AZ-0066, TYPES-23; the decision (395)):
    /// a parameter without annotation is `dynamic`, a box of any
    /// kind — the lifted function receives the box its call gives it, and the
    /// body translates each use of the parameter as it translates a value of
    /// unstated kind (an arithmetic operation unboxes it through R16, an
    /// index goes to the service by the kind of the box, a return gives the
    /// box as it is), so a predicate such as `x => x` filters a list of mixed
    /// kinds; a parameter without annotation that the body calls is a
    /// `function` value (`f => f(1)`), as for a named function. A parameter
    /// with an annotation has the type of its annotation
    /// when that names a kind the translation admits ([`lambda_parameter`]);
    /// another annotation is refused by name. A parameter without annotation
    /// of a named function stays `int` (D0025, [`check_signature`]).
    pub(super) fn lambda(
        &mut self,
        params: &[AstParam],
        body: &Expr,
        span: Span,
        _script: &mut Script,
    ) -> Result<ValueId, Outside> {
        if self.explicit {
            return Err(Outside::new(
                &format!(
                    "a lambda inside a `mem explicit` function, which holds owners and references \
                     alone: the value of the lambda is a function whose call may put a managed \
                     object on the call path ({MEM_MANAGED})"
                ),
                span,
            ));
        }
        for param in params {
            if let Some(ty) = &param.ty
                && lambda_parameter(ty).is_none()
            {
                return Err(Outside::new(
                    &format!(
                        "a lambda whose parameter `{}` is annotated with a type other than `int`, \
                         `float`, `bool`, `str`, `list`, `dict` and `function`",
                        param.name
                    ),
                    span,
                ));
            }
        }
        // The capture (AZ-0066, slice 2): a name the body reads that is not a
        // parameter of the lambda and is a parameter or a local of the
        // enclosing function is captured by value, read where the arrow
        // stands. An owner or a reference of the explicit domain is refused
        // by name. A name the enclosing function does not bind is left to
        // the lifted function: a function of the file resolves to its value,
        // anything else is refused there by name. In the module body no name
        // is captured: a module-level binding the body reads (AZ-0344; the
        // decision (B-52)) is left to the lifted function, which reads the
        // slot of the binding at its call through `module_bindings`, as a
        // lambda inside a function does (T23), so a rebinding of the module
        // body after the creation of the lambda is seen.
        let own: BTreeSet<&str> = params.iter().map(|param| param.name.as_str()).collect();
        let (mut read, called) = uses_of_expression(body);
        // The names the defaults read are captured too (AZ-0167): the helper
        // of a default takes them as parameters. In the module body they are
        // module-level bindings, which a helper reads through its slot, as a
        // read in the body of the lambda does (the decision (B-57)): the
        // helper is translated with the bindings the body reads, and the pass
        // that settles them leaves a call that needs it out of the body it
        // translates, instead of refusing the body
        // (`crate::module_binding_types`).
        if !self.module_body {
            for default in params.iter().filter_map(|param| param.default.as_ref()) {
                read.extend(uses_of_expression(default).0);
            }
        }
        let mut captured: Vec<(String, ValueId)> = Vec::new();
        for name in &read {
            if own.contains(name.as_str()) {
                continue;
            }
            let Some(value) = self.env.get(name) else {
                continue;
            };
            if self.module_body {
                continue;
            }
            if self.is_explicit_local(name) || self.type_of(value).is_explicit() {
                return Err(Outside::new(
                    &format!(
                        "a lambda that captures `{name}`, an owner or a reference of the explicit \
                         memory domain: a value of that domain does not enter the environment of \
                         a closure"
                    ),
                    span,
                ));
            }
            captured.push((name.clone(), value.clone()));
        }
        // The lambda may run any number of times after its creation, and its
        // body may give a captured list to a call that changes its elements
        // (`x => f(ys)`): the elements of a captured list are no longer known
        // to the enclosing function ([`Self::value_given_away`]).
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
        let capture_names: Vec<String> = captured.iter().map(|(name, _)| name).cloned().collect();
        let capture_types: Vec<(String, Type)> = captured
            .iter()
            .map(|(name, value)| (name.clone(), self.type_of(value)))
            .collect();
        let at = self.lines.loc(span.start);
        let name = format!("<lambda {}:{}>", at.line, at.column);
        // The lambda is lifted once: a lambda written in a `finally` is
        // translated on both paths of the `try` of the `finally`, and the
        // path after the first builds its closure of the function the first
        // lifted when it gives it the same names of the same types (AZ-0182;
        // [`Builder::lift_once`]).
        let lift = self
            .lift_once(lifted::Construct::Lambda, &name, &capture_types)
            .map_err(|refusal| Outside::new(&refusal, span))?;
        if lift {
            let def = FnDef {
                name: name.clone(),
                params: params.to_vec(),
                return_ty: None,
                body: vec![Spanned::new(StmtKind::Return(Some(body.clone())), span)],
                mem_explicit: None,
                is_async: false,
                contracts: Vec::new(),
            };
            // A parameter without annotation is a box of any kind (TYPES-23), or
            // a `function` value when the body calls it, as a parameter of a named
            // function the body calls is (check_signature); a parameter with an
            // annotation has the type of its annotation, which the loop above
            // proved admitted.
            let ir_params: Vec<Param> = params
                .iter()
                .map(|param| Param {
                    name: ValueId::new(format!("{}.p", param.name)),
                    ty: param.ty.as_ref().and_then(lambda_parameter).unwrap_or(
                        if called.contains(&param.name) {
                            Type::Function
                        } else {
                            Type::Dynamic
                        },
                    ),
                })
                .collect();
            // The signature of the lambda (AZ-0167): a call through its value binds
            // its arguments by it; the captures are those a default may read. The
            // path that lifts registers it; a path that follows builds the closure
            // of the same function.
            let signature = defaults::Signature::new(
                params,
                ir_params.iter().map(|param| param.ty.clone()),
                capture_types.clone(),
            );
            if let Some(classes) = self.classes {
                classes.note_lambda(&name, signature);
            }
            // The environment precedes the parameters of the lambda when it
            // captures; a lambda without captures keeps the form of slice 1.
            let environment = (!capture_names.is_empty()).then(|| {
                let env = Param {
                    name: ValueId::new(format!("{name}.env")),
                    ty: Type::Function,
                };
                // `translate_in` makes the environment the first parameter of the
                // lifted function once the lambda's own are bound.
                (env, capture_types.clone())
            });
            let callees = self.callees.clone();
            let dict_callees = self.dict_callees.clone();
            let lifted_function = translate_in(
                &def,
                span,
                ir_params,
                &callees,
                self.results,
                self.provisional,
                self.lines,
                false,
                &dict_callees,
                // A lifted lambda declares no parameter of a dict domain and
                // reads the imports of its file (AZ-0121).
                &HashMap::new(),
                self.imports,
                self.units,
                // A lifted lambda reads the module-level bindings its enclosing
                // function reads (AZ-0149), and knows the classes of its file.
                self.module_bindings,
                environment,
                self.classes,
            );
            let lifted_function = match lifted_function {
                Ok(translated) => Some(translated),
                // The pass that settles the bindings of the module body
                // translates the body before it publishes any (AZ-0344;
                // `crate::module_binding_types`: the module body, its facts
                // still provisional) and keeps the locals of the body alone.
                // A lambda of the body that reads a module-level binding is
                // refused there, since no binding is published yet: the value
                // of its function stands and the body is not refused, so that
                // every function of the file reads the bindings the body
                // states. The translation of the body that names a lambda of
                // it as a function of the module is not provisional and names
                // the construct a lifted function refuses.
                Err(refusal) if self.module_body && self.provisional => match refusal {
                    Refusal::Outside(_) => None,
                    Refusal::Ownership(_) => {
                        unreachable!("a lambda is never under the modifier")
                    }
                },
                Err(refusal) => {
                    return Err(match refusal {
                        Refusal::Outside(outside) => outside,
                        Refusal::Ownership(_) => {
                            unreachable!("a lambda is never under the modifier")
                        }
                    });
                }
            };
            if let Some(translated) = lifted_function {
                self.declarations.extend(translated.declarations);
                self.lambdas.extend(translated.lambdas);
                self.lambdas.push(translated.function);
            }
        }
        // A lambda without captures is the value of its function (slice 1);
        // a lambda that captures creates its environment where it stands.
        let op = if capture_names.is_empty() {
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
        self.function_of.insert(value.clone(), name);
        Ok(value)
    }
}
