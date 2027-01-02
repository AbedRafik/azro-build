//! The classes inside a body (AZ-0158): a class declared in a function (`class_declaration`), the
//! construction of an instance, the call of a method (`instance_new`, `class_method_call`,
//! `instance_call`), and the attribute of a value read or assigned — a key of a dict, a field of an
//! instance (`attribute`, `attribute_assign`, `instance_get`). It hands these methods to the
//! translation; it reads the environment, the types, the classes, the instances, the collections
//! and the conditional depth of `Builder`.

use azro_ast::{ClassDef, Expr, ExprKind, Span};
use azro_ir::{ClassName, Op, Type, ValueId};

use super::{Builder, Collection, Outside, Script, defaults, describe_type, managed_refusal};

/// The refusal of a class declared inside a block of the top level of a file
/// (AZ-0158): a class is declared at the top level alone, where the pre-scan
/// of the file reads it before anything translates.
pub(super) const CLASS_IN_A_BLOCK: &str = "a class definition inside a block of the top level: a class is \
                                declared at the top level of the file alone";

impl<'a> Builder<'a> {
    /// `d.name = v`: the attribute as a key, `d["name"] = v` through
    /// `dict.set`, on a dict the translation knows; any other assignment to a
    /// field stays outside the subset.
    /// `obj.f = v`: on a dict the translation knows, `obj["f"] = v` through
    /// `dict.set` (AZ-0099, slice 4d); on `self` in a lifted method, and on
    /// an instance whose class the translation knows when `f` is in the
    /// shape of that class, `instance.set` (AZ-0158). The shape of a class is
    /// fixed at its declaration, so anything else is refused by name: an
    /// attribute the methods of the class do not assign through `self` is no
    /// field of its instances.
    pub(super) fn attribute_assign(
        &mut self,
        object: &Expr,
        field: &str,
        value: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        let (target, dict) = self.indexed(object, script)?;
        if dict {
            self.dict_domain("a store to an entry of a dict by an attribute", span)?;
            let key = self.compute("k", Op::ConstStr(field.to_owned()), object.span);
            let key = self.boxed(&key, object.span);
            let value = self.element_box(value, script)?;
            self.emit(
                None,
                None,
                Op::DictSet {
                    dict: target,
                    key,
                    value,
                },
                span,
            );
            return Ok(());
        }
        let unknown = || {
            Outside::new(
                "a store of an attribute into a value whose class is not known: an instance \
                 holds the attributes its methods assign through `self`",
                span,
            )
        };
        let Some(class) = self.instances.get(&target).cloned() else {
            return Err(unknown());
        };
        let through_self = self.method_of.is_some()
            && matches!(&object.node, ExprKind::Name(name) if name == "self");
        if !through_self
            && !self
                .classes
                .is_some_and(|classes| classes.holds(&class, field))
        {
            return Err(Outside::new(
                &format!(
                    "an instance of `{class}` holds the attributes its methods assign through \
                     `self`: `{field}` is not one"
                ),
                span,
            ));
        }
        if self.explicit {
            return Err(Outside::new(
                &managed_refusal("a store of an attribute into an instance", "instance"),
                span,
            ));
        }
        let value = self.element_box(value, script)?;
        self.emit(
            None,
            None,
            Op::InstanceSet {
                instance: target,
                name: field.to_owned(),
                value,
            },
            span,
        );
        Ok(())
    }
    /// `obj.f`: on a dict the translation knows, the attribute as a key,
    /// `obj["f"]` through `dict.get` (AZ-0099, slice 4d); on an instance the
    /// translation knows, and on a box whose kind the IR does not state, the
    /// field or the method through `instance.get` (AZ-0158), which raises the
    /// error 19 for a name the class does not hold. A value the translation
    /// knows to hold neither an instance nor a dict — an `int`, a `str`, a
    /// list, a function value, a class box — keeps the field access outside
    /// the subset.
    pub(super) fn attribute(
        &mut self,
        object: &Expr,
        field: &str,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let (value, dict) = self.indexed(object, script)?;
        if dict {
            self.dict_domain("an attribute of a dict as a key", span)?;
            let key = self.compute("k", Op::ConstStr(field.to_owned()), object.span);
            let key = self.boxed(&key, object.span);
            return Ok(self.compute_typed(
                "t",
                Op::DictGet { dict: value, key },
                Type::Dynamic,
                span,
            ));
        }
        if self.instances.contains_key(&value) || self.unstated_box(&value) {
            return self.instance_get(&value, field, span);
        }
        Err(Outside::new("a field access", span))
    }
    /// Whether `value` is a box whose kind the translation does not state: a
    /// box that is neither a list, a dict, a string nor a function value the
    /// translation knows, nor a class box. The lowering of a class form on
    /// such a box dispatches on the kind byte, as it does for a subscript
    /// (AZ-0099, TYPES-19).
    pub(super) fn unstated_box(&self, value: &ValueId) -> bool {
        self.is_box(value)
            && !self.is_list(value)
            && !self.is_dict(value)
            && !self.is_string(value)
            && self.type_of(value) != Type::Function
            && !self.class_boxes.contains_key(value)
    }
    /// `%v = instance.get %p, "f"` (AZ-0158): R48, which gives the field or
    /// the method of that name, or raises the error 19. The result may carry
    /// a handle.
    fn instance_get(
        &mut self,
        instance: &ValueId,
        field: &str,
        span: Span,
    ) -> Result<ValueId, Outside> {
        if self.explicit {
            return Err(Outside::new(
                &managed_refusal("an attribute of an instance", "instance"),
                span,
            ));
        }
        Ok(self.compute_typed(
            "t",
            Op::InstanceGet {
                instance: instance.clone(),
                name: field.to_owned(),
            },
            Type::Dynamic,
            span,
        ))
    }
    /// The boxes of the arguments of a form of the class (AZ-0158): a box as
    /// it is, a scalar boxed, the null value its box; a value of the explicit
    /// domain crosses no boundary. `what` names the form in the refusal.
    fn class_arguments(
        &mut self,
        args: &[Expr],
        what: &str,
        script: &mut Script,
    ) -> Result<Vec<ValueId>, Outside> {
        let mut values = Vec::with_capacity(args.len());
        for arg in args {
            let value = self.element(arg, script)?;
            let ty = self.type_of(&value);
            if ty.is_explicit() {
                return Err(Outside::new(
                    &format!(
                        "{}, as an argument of {what}: a value of the explicit memory domain does \
                         not cross a function boundary",
                        describe_type(&ty)
                    ),
                    arg.span,
                ));
            }
            values.push(if self.is_box(&value) {
                value
            } else {
                self.boxed(&value, arg.span)
            });
        }
        Ok(values)
    }
    /// `K(args)`, a class of the file (AZ-0158): `instance.new` on the class
    /// box `class` with the boxes of the arguments; the constructor of the
    /// class runs through the body of R13, the instance first. The result is
    /// an instance the translation knows, of the class the box holds.
    pub(super) fn instance_new(
        &mut self,
        class: &ValueId,
        name: &str,
        args: &[Expr],
        kwargs: &[(String, Expr)],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        if self.explicit {
            return Err(Outside::new(
                &managed_refusal(
                    &format!("`{name}(...)`, the construction of an instance"),
                    "instance",
                ),
                span,
            ));
        }
        // The constructor binds its arguments by its signature (AZ-0167):
        // `self` is the instance the service builds, which no default reads.
        // A class without one takes no keyword argument, as before.
        let args = match self
            .class_boxes
            .get(class)
            .and_then(|class| self.constructor(class))
        {
            Some((function, signature)) => {
                let callee =
                    defaults::Callee::constructed(&signature, &function, format!("`{name}`"));
                let mut evaluate =
                    |this: &mut Self, expr: &Expr, param: usize, script: &mut Script| {
                        let what = format!("the construction of an instance of `{name}`");
                        this.boxed_argument(expr, param, script, &callee, &what)
                            .map(|(_, value)| value)
                    };
                self.bound_values(&callee, args, kwargs, span, script, &mut evaluate)?
            }
            None => {
                if !kwargs.is_empty() {
                    return Err(Outside::new("a call with keyword arguments", span));
                }
                self.class_arguments(
                    args,
                    &format!("the construction of an instance of `{name}`"),
                    script,
                )?
            }
        };
        let instance = self.compute_typed(
            "t",
            Op::InstanceNew {
                class: class.clone(),
                args,
            },
            Type::Dynamic,
            span,
        );
        if let Some(class) = self.class_boxes.get(class) {
            self.instances.insert(instance.clone(), class.clone());
        }
        Ok(instance)
    }
    /// `K.m(args)` (AZ-0158): the object is a class of the file and `m` a
    /// method of the class or of one of its bases, so the method applies to
    /// the arguments as written, `self` first among them. The call is a call
    /// through the function value of the method, `dyn.call`: the existing
    /// forms, no new entry. `Ok(None)` when the object is no class the
    /// translation knows.
    pub(super) fn class_method_call(
        &mut self,
        object: &Expr,
        field: &str,
        args: &[Expr],
        kwargs: &[(String, Expr)],
        span: Span,
        script: &mut Script,
    ) -> Result<Option<ValueId>, Outside> {
        let ExprKind::Name(name) = &object.node else {
            return Ok(None);
        };
        // A parameter or a local of the function that is no class box
        // shadows the class of the same name.
        let class = match self.env.get(name) {
            Some(value) => self.class_boxes.get(value).cloned(),
            None => self
                .module_binding(name)
                .filter(|binding| binding.collection == Some(Collection::Class))
                .and_then(|binding| binding.class),
        };
        let Some(class) = class else {
            return Ok(None);
        };
        let Some(function) = self
            .classes
            .and_then(|classes| classes.method(&class, field))
            .cloned()
        else {
            return Ok(None);
        };
        let callee = self.function_value(function.as_str(), span);
        let called = self.call_of_value(
            &callee,
            &format!("the method `{name}.{field}`"),
            args,
            kwargs,
            span,
            script,
        )?;
        Ok(Some(called))
    }
    /// `p.m(args)` and `self.m(args)` (AZ-0158): `instance.call` on an
    /// instance the translation knows, and on a box whose kind the IR does
    /// not state — R50 raises the error 19 for a kind that holds no such
    /// method. The class of `self` is unknown at compile time, an instance of
    /// the class or of a subclass, so no method call is resolved statically.
    /// A receiver of another kind the translation knows to hold no instance
    /// (AZ-0353, the decision (B-63)) — an `int`, a `float`, a `bool`, a
    /// static `str`, the null value, a function value — is boxed (`Op::Box`)
    /// and the call reaches R50 the same way: the arguments are evaluated,
    /// then the service raises the error 19 at run time with the text the
    /// runtime uses for a method a kind does not have. A box the IR states to
    /// be of another managed kind (a list, a dict, a tuple, a class box, a
    /// built string) keeps the refusal of a call whose callee is not a name:
    /// the rule V16 e of the verifier admits an instance form on no such box.
    /// `receiver` is the object of the call, when the call evaluated it
    /// already (AZ-0171): it is never evaluated twice.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn instance_call(
        &mut self,
        object: &Expr,
        receiver: Option<ValueId>,
        field: &str,
        args: &[Expr],
        kwargs: &[(String, Expr)],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        if !self.executable() {
            return Err(Outside::new("a call whose callee is not a name", span));
        }
        let receiver = match receiver {
            Some(instance) => instance,
            None => self.expr(object, script)?,
        };
        if !self.instances.contains_key(&receiver)
            && !self.unstated_box(&receiver)
            && self.stated_other_kind(&receiver)
        {
            return Err(Outside::new("a call whose callee is not a name", span));
        }
        if self.explicit {
            return Err(Outside::new(
                &managed_refusal(
                    &format!("a call of the method `{field}` on an instance"),
                    "instance",
                ),
                span,
            ));
        }
        // A receiver that is no box (a scalar, a static `str`) is boxed
        // once, before its arguments are evaluated; a box is taken as it is.
        let instance = if self.is_box(&receiver) {
            receiver
        } else {
            self.boxed(&receiver, span)
        };
        // The class of the instance is known and is not that of `self`, which
        // may be a subclass: the method the class names binds the arguments by
        // its signature (AZ-0167), and R50 receives the full positional list.
        // The value of `self` is the instance itself.
        let method = self
            .instances
            .get(&instance)
            .filter(|_| instance.as_str() != "self.p")
            .and_then(|class| {
                self.classes
                    .and_then(|classes| classes.method(class, field))
                    .map(|function| function.as_str().to_owned())
            })
            .and_then(|function| {
                self.signature_of(&function)
                    .map(|signature| (function, signature))
            });
        if let Some((function, signature)) = method {
            let callee = defaults::Callee::on(
                &signature,
                &function,
                format!("the method `{field}`"),
                instance.clone(),
            );
            let mut evaluate = |this: &mut Self, expr: &Expr, param: usize, script: &mut Script| {
                let what = format!("the call of the method `{field}`");
                this.boxed_argument(expr, param, script, &callee, &what)
                    .map(|(_, value)| value)
            };
            let args = self.bound_values(&callee, args, kwargs, span, script, &mut evaluate)?;
            return Ok(self.compute_typed(
                "t",
                Op::InstanceCall {
                    instance,
                    name: field.to_owned(),
                    args,
                },
                Type::Dynamic,
                span,
            ));
        }
        // A keyword argument is bound by the signature of a method alone: a
        // receiver whose method the translation does not know keeps the
        // refusal of a call whose callee is not a name (R50 takes the
        // positional arguments alone).
        if !kwargs.is_empty() {
            return Err(Outside::new("a call whose callee is not a name", span));
        }
        let args =
            self.class_arguments(args, &format!("the call of the method `{field}`"), script)?;
        Ok(self.compute_typed(
            "t",
            Op::InstanceCall {
                instance,
                name: field.to_owned(),
                args,
            },
            Type::Dynamic,
            span,
        ))
    }
    /// Whether `value` is a box the IR states to be of a managed kind other
    /// than an instance (AZ-0353): a list, a dict, a tuple, a class box or a
    /// built string. The rule V16 e of the verifier refuses an instance form
    /// on such a box, so the translation keeps its refusal there.
    fn stated_other_kind(&self, value: &ValueId) -> bool {
        self.is_list(value)
            || self.is_dict(value)
            || self.tuples.contains(value)
            || self.class_boxes.contains_key(value)
            || self.built_strings.contains(value)
    }
    /// A class declared at the top level of the file (AZ-0158):
    /// `%c = class.new @K, [%b]`, the base read as the local of the body,
    /// then the binding of the name of the class to its box;
    /// [`Self::store_module_binding`] gives the box to the module-level slot,
    /// which the lowering registers in the global table. A declaration the
    /// pre-scan refused is silent here: its refusal is a diagnostic of the
    /// file.
    pub(super) fn class_declaration(
        &mut self,
        class: &ClassDef,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        let Some(classes) = self.classes else {
            return Err(Outside::new(CLASS_IN_A_BLOCK, span));
        };
        if classes.class(&class.name).is_none() {
            return Ok(());
        }
        let base = match &class.base {
            Some(base) => Some(self.name(base, span, script)?),
            None => None,
        };
        let value = self.compute_typed(
            "c",
            Op::ClassNew {
                class: ClassName::from(class.name.as_str()),
                base,
            },
            Type::Dynamic,
            span,
        );
        self.class_boxes.insert(value.clone(), class.name.clone());
        self.store_module_binding(&class.name, &value, span);
        self.env.insert(class.name.clone(), value);
        script.local(&class.name, self.lines.position(span.start));
        Ok(())
    }
}
