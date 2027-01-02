//! The calls of a body: the dispatch of a call expression (`call`), the call of a function of the
//! file by its name (`call_of_function`), the call through a function value (`call_of_value`), the
//! built-in modules `math` and `list` (`module_call`, `math_call`, `list_call`, `list_sum`,
//! `list_transform`) and the print service (`print_call`, `print`). The call of a function of the
//! file binds its arguments by its signature (`defaults`). It hands these
//! methods to the translation; it reads the environment, the types, the callees, the results, the
//! collections, the function values and the flags of `Builder`.

use azro_ast::{Expr, ExprKind, Span};
use azro_ir::{
    BinaryOp, Edge, FnName, Kind, Op, Param, Terminator, Type, UnaryOp as IrUnaryOp, ValueId,
};

use super::{
    Builder, CHR, Collection, FILTER, FLOAT_CONVERSION, HEX, INT_CONVERSION, Imported, LEN, LIST,
    MAP, MATH, MEM_MANAGED, ORD, Outside, PI, PRINT, RANGE, SQRT, STR_CONVERSION, SUM, Script,
    TYPE_NAME, defaults, describe_expr, describe_type, file_imports, managed_boxed_call,
    managed_refusal, names_of, quoted_list, verb_of,
};

/// The constant of a literal the print service accepts and the fragment
/// does not: a `float`, a `bool`, a `str` and the null value. An integer
/// literal and every expression of the fragment go through `Builder::expr`.
fn print_literal(expr: &Expr) -> Option<Op> {
    match &expr.node {
        ExprKind::Float(value) => Some(Op::ConstFloat(*value)),
        ExprKind::Bool(value) => Some(Op::ConstBool(*value)),
        ExprKind::Str(text) => Some(Op::ConstStr(text.clone())),
        ExprKind::None => Some(Op::ConstNone),
        _ => None,
    }
}

impl<'a> Builder<'a> {
    pub(super) fn call(&mut self, expr: &Expr, script: &mut Script) -> Result<ValueId, Outside> {
        let ExprKind::Call {
            callee,
            args,
            kwargs,
        } = &expr.node
        else {
            return Err(Outside::new(&describe_expr(expr), expr.span));
        };
        // A call of a name of a module an import bound to it (AZ-0121):
        // `math.sqrt(x)`, `m.pi()`, `list.map(xs, f)`, `list.sum(xs)`, unless
        // a parameter or a local of the function carries the name of the
        // module. Decided before the methods of a list, so that `list.map(xs, f)`
        // is never read as the method `map` of a value `list`.
        if let ExprKind::Attr { object, field } = &callee.node
            && let ExprKind::Name(object) = &object.node
            && !self.env.contains_key(object)
            && let Some(Imported::Module(module)) = self.imports.get(object.as_str())
        {
            return self.module_call(module, field, args, kwargs.is_empty(), expr.span, script);
        }
        // The same through a module binding of a unit of the program
        // (AZ-0306): `c.f(args)` calls the declaration of `f` in the Typed IR
        // of this unit.
        if let ExprKind::Attr { object, field } = &callee.node
            && let ExprKind::Name(object) = &object.node
            && !self.env.contains_key(object)
            && let Some(unit) = self.unit_module(object.as_str())
        {
            let callee = file_imports::Callee {
                unit,
                function: field.clone(),
                written: format!("{object}.{field}"),
                module: object.to_string(),
            };
            return self.unit_call(callee, args, kwargs, expr.span, script);
        }
        // `xs.append(v)` (AZ-0099, slice 4b): the append service R27 on a
        // list the translation knows; `xs.map(f)` and `xs.filter(f)` (AZ-0066,
        // slice 1): the service R38 on a list the translation knows, once per
        // element; any other call whose callee is not a name stays outside the
        // subset. A tuple receiver is no longer refused by name here
        // (AZ-0362, the decision (B-72)): the list forms refuse it as any
        // receiver that is no list, and any other method reaches
        // `instance_call`, where R50 raises the error 19 at run time.
        if let ExprKind::Attr { object, field } = &callee.node {
            if self.executable() && field == "append" && kwargs.is_empty() && args.len() == 1 {
                return self.list_append(object, &args[0], expr.span, script);
            }
            if self.executable()
                && matches!(field.as_str(), "map" | "filter")
                && kwargs.is_empty()
                && args.len() == 1
            {
                return self.list_transform(
                    object,
                    &args[0],
                    field == "filter",
                    field.as_str(),
                    expr.span,
                    script,
                );
            }
            // The five methods of a string (AZ-0171): on a receiver the
            // translation types `str` they build their forms, and a method a
            // string does not have is refused by name there. Any other
            // receiver keeps the method of its class or of its instance,
            // which read the receiver the call evaluated once.
            let receiver = if self.executable() {
                Some(self.expr(object, script)?)
            } else {
                None
            };
            if let Some(receiver) = &receiver
                && let Some(called) =
                    self.string_method(receiver, field, args, kwargs, expr.span, script)?
            {
                return Ok(called);
            }
            // `K.m(args)`, the method of a class of the file applied to its
            // arguments (AZ-0158), and `p.m(args)` or `self.m(args)`, a method
            // call on an instance. A keyword argument is bound by the
            // signature of the method when the translation knows it (AZ-0167);
            // any other call on an attribute is refused by name there.
            if self.executable()
                && let Some(called) =
                    self.class_method_call(object, field, args, kwargs, expr.span, script)?
            {
                return Ok(called);
            }
            return self.instance_call(object, receiver, field, args, kwargs, expr.span, script);
        }
        // A call of a value that is not a name: a lambda called where it is
        // written (`(() => 42)()`) is a call through its function value
        // (AZ-0066, slice 1); any other callee stays outside the subset.
        if let ExprKind::Lambda { params, body } = &callee.node {
            if !self.executable() {
                return Err(Outside::new("a lambda", expr.span));
            }
            let function = self.lambda(params, body, callee.span, script)?;
            return self.call_of_value(&function, "the lambda", args, kwargs, expr.span, script);
        }
        // A call through the result of a call (AZ-0351; the decision (B-61)):
        // `g()()`, where `g` returns a function value, is the two-step form
        // `let h = g()` then `h()` without its binding. The inner call is
        // translated as the `let` translates its value, and the function
        // value it gives is called as the binding is
        // ([`Self::call_of_value`]). A result that is no function value is
        // refused by name, as a local that holds no function is; an inner
        // call that is refused names its own cause. The verification keeps
        // to its fragment.
        //
        // The signature of the result (AZ-0357; the decision (B-71)): a `g`
        // whose every `return` is one lambda or one named function of the
        // file publishes that function as the signature of its result, and
        // the value of the inner call names it ([`Self::call_of_function`]).
        // A named function of the file is then called directly, as if it
        // were written by name: `g()` is evaluated, then the function is
        // called with its arguments bound by its signature. A lambda is
        // called through the value, its arguments bound by its signature; a
        // result that names no function is called through the value as
        // before.
        if let ExprKind::Call { callee: called, .. } = &callee.node {
            if !self.executable() {
                return Err(Outside::new("a call whose callee is not a name", expr.span));
            }
            let function = self.call(callee, script)?;
            let ty = self.type_of(&function);
            let written = match &called.node {
                ExprKind::Name(name) => format!("`{name}()`"),
                _ => "a call".to_owned(),
            };
            if ty != Type::Function {
                return Err(Outside::new(
                    &format!(
                        "a call through the result of {written}, which is {}",
                        describe_type(&ty)
                    ),
                    expr.span,
                ));
            }
            // The result names a function of the file: the direct call.
            let named = self
                .function_of
                .get(&function)
                .cloned()
                .filter(|named| self.is_function_of_file(named));
            if let Some(named) = named {
                return self.call_of_function(&named, args, kwargs, expr.span, script);
            }
            return self.call_of_value(
                &function,
                match &called.node {
                    ExprKind::Name(name) => format!("{name}()"),
                    _ => "the result of a call".to_owned(),
                }
                .as_str(),
                args,
                kwargs,
                expr.span,
                script,
            );
        }
        let ExprKind::Name(name) = &callee.node else {
            return Err(Outside::new("a call whose callee is not a name", expr.span));
        };
        // A keyword argument is bound by the signature of a function of the
        // file, of a constructor with parameters or of a function value the
        // translation knows (AZ-0167); any other call with one is refused.
        if !kwargs.is_empty() && !self.binds_keyword_arguments(name) {
            return Err(Outside::new("a call with keyword arguments", expr.span));
        }
        if let Some(function) = self.env.get(name).cloned() {
            // `Point(1, 2)`, a class of the file the body declared (AZ-0158):
            // `instance.new` on the class box, then the constructor.
            if self.class_boxes.contains_key(&function) {
                return self.instance_new(&function, name, args, kwargs, expr.span, script);
            }
            // A call through a function value (AZ-0066, slice 1): `dyn.call`,
            // which the runtime checks; a local that holds no function stays
            // outside the subset, as before.
            if self.executable() && self.type_of(&function) == Type::Function {
                return self.call_of_value(&function, name, args, kwargs, expr.span, script);
            }
            return Err(Outside::new(
                &format!("a call of `{name}`, which is a local of the function"),
                expr.span,
            ));
        }
        // A module-level binding wins over the built-in inside a function
        // (BIND-7: a built-in is an ordinary binding; the decision on F3 of
        // the review of LANG-28), as it does at the top level, where the body
        // reads its own binding: a function value is called through its
        // value, and so is a value whose kind the module body does not know,
        // which R13 refuses at run time when it is not callable (the body
        // leaves that to the run time, never inventing a kind). A value the
        // body knows to hold no function is refused by name, as a local that
        // holds no function is.
        if let Some(binding) = self.module_binding(name) {
            // A class the module body binds (AZ-0158): `instance.new` on the
            // class box read from the slot of the binding.
            if binding.collection == Some(Collection::Class) {
                let class = self.module_load(name, &binding, expr.span);
                return self.instance_new(&class, name, args, kwargs, expr.span, script);
            }
            let held = match (&binding.ty, binding.collection) {
                (Type::Function, _) | (Type::Dynamic, None) => None,
                (_, Some(Collection::List)) => Some("a list".to_owned()),
                (_, Some(Collection::Dict)) => Some("a dict".to_owned()),
                (_, Some(Collection::Instance)) => Some("an instance".to_owned()),
                (ty, _) => Some(describe_type(ty)),
            };
            match held {
                None => {
                    let callee = self.module_load(name, &binding, expr.span);
                    // A binding whose every value is one function (AZ-0167):
                    // the value read names it, and a call binds its arguments
                    // by its signature.
                    if let Some(function) = &binding.class {
                        self.function_of.insert(callee.clone(), function.clone());
                    }
                    return self.call_of_value(
                        &callee,
                        &format!("`{name}`"),
                        args,
                        kwargs,
                        expr.span,
                        script,
                    );
                }
                Some(held) => {
                    return Err(Outside::new(
                        &format!(
                            "a call of `{name}`, which is a module-level binding holding {held}"
                        ),
                        expr.span,
                    ));
                }
            }
        }
        // `sqrt(x)`, `root(x)`: a name an import bound to a function of a
        // module (AZ-0121), when no function of the file carries the name.
        if !self.is_function_of_file(name)
            && let Some(Imported::Function {
                module,
                name: function,
            }) = self.imports.get(name.as_str())
        {
            return self.module_call(module, function, args, kwargs.is_empty(), expr.span, script);
        }
        // `f(args)`, a name a `from` import of a unit bound (AZ-0306): the
        // call of the declaration of the function of that unit.
        if !self.is_function_of_file(name)
            && let Some(imported) = self.unit_function(name.as_str())
        {
            let callee = file_imports::Callee {
                unit: &imported.unit,
                function: imported.function.clone(),
                written: name.clone(),
                module: imported.unit.module_name.clone(),
            };
            return self.unit_call(callee, args, kwargs, expr.span, script);
        }
        if let Some(args) = self.print_call(expr) {
            // The value of `print(...)` is the null value (PRN-1), which the
            // native entry has no constant for.
            if self.executable() {
                return Err(Outside::new(
                    &format!("the value of `{PRINT}(...)`, which is the null value"),
                    expr.span,
                ));
            }
            self.print(expr, args, script)?;
            return Ok(self.compute("k", Op::ConstNone, expr.span));
        }
        // `release(o)` is a statement of the explicit domain: its value is
        // none and nothing is translated for a use of it.
        if self.release_call(expr).is_some() {
            return Err(Outside::new(
                "the value of `release(...)`, which is `none`: the release is a statement",
                expr.span,
            ));
        }
        // `range(n)`, `range(a, b)` and `range(a, b, step)` (AZ-0066): the
        // built-in builds its list of integers at run time.
        if self.executable() && name == RANGE && !self.is_function_of_file(name) {
            return self.range_call(args, expr.span, script);
        }
        // `len(xs)` of a list the translation knows is the service R24
        // (AZ-0099, slice 4b); `len` of any other value stays below, a call of
        // a built-in function no service answers.
        if self.executable() && name == LEN && !self.is_function_of_file(name) && args.len() == 1 {
            let list = self.expr(&args[0], script)?;
            // A list the translation knows, or a box of another kind than a
            // string (a list a callee returned): R24 refuses it at run time
            // if it is no list (AZ-0099, slice 4c). Inside a `mem explicit`
            // function the service stays out of the call path: refused by
            // name like the other list forms (AZ-0099, VERIFY-48 C4).
            if self.dicts.contains(&list) {
                self.dict_domain("`len` of a dict", expr.span)?;
                return Ok(self.compute_typed(
                    "t",
                    Op::DictLen { dict: list },
                    Type::Int,
                    expr.span,
                ));
            }
            // AZ-0359: a box (a string the function may prove, or a value of
            // another kind) takes the string service behind a kind test or
            // the rule of a list, decided once the function is built. Inside
            // a `mem explicit` function the forms below refuse it by name.
            if !self.explicit
                && (self.type_of(&list) == Type::Str || self.is_string(&list))
                && !self.lists.contains(&list)
                && !self.tuples.contains(&list)
            {
                let string = self.string_box(&list, expr.span);
                let length = self.string_len(&string, expr.span)?;
                self.note_string_service(
                    length.clone(),
                    super::string_paths::ServiceForm::Len { string },
                    expr.span,
                );
                return Ok(length);
            }
            // A string the translation knows counts its scalar values
            // through R54 (AZ-0164): admitted when proved a string box on
            // every path, refused by name otherwise (AZ-0200).
            if self.string_service_operand(&list, &args[0], "a `len`", expr.span)? {
                return self.string_len(&list, expr.span);
            }
            if self.lists.contains(&list) || (self.is_box(&list) && !self.is_string(&list)) {
                self.list_domain("`len` of a list", expr.span)?;
                return Ok(self.compute_typed("t", Op::ListLen { list }, Type::Int, expr.span));
            }
        }
        // `float(x)` is the conversion of the interpreter when no function of
        // the file is named `float` (slice R1d).
        if self.executable() && name == FLOAT_CONVERSION && !self.is_function_of_file(name) {
            return self.float_conversion(args, expr.span, script);
        }
        // `int(x)`, `str(x)` and `type(x)` under the same rule (AZ-0165), and
        // `ord(x)` (AZ-0325).
        if self.executable() && !self.is_function_of_file(name) {
            match name.as_str() {
                INT_CONVERSION => return self.int_conversion(args, expr.span, script),
                STR_CONVERSION => return self.str_conversion(args, expr.span, script),
                TYPE_NAME => return self.type_conversion(args, expr.span, script),
                ORD => return self.ord_conversion(args, expr.span, script),
                CHR => return self.chr_conversion(args, expr.span, script),
                HEX => return self.hex_conversion(args, expr.span, script),
                _ => {}
            }
        }
        self.call_of_function(name, args, kwargs, expr.span, script)
    }
    /// The call of the function `name` of the file with `args` and `kwargs`:
    /// by its name ([`Self::call`]), or directly where the result of a call
    /// names it (AZ-0357). The native entry calls the functions of the file
    /// only: a name that is no function of the file is refused by name. It
    /// binds the arguments of the function by its signature (AZ-0167): the
    /// keyword arguments by name, a missing argument to its default, an
    /// argument the parameter cannot take refused by name.
    pub(super) fn call_of_function(
        &mut self,
        name: &str,
        args: &[Expr],
        kwargs: &[(String, Expr)],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let (values, arguments) = match self.classes.and_then(|classes| classes.signature(name)) {
            Some(signature) => {
                let callee = defaults::Callee::written(signature, name, format!("`{name}`"), false);
                self.bound_call(&callee, args, kwargs, span, script)?
            }
            // The verification knows no signature: a call gives one positional
            // argument per parameter, as before.
            None => {
                match self.callees.iter().find(|(callee, _)| callee == name) {
                    Some((_, arity)) if *arity == args.len() => {}
                    Some((_, arity)) => {
                        return Err(Outside::new(
                            &format!(
                                "a call of `{name}` with {} argument{}, which takes {arity}",
                                args.len(),
                                if args.len() == 1 { "" } else { "s" }
                            ),
                            span,
                        ));
                    }
                    None if self.executable() => {
                        return Err(Outside::new(
                            &format!("a call of `{name}`, which is not a function of the file"),
                            span,
                        ));
                    }
                    None => {}
                }
                let mut values = Vec::new();
                for (position, arg) in args.iter().enumerate() {
                    let value = self.expr(arg, script)?;
                    // P11 of VERIFY-52 (AZ-0099, TYPES-19): a list the translation
                    // knows is no argument of a parameter annotated `dict`. Refused
                    // by name, at the argument; a list that reaches the parameter
                    // unseen is read by the lowering as the interpreter reads it.
                    if self.is_list(&value)
                        && self
                            .dict_params
                            .get(name)
                            .and_then(|params| params.get(position))
                            == Some(&true)
                    {
                        return Err(Outside::new(
                            &format!(
                                "argument {} of `{name}`, a list for a parameter annotated `dict`: \
                                 expected dict, got list",
                                position + 1
                            ),
                            arg.span,
                        ));
                    }
                    // AZ-0145, section 3.6, rule 4: an owner or a reference
                    // is no argument of a call in this slice.
                    let ty = self.type_of(&value);
                    if ty.is_explicit() {
                        return Err(Outside::new(
                            &format!(
                                "{}, as an argument of the call of `{name}`: a value of the explicit \
                                 memory domain does not cross a function boundary",
                                describe_type(&ty)
                            ),
                            arg.span,
                        ));
                    }
                    values.push(value);
                }
                // The arguments the call reads by their name alone: the
                // locals its argument expressions name.
                let arguments = args
                    .iter()
                    .filter_map(|arg| match &arg.node {
                        ExprKind::Name(name) if self.holds_a_place(name) => Some(name.clone()),
                        _ => None,
                    })
                    .collect();
                (values, arguments)
            }
        };
        // The ownership fact of the call (AZ-0145): recorded after the reads
        // of its arguments, as the instruction follows their evaluation. The
        // arguments it names are the locals a call reads by their name alone;
        // an argument that is a module-level binding is no place of the frame.
        script.call(name, arguments, self.lines.position(span.start));
        // The collections the callee declares by its annotation: a callee
        // annotated `-> dict` gives a dict the translation knows, one
        // annotated `-> list` a list it knows (AZ-0320).
        let dict = self.dict_callees.contains(name);
        let list = self.list_callees.contains(name);
        // A call whose result is a box is refused inside a `mem explicit`
        // function (AZ-0145; VERIFY-49, F3): the callee creates a managed
        // object on the managed heap on the call path of the function, which
        // holds owners and references alone. The lowering refuses the same
        // call on its side (`managed_instruction` of `azro-codegen`).
        if self.explicit
            && let Some(ty) = self.results.and_then(|results| results.get(name))
            && matches!(ty, Type::Dynamic | Type::Union(_))
        {
            // The managed object of the result (VERIFY-53, F3): a callee
            // annotated `-> dict` gives a dict and one annotated `-> list`
            // gives a list, and the refusal names it. A result of several
            // possible types is the box of their union. Any other `dynamic`
            // result is a box whose kind the translation does not know —
            // values an unannotated callee returns that do not agree — so
            // the refusal names what the callee does and no kind
            // (VERIFY-63, R4).
            let message = match ty {
                Type::Dynamic if dict => {
                    managed_refusal(&format!("a call of `{name}` returning a dict"), "dict")
                }
                Type::Dynamic if list => {
                    managed_refusal(&format!("a call of `{name}` returning a list"), "list")
                }
                Type::Dynamic => {
                    managed_boxed_call(&format!("a call of `{name}` returning a boxed value"))
                }
                _ => managed_refusal(
                    &format!("a call of `{name}` returning {}", describe_type(ty)),
                    &describe_type(ty),
                ),
            };
            return Err(Outside::new(&message, span));
        }
        // The callee may change the elements of a list it receives, or of a
        // module-level list it reads ([`Self::call_takes_lists`]).
        self.call_takes_lists(&values);
        let call = Op::Call {
            callee: FnName::new(name.to_owned()),
            args: values,
            catch: None,
        };
        let value = match self.results {
            Some(results) => match results.get(name).cloned() {
                Some(ty) => self.compute_typed("t", call, ty, span),
                None if self.provisional => self.compute_open("t", call, span),
                None => {
                    return Err(Outside::new(
                        &format!("the result of `{name}`, which no `return` of the file states"),
                        span,
                    ));
                }
            },
            // The verification knows no result of a callee: a function
            // annotated `-> str` is read as `str` from its signature, as its
            // keyword arguments are (AZ-0191).
            None if self
                .classes
                .is_some_and(|classes| classes.string_results.contains(name)) =>
            {
                self.compute_typed("t", call, Type::Str, span)
            }
            None => self.compute("t", call, span),
        };
        // The function the result holds (AZ-0357; the decision (B-71)): a
        // function of the file whose every `return` is one lambda or one
        // named function publishes it, and the value of the call names it as
        // the `fn.ref` of a function does ([`Builder::function_of`]): a call
        // through the result binds its arguments by that signature, and a
        // binding that receives the result binds the calls through it
        // ([`Builder::note_binding`]).
        if self.type_of(&value) == Type::Function
            && let Some(function) = self
                .classes
                .and_then(|classes| classes.result_function(name))
        {
            self.function_of.insert(value.clone(), function);
        }
        // A callee annotated `-> dict` gives a dict the translation knows
        // (the decision (291)), one annotated `-> list` a list it knows
        // (AZ-0320): its index, its store, `in` and `len` follow. The
        // annotation decides and not the body of the callee: a `-> list`
        // callee may return a box of another kind on a path, and the
        // services refuse it at run time.
        if self.type_of(&value) == Type::Dynamic {
            if dict {
                self.dicts.insert(value.clone());
            }
            if list {
                self.lists.insert(value.clone());
            }
        }
        Ok(value)
    }
    /// A call through the function value `callee`, the local `name` of the
    /// function (AZ-0066, slice 1): `dyn.call` with the callee box and the
    /// argument boxes, whose result is `dynamic`, since the callee is not
    /// known here; R13 checks the arguments and runs the function (T22). An
    /// argument that is a box already (a list, a dict, a built string, a
    /// function value: [`Builder::is_box`]) crosses as it is, as
    /// [`Builder::store_module_binding`] stores one: the verifier admits `box`
    /// of a scalar alone (R5), so a box of a box was refused (F-4 of the
    /// review of BACKEND-77). The value of a call is never an owner or a
    /// reference (V12). Inside a `mem explicit` function the call is refused
    /// by name: the callee is not known and may put a managed object on the
    /// call path.
    pub(super) fn call_of_value(
        &mut self,
        callee: &ValueId,
        name: &str,
        args: &[Expr],
        kwargs: &[(String, Expr)],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        if self.explicit {
            return Err(Outside::new(
                &format!(
                    "a call of {name} through a function value inside a `mem explicit` function: the \
                     callee is not known and may put a managed object on the call path ({MEM_MANAGED})"
                ),
                span,
            ));
        }
        // The function behind the value is known (AZ-0167): the call binds
        // its arguments by its signature, the keyword ones by name and a
        // missing one to its default, then hands R13 the full positional
        // list, which the dynamic entry binds.
        let what = match name {
            "the lambda" => name.to_owned(),
            _ => format!("`{name}`"),
        };
        let bound = self
            .function_of_value(callee)
            .map(|(function, signature)| (function, signature, what.clone()));
        let (given, values) = match bound {
            Some((function, signature, _)) => {
                let callee = defaults::Callee::written(&signature, &function, what, true);
                let mut given = Vec::new();
                let mut evaluate =
                    |this: &mut Self, expr: &Expr, param: usize, script: &mut Script| {
                        let what = format!("a call through the function value {name}");
                        let (raw, value) =
                            this.boxed_argument(expr, param, script, &callee, &what)?;
                        given.push(raw);
                        Ok(value)
                    };
                let values =
                    self.bound_values(&callee, args, kwargs, span, script, &mut evaluate)?;
                (given, values)
            }
            // The callee is not known: R13 checks the positional arguments,
            // and a keyword argument is refused by name, as before.
            None => {
                if !kwargs.is_empty() {
                    return Err(Outside::new("a call with keyword arguments", span));
                }
                let mut values = Vec::new();
                let mut given = Vec::new();
                for arg in args {
                    let value = self.expr(arg, script)?;
                    let ty = self.type_of(&value);
                    if ty.is_explicit() {
                        return Err(Outside::new(
                            &format!(
                                "{}, as an argument of a call through a function value: a value of the \
                                 explicit memory domain does not cross a function boundary",
                                describe_type(&ty)
                            ),
                            arg.span,
                        ));
                    }
                    given.push(value.clone());
                    let boxed = if self.is_box(&value) {
                        value
                    } else {
                        self.boxed(&value, arg.span)
                    };
                    values.push(boxed);
                }
                (given, values)
            }
        };
        // The callee may change the elements of any list it receives, or of
        // a module-level list it reads.
        self.call_takes_lists(&given);
        Ok(self.compute_typed(
            "t",
            Op::DynCall {
                callee: callee.clone(),
                args: values,
                kwargs: Vec::new(),
            },
            Type::Dynamic,
            span,
        ))
    }
    /// `xs.map(f)` and `xs.filter(f)` (AZ-0066, slice 1), `list.map(xs, f)`
    /// and `list.filter(xs, f)` (AZ-0121, slice 2): `list.map` or
    /// `list.filter` on a list the translation knows, with a callback that
    /// is a function value or a box; the result is a new list the translation
    /// knows, built by R38 once per element from left to right. A callback
    /// that is not a function value is boxed for the service, which refuses
    /// it before any element is read by the error 11, `` `int` is not
    /// callable ``: the text of the retired interpreter for `list.map([1],
    /// 5)`, kept for the two spellings.
    fn list_transform(
        &mut self,
        object: &Expr,
        callback: &Expr,
        filter: bool,
        form: &str,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        self.list_domain(&format!("`{form}` of a list"), span)?;
        let list = self.expr(object, script)?;
        if !self.is_list(&list) {
            return Err(Outside::new(
                &format!(
                    "a call of `{form}` on a value the translation does not know to be a list"
                ),
                object.span,
            ));
        }
        let callback_span = callback.span;
        let callback = self.expr(callback, script)?;
        let callback = if self.is_box(&callback) {
            callback
        } else {
            self.boxed(&callback, callback_span)
        };
        // The callback receives each element of the list: a list the list
        // holds may be changed by it (the captures of a lambda were given
        // away where it was created, [`Self::lambda`]); in the module body a
        // function of the file reads the module-level lists by their name.
        // The list itself is read by the service alone, which changes
        // nothing in it.
        if let Some(elements) = self.list_elements.get(&list).cloned() {
            for element in elements {
                self.forget_elements_of(&element);
            }
        }
        self.bindings_read_by_functions_taken();
        let op = if filter {
            Op::ListFilter { list, callback }
        } else {
            Op::ListMap { list, callback }
        };
        let value = self.compute_typed("t", op, Type::Dynamic, span);
        self.lists.insert(value.clone());
        Ok(value)
    }
    /// A call of the function `function` of the module `module` through a
    /// name an import bound (AZ-0121): the names of `math` ([`Self::math_call`])
    /// and those of `list` ([`Self::list_call`]). A keyword argument is
    /// refused by name, so that nothing is lowered wrongly.
    fn module_call(
        &mut self,
        module: &'static str,
        function: &str,
        args: &[Expr],
        no_keyword: bool,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        if !no_keyword {
            return Err(Outside::new("a call with keyword arguments", span));
        }
        match module {
            MATH => self.math_call(function, args, span, script),
            LIST => self.list_call(function, args, span, script),
            other => unreachable!("a module the native path knows: {other}"),
        }
    }
    /// A call of a name the module `module` does not hold: refused by name,
    /// with the names the module holds.
    fn unknown_module_name(module: &'static str, function: &str, span: Span) -> Outside {
        let names = names_of(module);
        Outside::new(
            &format!(
                "a call of `{function}` of the module `{module}`: `{function}` is not a name of the \
                 module; {} {}",
                quoted_list(names),
                verb_of(names.len())
            ),
            span,
        )
    }
    /// `math.sqrt(x)`, `m.sqrt(x)`, `sqrt(x)` and `root(x)` (AZ-0121, slice 1)
    /// are `fsqrt` on the `float` of `x`, an `int` converted with `i2f` as the
    /// compiled `+` converts an operand; `math.pi()`, `m.pi()` and `pi()` are
    /// the `const.float` of the constant. Another name of the module, another
    /// number of arguments and an operand of another type are refused by name.
    fn math_call(
        &mut self,
        function: &str,
        args: &[Expr],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let module = MATH;
        match function {
            SQRT => {
                let [arg] = args else {
                    return Err(Outside::new(
                        &format!(
                            "a call of `{module}.{SQRT}` with {} argument{}, where the square root \
                             takes one",
                            args.len(),
                            if args.len() == 1 { "" } else { "s" }
                        ),
                        span,
                    ));
                };
                let value = self.expr(arg, script)?;
                let float = match self.type_of(&value) {
                    Type::Float => value,
                    Type::Int => self.compute(
                        "t",
                        Op::Unary {
                            op: IrUnaryOp::I2F,
                            operand: value,
                        },
                        span,
                    ),
                    ty => {
                        return Err(Outside::new(
                            &format!(
                                "`{module}.{SQRT}` of {}, where it takes an `int` or a `float`",
                                describe_type(&ty)
                            ),
                            arg.span,
                        ));
                    }
                };
                Ok(self.compute_typed(
                    "t",
                    Op::Unary {
                        op: IrUnaryOp::FSqrt,
                        operand: float,
                    },
                    Type::Float,
                    span,
                ))
            }
            PI => {
                if !args.is_empty() {
                    return Err(Outside::new(
                        &format!(
                            "a call of `{module}.{PI}` with {} argument{}, where it takes none",
                            args.len(),
                            if args.len() == 1 { "" } else { "s" }
                        ),
                        span,
                    ));
                }
                Ok(self.compute("k", Op::ConstFloat(std::f64::consts::PI), span))
            }
            other => Err(Self::unknown_module_name(module, other, span)),
        }
    }
    /// A call of the function `function` of the module `list` through a name
    /// an import bound (AZ-0121, slice 2): `list.map(xs, f)`,
    /// `list.filter(xs, f)`, `map(xs, f)` and `filter(xs, f)` are the forms
    /// of the method calls `xs.map(f)` and `xs.filter(f)`
    /// ([`Self::list_transform`]); `list.sum(xs)` and `sum(xs)` are the loop
    /// of [`Self::list_sum`]. Another number of arguments and another name of
    /// the module are refused by name.
    fn list_call(
        &mut self,
        function: &str,
        args: &[Expr],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        if !self.executable() {
            return Err(Outside::new(
                &format!(
                    "a call of `{LIST}.{function}`: the functions of the module `list` are \
                     translated by the native entry alone"
                ),
                span,
            ));
        }
        let form = format!("{LIST}.{function}");
        match function {
            MAP | FILTER => {
                let [list, callback] = args else {
                    return Err(Outside::new(
                        &format!(
                            "a call of `{form}` with {} argument{}, where it takes two: the list, \
                             then the function",
                            args.len(),
                            if args.len() == 1 { "" } else { "s" }
                        ),
                        span,
                    ));
                };
                self.list_transform(list, callback, function == FILTER, &form, span, script)
            }
            SUM => {
                let [list] = args else {
                    return Err(Outside::new(
                        &format!(
                            "a call of `{form}` with {} argument{}, where it takes one: the list",
                            args.len(),
                            if args.len() == 1 { "" } else { "s" }
                        ),
                        span,
                    ));
                };
                self.list_sum(list, span, script)
            }
            other => Err(Self::unknown_module_name(LIST, other, span)),
        }
    }
    /// `list.sum(xs)` (AZ-0121, slice 2): the sum of the elements of a list
    /// the translation knows to hold numbers alone, as the loop of
    /// [`Self::sum_loop`]. An `int` list gives an `int` and a list with a
    /// `float` element a `float`, as the retired interpreter computed it
    /// from `0`; an empty list gives `0`. A list with an element that is not
    /// a number is refused by name, and so is a list whose elements the
    /// translation does not know: their sum waits for a service of the
    /// runtime, which alone raises the text of the interpreter
    /// (`list elements must be numbers`). The table of the elements follows
    /// the stores by index ([`Self::store_element`]) and the lists a callee
    /// may change ([`Self::value_given_away`]).
    pub(super) fn list_sum(
        &mut self,
        object: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        self.list_domain(&format!("`{LIST}.{SUM}` of a list"), span)?;
        let list = self.expr(object, script)?;
        if !self.is_list(&list) {
            return Err(Outside::new(
                &format!(
                    "a call of `{LIST}.{SUM}` on a value the translation does not know to be a list"
                ),
                object.span,
            ));
        }
        let Some(elements) = self.list_elements.get(&list).cloned() else {
            return Err(Outside::new(
                &format!(
                    "a call of `{LIST}.{SUM}` on a list whose elements the translation does not \
                     know: a parameter, a list a function returned, the result of `map`, a list \
                     stored into by an index that is not an integer literal naming one of its \
                     elements, or a list a call or a lambda received; the sum of such a list \
                     waits for its service in the runtime"
                ),
                object.span,
            ));
        };
        let mut float = false;
        for element in &elements {
            match self.type_of(element) {
                Type::Int => {}
                Type::Float => float = true,
                ty => {
                    return Err(Outside::new(
                        &format!(
                            "a call of `{LIST}.{SUM}` on a list whose element is {}, where the sum \
                             takes numbers",
                            describe_type(&ty)
                        ),
                        object.span,
                    ));
                }
            }
        }
        Ok(self.sum_loop(&list, float, span))
    }
    /// The loop of `list.sum` over `list`, whose every element the
    /// translation knows to be a number: the count is read once through R24,
    /// the header receives the index and the accumulator and decides
    /// `index < count`; the body reads the element through R25 and adds its
    /// number to the accumulator; the exit receives the sum. Without a
    /// `float` element the accumulator is an `int` and the addition the
    /// wrapping `+` of the language; with one it is a `float`, an `int`
    /// element being converted, the element dispatched on its kind byte
    /// (`kind.test`, 4.2). The sum starts at `0`, so an empty list gives
    /// `0`. Nothing of the loop is a name of the function.
    fn sum_loop(&mut self, list: &ValueId, float: bool, span: Span) -> ValueId {
        let ty = if float { Type::Float } else { Type::Int };
        let loc = self.lines.loc(span.start);
        let total = self.compute_typed("t", Op::ListLen { list: list.clone() }, Type::Int, span);
        let zero = if float {
            self.compute("k", Op::ConstFloat(0.0), span)
        } else {
            self.compute("k", Op::ConstInt(0), span)
        };
        let first = self.compute("k", Op::ConstInt(0), span);
        let head = self.fresh_label();
        let body = self.fresh_label();
        let exit = self.fresh_label();
        let index = self.fresh_value("k");
        self.types.insert(index.clone(), Type::Int);
        let accumulator = self.fresh_value("s");
        self.types.insert(accumulator.clone(), ty.clone());
        self.terminate(Terminator::Jump {
            target: head.clone(),
            args: vec![first, zero],
            loc,
        });
        self.start(head.clone());
        self.current.params = vec![
            Param {
                name: index.clone(),
                ty: Type::Int,
            },
            Param {
                name: accumulator.clone(),
                ty: ty.clone(),
            },
        ];
        let cond = self.compute_typed(
            "t",
            Op::Binary {
                op: BinaryOp::ILt,
                lhs: index.clone(),
                rhs: total,
            },
            Type::Bool,
            span,
        );
        self.terminate(Terminator::Br {
            cond,
            then_edge: Edge {
                target: body.clone(),
                args: Vec::new(),
            },
            else_edge: Edge {
                target: exit.clone(),
                args: vec![accumulator.clone()],
            },
            loc,
        });
        self.start(body.clone());
        let element = self.compute_typed(
            "t",
            Op::ListGet {
                list: list.clone(),
                index: index.clone(),
            },
            Type::Dynamic,
            span,
        );
        let number = if !float {
            self.compute_typed("unbox.", Op::Unbox { operand: element }, Type::Int, span)
        } else {
            // An `int` element is converted; a `float` one is read as it
            // is. The translation proved every element to be one of the two,
            // and R16 raises `expected float, got <kind>` if a proof failed.
            let is_int = self.compute_typed(
                "t",
                Op::KindTest {
                    operand: element.clone(),
                    kind: Kind::Int,
                },
                Type::Bool,
                span,
            );
            let as_float = self.fresh_label();
            let read = self.fresh_label();
            let join = self.fresh_label();
            self.terminate(Terminator::Br {
                cond: is_int,
                then_edge: Edge {
                    target: as_float.clone(),
                    args: Vec::new(),
                },
                else_edge: Edge {
                    target: read.clone(),
                    args: Vec::new(),
                },
                loc,
            });
            self.start(as_float.clone());
            let int = self.compute_typed(
                "unbox.",
                Op::Unbox {
                    operand: element.clone(),
                },
                Type::Int,
                span,
            );
            let converted = self.compute_typed(
                "t",
                Op::Unary {
                    op: IrUnaryOp::I2F,
                    operand: int,
                },
                Type::Float,
                span,
            );
            self.terminate(Terminator::Jump {
                target: join.clone(),
                args: vec![converted],
                loc,
            });
            self.start(read.clone());
            let float =
                self.compute_typed("unbox.", Op::Unbox { operand: element }, Type::Float, span);
            self.terminate(Terminator::Jump {
                target: join.clone(),
                args: vec![float],
                loc,
            });
            self.start(join.clone());
            let number = self.fresh_value("n");
            self.types.insert(number.clone(), Type::Float);
            self.current.params = vec![Param {
                name: number.clone(),
                ty: Type::Float,
            }];
            number
        };
        let added = self.compute_typed(
            "t",
            Op::Binary {
                op: if float {
                    BinaryOp::FAdd
                } else {
                    BinaryOp::IAdd
                },
                lhs: accumulator.clone(),
                rhs: number,
            },
            ty.clone(),
            span,
        );
        let one = self.compute("k", Op::ConstInt(1), span);
        let next = self.compute(
            "t",
            Op::Binary {
                op: BinaryOp::IAdd,
                lhs: index,
                rhs: one,
            },
            span,
        );
        self.terminate(Terminator::Jump {
            target: head.clone(),
            args: vec![next, added],
            loc,
        });
        self.start(exit.clone());
        let sum = self.fresh_value("s");
        self.types.insert(sum.clone(), ty.clone());
        self.current.params = vec![Param {
            name: sum.clone(),
            ty,
        }];
        sum
    }
    /// The arguments of `expr` when it is a call of the built-in `print`
    /// (T27, step 6): the callee is the name, no keyword argument is given,
    /// and no parameter or local of the function, no function of the file and
    /// no module-level binding binds the name. Such a call is the print
    /// service; a call that a binding of the name precedes is a call of that
    /// binding, which [`Builder::call`] decides: through its value when it
    /// holds a function, refused by name otherwise (BIND-7, inside a function
    /// as at the top level).
    pub(super) fn print_call<'e>(&self, expr: &'e Expr) -> Option<&'e [Expr]> {
        let ExprKind::Call {
            callee,
            args,
            kwargs,
        } = &expr.node
        else {
            return None;
        };
        let ExprKind::Name(name) = &callee.node else {
            return None;
        };
        (kwargs.is_empty()
            && name == PRINT
            && !self.env.contains_key(name)
            && !self.is_function_of_file(name)
            && self.module_binding(name).is_none())
        .then_some(args.as_slice())
    }
    /// Emits the print service for the call `expr` of `print` with `args`
    /// (`TYPED_IR.md`, 4.10): the value of the one argument, boxed unless it
    /// is a box already (a `dynamic` value, TYPE_MODEL section 12, step 8),
    /// then `print`, which defines no value. The box carries the location of
    /// the expression boxed and the instruction the `?` (or `print`) token
    /// (`TYPED_IR.md`, 4.13).
    pub(super) fn print(
        &mut self,
        expr: &Expr,
        args: &[Expr],
        script: &mut Script,
    ) -> Result<(), Outside> {
        let [arg] = args else {
            return Err(Outside::new(
                &format!(
                    "a call of `{PRINT}` with {} arguments, where the Typed IR prints one value per instruction",
                    args.len()
                ),
                expr.span,
            ));
        };
        let value = match print_literal(arg) {
            Some(op) => self.compute("k", op, arg.span),
            None => self.expr(arg, script)?,
        };
        // An owner or a reference of the explicit domain is never boxed
        // (V12): the print is refused by name.
        let ty = self.type_of(&value);
        if ty.is_explicit() {
            return Err(Outside::new(
                &format!(
                    "{}, printed: the print service prints a box, and a value of the explicit \
                     memory domain never becomes one",
                    describe_type(&ty)
                ),
                arg.span,
            ));
        }
        let boxed = if self.is_box(&value) {
            value
        } else {
            self.boxed(&value, arg.span)
        };
        self.emit(None, None, Op::Print { operand: boxed }, expr.span);
        // Inside `mem explicit`, the print is a statement that may fail of
        // the ownership body: the analysis builds its error edge.
        if self.explicit {
            script.print(self.lines.position(expr.span.start));
        }
        Ok(())
    }
}
