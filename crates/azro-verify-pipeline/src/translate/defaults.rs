//! The default value of a parameter and the keyword argument at a call
//! (AZ-0167; the decision (527)).
//!
//! A parameter with a default makes its function open. At a call a missing
//! argument takes its default, evaluated at the call as the interpreter did
//! (`call_function`): every argument expression first, the positional ones
//! in order then the keyword ones in source order, in the caller; then each
//! parameter in order, a default being evaluated there and then, in the
//! scope of the function, where the parameters before it are bound. A
//! keyword argument binds its parameter by name.
//!
//! The dynamic entry of the backend binds the positional arguments alone and
//! its runtime writes no default, so the translation binds the arguments
//! itself: [`bind`] decides, in the order of the checks of the interpreter,
//! where each parameter takes its value ([`Source`]) and refuses a call by
//! name. A default is evaluated by a function of the module that the
//! definition creates, `<default of p in f>` ([`Signature::helper`]): its
//! result is the default expression, read where the default is written, and
//! its parameters are what the default reads among the parameters before
//! `p`, then among the names a lambda captures. The call site calls it by
//! name, after every argument is evaluated.

use std::collections::HashMap;

use azro_ast::{Expr, FnDef, Param as AstParam, Span, Spanned, StmtKind, TypeExpr};
use azro_ir::{FnName, Op, Param, Type, ValueId};

use super::{
    Builder, Collection, ExprKind, MEM_MANAGED, Outside, Refusal, Script, describe_type,
    translate_in, uses_of_expression,
};

/// The parameters of a function whose calls the translation binds: a function
/// of the file, a method, or a lambda. A parameter with a default makes the
/// function open ([`Signature::is_open`]).
#[derive(Debug, Clone, PartialEq)]
pub(super) struct Signature {
    /// The parameters as written, in source order: each keeps its default.
    pub params: Vec<AstParam>,
    /// The type of each parameter in the Typed IR.
    pub types: Vec<Type>,
    /// The names a lambda captures, with the type of each, in the order its
    /// environment holds them; empty for a function of the file.
    pub captures: Vec<(String, Type)>,
    /// For each parameter, the arguments of the helper of its default, in
    /// their order; `None` for a parameter without a default.
    pub defaults: Vec<Option<Vec<Taken>>>,
}

/// An argument of the helper of a default: the value of a parameter before
/// the defaulted one, or of a name the lambda captures.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Taken {
    /// The parameter at that index of the signature.
    Parameter(usize),
    /// The name at that index of the captures of the signature.
    Captured(usize),
}

impl Signature {
    /// The signature of the parameters `params`, of type `types` in the
    /// Typed IR, of a function that captures `captures`: the helper of a
    /// default takes what the default reads among the parameters before it,
    /// then among the captures.
    pub fn new(
        params: &[AstParam],
        types: impl IntoIterator<Item = Type>,
        captures: Vec<(String, Type)>,
    ) -> Self {
        let defaults = params
            .iter()
            .enumerate()
            .map(|(index, param)| {
                let default = param.default.as_ref()?;
                let read = uses_of_expression(default).0;
                let mut takes: Vec<Taken> = params[..index]
                    .iter()
                    .enumerate()
                    .filter(|(_, before)| read.contains(&before.name))
                    .map(|(at, _)| Taken::Parameter(at))
                    .collect();
                takes.extend(
                    captures
                        .iter()
                        .enumerate()
                        .filter(|(_, (name, _))| read.contains(name))
                        .map(|(at, _)| Taken::Captured(at)),
                );
                Some(takes)
            })
            .collect();
        let types: Vec<Type> = types.into_iter().collect();
        debug_assert_eq!(types.len(), params.len(), "one Typed IR type per parameter");
        Self {
            params: params.to_vec(),
            types,
            captures,
            defaults,
        }
    }

    /// The name of the function that evaluates the default of the parameter
    /// at `index` of the function `function`: `<default of p in f>`.
    pub fn helper_name(&self, function: &str, index: usize) -> FnName {
        FnName::new(format!(
            "<default of {} in {function}>",
            self.params[index].name
        ))
    }

    /// The function that evaluates the default of the parameter at `index` of
    /// the function `function`, with its parameters of the Typed IR, and the
    /// position of the default. The result type is the one of the default
    /// expression: the call site refuses a value the parameter cannot take,
    /// as the verifier of the Typed IR would, by name.
    pub fn helper(&self, function: &str, index: usize) -> (FnDef, Vec<Param>, Span) {
        let param = &self.params[index];
        let default = param
            .default
            .clone()
            .expect("a defaulted parameter has its helper");
        let takes = self.defaults[index]
            .clone()
            .expect("a defaulted parameter has its helper");
        let mut params = Vec::new();
        let mut ir = Vec::new();
        for taken in takes {
            match taken {
                Taken::Parameter(at) => {
                    let before = &self.params[at];
                    params.push(AstParam {
                        name: before.name.clone(),
                        ty: before.ty.clone(),
                        default: None,
                    });
                    ir.push(Param {
                        name: ValueId::new(format!("{}.p", before.name)),
                        ty: self.types[at].clone(),
                    });
                }
                Taken::Captured(at) => {
                    let (name, ty) = &self.captures[at];
                    params.push(AstParam {
                        name: name.clone(),
                        ty: None,
                        default: None,
                    });
                    ir.push(Param {
                        name: ValueId::new(format!("{name}.p")),
                        ty: ty.clone(),
                    });
                }
            }
        }
        let def = FnDef {
            name: self.helper_name(function, index).as_str().to_owned(),
            params,
            // A default of a parameter annotated `T?` is declared `T?` too
            // (AZ-0208): `= null` returns the null on purpose.
            return_ty: match &self.params[index].ty {
                Some(written @ TypeExpr::Optional(_)) => Some(written.clone()),
                _ => None,
            },
            body: vec![Spanned::new(
                StmtKind::Return(Some(default.clone())),
                default.span,
            )],
            is_async: false,
            mem_explicit: None,
            contracts: Vec::new(),
        };
        (def, ir, default.span)
    }
}

/// Where a parameter of a call takes its value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum Source {
    /// The positional argument at that index.
    Positional(usize),
    /// The keyword argument at that index of the written ones.
    Keyword(usize),
    /// The default of the parameter at that index.
    Default(usize),
}

/// The refusal of a call by name: its message and the position of the
/// construct it names, the call itself when `None`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct BindingRefusal {
    pub message: String,
    pub span: Option<Span>,
}

/// Binds the arguments of a call of `signature` that gives `argc` positional
/// arguments and the keyword arguments `kwargs`, in the order of the checks
/// of the interpreter: more positional arguments than parameters, a keyword
/// argument that names no parameter, a parameter that receives a value by
/// position and by name, then each parameter in order; one without argument
/// and without default is a wrong count. A keyword argument given twice is
/// refused by the parser. `callee` names the call in the refusals of the
/// translation and `name` the function in the texts of the interpreter.
pub(super) fn bind(
    signature: &Signature,
    callee: &str,
    name: &str,
    argc: usize,
    kwargs: &[(String, Span)],
) -> Result<Vec<Source>, BindingRefusal> {
    let count = |given: usize| BindingRefusal {
        message: format!(
            "a call of {callee} with {given} argument{}, which takes {}",
            if given == 1 { "" } else { "s" },
            signature.params.len()
        ),
        span: None,
    };
    if argc > signature.params.len() {
        return Err(count(argc));
    }
    for (keyword, span) in kwargs {
        if !signature.params.iter().any(|param| &param.name == keyword) {
            return Err(BindingRefusal {
                message: format!(
                    "a call of {callee} whose keyword argument `{keyword}` names no parameter: \
                     {name}() got an unexpected keyword argument '{keyword}'"
                ),
                span: Some(*span),
            });
        }
    }
    for param in &signature.params[..argc] {
        if let Some((_, span)) = kwargs.iter().find(|(keyword, _)| keyword == &param.name) {
            return Err(BindingRefusal {
                message: format!(
                    "a call of {callee} that gives `{}` twice, by position and by name: \
                     {name}() got multiple values for argument '{}'",
                    param.name, param.name
                ),
                span: Some(*span),
            });
        }
    }
    signature
        .params
        .iter()
        .enumerate()
        .map(|(index, param)| {
            if index < argc {
                return Ok(Source::Positional(index));
            }
            if let Some(at) = kwargs
                .iter()
                .position(|(keyword, _)| keyword == &param.name)
            {
                return Ok(Source::Keyword(at));
            }
            if signature.defaults[index].is_some() {
                return Ok(Source::Default(index));
            }
            Err(count(argc + kwargs.len()))
        })
        .collect()
}

/// Whether an argument of type `value` reaches a parameter of type `param`
/// at a call: the rule V2 of the Typed IR, as far as the translation applies
/// it, so that what the verifier would refuse is refused by name. A `dynamic`
/// parameter is a collection: a bare scalar argument stays with the verifier
/// (q7b of the review of the lists), and a `dynamic` argument is a box the
/// lowering unboxes to a scalar through R16 or the string analysis admits for
/// `str`. At a call through a value (`boxed`) the service receives boxes and
/// the entry unboxes a scalar parameter through R16 without a check, so the
/// types must agree.
pub(super) fn reaches(value: &Type, param: &Type, boxed: bool) -> bool {
    if boxed {
        return compatible(value, param);
    }
    *param == Type::Dynamic || *value == Type::Dynamic || compatible(value, param)
}

/// Whether a default of type `value` reaches a parameter of type `param`: an
/// argument does ([`reaches`]), and a collection receives a box, as the
/// verifier asks of an argument; a call through a value boxes the default.
pub(super) fn default_reaches(value: &Type, param: &Type, boxed: bool) -> bool {
    reaches(value, param, boxed) && (boxed || *param != Type::Dynamic || is_box(value))
}

/// The compatibility of an argument with its parameter in the verifier of
/// the Typed IR (V2).
fn compatible(source: &Type, target: &Type) -> bool {
    if source == target || *target == Type::Dynamic {
        return true;
    }
    match (source, target) {
        (Type::Union(members), _) => members.iter().all(|member| compatible(member, target)),
        (_, Type::Union(members)) => members.iter().any(|member| compatible(source, member)),
        _ => false,
    }
}

/// A box: `union(...)`, `dynamic` or a `function` value.
fn is_box(ty: &Type) -> bool {
    matches!(ty, Type::Union(_) | Type::Dynamic | Type::Function)
}

/// A function whose call the translation binds by its signature.
pub(super) struct Callee<'s> {
    /// Its signature.
    pub signature: &'s Signature,
    /// The name of its function of the module: the helpers of its defaults
    /// are named by it.
    pub function: &'s str,
    /// How a refusal of the translation names a call of it.
    pub what: String,
    /// Its name in the texts of the interpreter: the method alone for a
    /// lifted method, `<lambda>` for a lifted lambda.
    pub name: String,
    /// Whether the call hands boxes to a function value: its entry unboxes a
    /// scalar parameter through R16, so the types must agree.
    pub boxed: bool,
    /// How the first parameter, `self`, takes its value.
    pub receiver: Receiver,
}

/// How the first parameter of a method, `self`, takes its value at a call.
#[derive(Debug, Clone)]
pub(super) enum Receiver {
    /// It is written first among the arguments (`K.m(obj, ...)`).
    Written,
    /// The call hands it the instance it is called on (`p.m(...)`).
    Instance(ValueId),
    /// A construction: the service builds the instance, which no call sees.
    Constructed,
}

impl Callee<'_> {
    /// The function `callee` of the file, called through a value when
    /// `boxed`, whose receiver is written among its arguments.
    pub fn written<'s>(
        signature: &'s Signature,
        function: &'s str,
        what: String,
        boxed: bool,
    ) -> Callee<'s> {
        let name = plain_name(function);
        Callee {
            signature,
            function,
            what,
            name,
            boxed,
            receiver: Receiver::Written,
        }
    }
}

impl<'s> Callee<'s> {
    /// The constructor of a class: `self` is the instance the service builds.
    pub fn constructed(signature: &'s Signature, function: &'s str, what: String) -> Callee<'s> {
        let name = plain_name(function);
        Callee {
            signature,
            function,
            what,
            name,
            boxed: true,
            receiver: Receiver::Constructed,
        }
    }

    /// The method `function` called on `instance`: `self` is the instance.
    pub fn on(
        signature: &'s Signature,
        function: &'s str,
        what: String,
        instance: ValueId,
    ) -> Callee<'s> {
        let name = plain_name(function);
        Callee {
            signature,
            function,
            what,
            name,
            boxed: true,
            receiver: Receiver::Instance(instance),
        }
    }
}

/// The name the interpreter wrote for the function `function`: the method
/// alone for a lifted method (`m` for `<class K>.m`), `<lambda>` for a
/// lifted lambda, the name alone for a nested function lifted (`inner` for
/// `<fn inner 2:5>`), the name of any other function.
pub(super) fn plain_name(function: &str) -> String {
    if function.starts_with("<lambda") {
        return "<lambda>".to_owned();
    }
    if let Some(rest) = function.strip_prefix("<fn ")
        && let Some(at) = rest.rfind(' ')
    {
        return rest[..at].to_owned();
    }
    if let Some(at) = function.rfind('.')
        && function.starts_with("<class ")
    {
        return function[at + 1..].to_owned();
    }
    function.to_owned()
}

/// The refusal of an argument at `number` of a call of `what`, a value of
/// type `value` for a parameter of type `param`: the text of a type error
/// of the interpreter.
pub(super) fn argument_refusal(what: &str, number: usize, value: &Type, param: &Type) -> String {
    format!(
        "argument {number} of {what}, a {value} for a parameter of type {param}: expected {param}, got {value}"
    )
}

/// How [`Builder::bound_values`] translates one argument expression: the
/// builder, the expression, the index of the parameter it binds and the
/// script.
pub(super) type Evaluate<'a, 's> =
    &'s mut dyn FnMut(&mut Builder<'a>, &Expr, usize, &mut Script) -> Result<ValueId, Outside>;

impl<'a> Builder<'a> {
    /// `fn.ref @f`: the function value of the function `callee` (AZ-0066,
    /// slice 1), which [`Builder::function_of`] then names.
    pub(super) fn function_value(&mut self, callee: &str, span: Span) -> ValueId {
        let value = self.compute_typed(
            "f",
            Op::FnRef {
                callee: FnName::new(callee.to_owned()),
            },
            Type::Function,
            span,
        );
        self.function_of.insert(value.clone(), callee.to_owned());
        value
    }

    /// The signature of the function `function` of the module whose call the
    /// translation binds: a lambda a translation registered, a function of
    /// the top level, or a method.
    pub(super) fn signature_of(&self, function: &str) -> Option<Signature> {
        self.classes.and_then(|classes| {
            classes
                .lambda(function)
                .or_else(|| classes.signature(function).cloned())
                .or_else(|| classes.method_signature(&FnName::new(function.to_owned())))
        })
    }

    /// The function whose value `callee` is and its signature, when the
    /// translation knows the function ([`Builder::function_of`]).
    pub(super) fn function_of_value(&self, callee: &ValueId) -> Option<(String, Signature)> {
        let function = self.function_of.get(callee)?;
        let signature = self.signature_of(function)?;
        Some((function.clone(), signature))
    }

    /// The constructor of the class `class`: the name of its function of the
    /// module and its signature, `self` first; `None` for a class without
    /// one.
    pub(super) fn constructor(&self, class: &str) -> Option<(String, Signature)> {
        let function = self
            .classes
            .and_then(|classes| classes.method(class, "__init__"))?
            .as_str()
            .to_owned();
        let signature = self.signature_of(&function)?;
        Some((function, signature))
    }

    /// Whether a call of the name `name` binds its keyword arguments by the
    /// signature of its callee: a function of the file, a constructor with
    /// parameters, or a function value whose function the translation knows.
    /// Any other call with a keyword argument is refused by name, as before.
    pub(super) fn binds_keyword_arguments(&self, name: &str) -> bool {
        let signature = if let Some(value) = self.env.get(name) {
            match self.class_boxes.get(value) {
                Some(class) => self.constructor(class).map(|(_, signature)| signature),
                None if self.type_of(value) == Type::Function => self
                    .function_of_value(value)
                    .map(|(_, signature)| signature),
                None => None,
            }
        } else if let Some(binding) = self.module_binding(name) {
            match (binding.collection, binding.class.as_deref()) {
                (Some(Collection::Class), Some(class)) => {
                    self.constructor(class).map(|(_, signature)| signature)
                }
                (_, Some(function)) if binding.ty == Type::Function => self.signature_of(function),
                _ => None,
            }
        } else {
            self.classes
                .and_then(|classes| classes.signature(name).cloned())
        };
        signature.is_some()
    }

    /// The values of the parameters of a call of `callee` that gives the
    /// positional arguments `args` and the keyword arguments `kwargs`
    /// (AZ-0167). The positional arguments, then the keyword ones in source
    /// order, are translated by `evaluate`, which receives the index of the
    /// parameter each binds; then each default the call needs is evaluated
    /// by its helper, in the order of the parameters, after the parameters
    /// before it are bound. The value of `self` is not among the values: the
    /// service of the call hands it. A refusal is by name ([`bind`]).
    pub(super) fn bound_values(
        &mut self,
        callee: &Callee,
        args: &[Expr],
        kwargs: &[(String, Expr)],
        span: Span,
        script: &mut Script,
        evaluate: Evaluate<'a, '_>,
    ) -> Result<Vec<ValueId>, Outside> {
        let count = callee.signature.params.len();
        // The written arguments bind the parameters after `self`.
        let written = usize::from(!matches!(callee.receiver, Receiver::Written));
        let keywords: Vec<(String, Span)> = kwargs
            .iter()
            .map(|(keyword, value)| (keyword.clone(), value.span))
            .collect();
        let sources = bind(
            callee.signature,
            &callee.what,
            &callee.name,
            args.len() + written,
            &keywords,
        )
        .map_err(|refusal| Outside::new(&refusal.message, refusal.span.unwrap_or(span)))?;
        let parameter_of_keyword: Vec<usize> = (0..kwargs.len())
            .map(|at| {
                sources
                    .iter()
                    .position(|source| *source == Source::Keyword(at))
                    .expect("a keyword argument binds its parameter")
            })
            .collect();
        let mut values: Vec<Option<ValueId>> = vec![None; count];
        if let Receiver::Instance(instance) = &callee.receiver {
            values[0] = Some(instance.clone());
        }
        for (at, arg) in args.iter().enumerate() {
            values[written + at] = Some(evaluate(self, arg, written + at, script)?);
        }
        for (at, (_, value)) in kwargs.iter().enumerate() {
            let param = parameter_of_keyword[at];
            values[param] = Some(evaluate(self, value, param, script)?);
        }
        for param in written..count {
            if sources[param] == Source::Default(param) {
                values[param] = Some(self.default_value(callee, param, &values, span, script)?);
            }
        }
        Ok(values
            .into_iter()
            .skip(written)
            .map(|value| value.expect("every parameter takes a value"))
            .collect())
    }

    /// The default of the parameter at `index` of a call of `callee`
    /// (AZ-0167): the call of its helper with the values the default reads,
    /// the parameters before it among `values` and the names the lambda
    /// captures as the call sees them. The helper is translated here for its
    /// result type, as the definition translated it: its refusal, by name,
    /// is the refusal of the default expression. The default reaches the
    /// parameter as an argument does, and a collection as a box
    /// ([`default_reaches`]).
    fn default_value(
        &mut self,
        callee: &Callee,
        index: usize,
        values: &[Option<ValueId>],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let (def, params, at) = callee.signature.helper(callee.function, index);
        let helper = FnName::new(def.name.clone());
        let translated = translate_in(
            &def,
            at,
            params,
            &self.callees,
            self.results,
            self.provisional,
            self.lines,
            false,
            &self.dict_callees,
            &HashMap::new(),
            self.imports,
            self.units,
            self.module_bindings,
            None,
            self.classes,
        )
        .map_err(|refusal| match refusal {
            Refusal::Outside(outside) => outside,
            Refusal::Ownership(_) => {
                unreachable!("the helper of a default is never under the modifier")
            }
        })?;
        // A default value may call a function of another unit (AZ-0306).
        self.declarations.extend(translated.declarations);
        let result = translated.function.result;
        let param = &callee.signature.params[index].name;
        let expected = &callee.signature.types[index];
        if !default_reaches(&result, expected, callee.boxed) {
            return Err(Outside::new(
                &format!(
                    "the default value of the parameter `{param}` of {}, a {result} for a parameter \
                     of type {expected}: expected {expected}, got {result}",
                    callee.what
                ),
                span,
            ));
        }
        if self.explicit && matches!(result, Type::Dynamic | Type::Union(_)) {
            return Err(Outside::new(
                &format!(
                    "the default value of the parameter `{param}` of {}, a boxed value: the call of the \
                     function that evaluates the default inside a `mem explicit` function may put a \
                     managed object on the call path ({MEM_MANAGED})",
                    callee.what
                ),
                span,
            ));
        }
        let takes = callee.signature.defaults[index]
            .clone()
            .expect("a defaulted parameter has its helper");
        let mut args = Vec::with_capacity(takes.len());
        let mut read = Vec::new();
        for taken in takes {
            match taken {
                Taken::Parameter(at) => {
                    let Some(value) = values[at].clone() else {
                        return Err(Outside::new(
                            &format!(
                                "the default value of the parameter `{param}` of {}, which reads \
                                 `self`, the instance the construction builds: the default of a \
                                 constructor that reads `self` waits for a later slice",
                                callee.what
                            ),
                            span,
                        ));
                    };
                    args.push(value);
                }
                Taken::Captured(at) => {
                    let name = &callee.signature.captures[at].0;
                    let Some(value) = self.env.get(name).cloned() else {
                        return Err(Outside::new(
                            &format!(
                                "a call of {} whose default value of the parameter `{param}` reads \
                                 `{name}`, which the call does not see: the default of a lambda is \
                                 evaluated where the call stands, and `{name}` is a name of the \
                                 function whose arrow it follows",
                                callee.what
                            ),
                            span,
                        ));
                    };
                    if self.holds_a_place(name) {
                        read.push(name.clone());
                    }
                    args.push(value);
                }
            }
        }
        // The ownership fact of the call of the helper (AZ-0145), after the
        // reads of its arguments.
        script.call(helper.as_str(), read, self.lines.position(span.start));
        // The helper may change the elements of a list it receives.
        self.call_takes_lists(&args);
        let value = self.compute_typed(
            "t",
            Op::Call {
                callee: helper,
                args,
                catch: None,
            },
            result,
            span,
        );
        // A call through a value hands boxes to the service.
        Ok(if callee.boxed && !self.is_box(&value) {
            self.boxed(&value, span)
        } else {
            value
        })
    }

    /// The arguments of a call of the function of the file `callee` bound by
    /// its signature, and the locals its argument expressions read by their
    /// name alone (the ownership fact of the call, AZ-0145). An argument is
    /// checked as the fragment checks it: a list for a parameter annotated
    /// `dict` (P11 of VERIFY-52), a value of the explicit domain, and a type
    /// the parameter cannot take ([`reaches`]), each refused by name at the
    /// argument.
    pub(super) fn bound_call(
        &mut self,
        callee: &Callee,
        args: &[Expr],
        kwargs: &[(String, Expr)],
        span: Span,
        script: &mut Script,
    ) -> Result<(Vec<ValueId>, Vec<String>), Outside> {
        let mut read = Vec::new();
        let mut evaluate = |this: &mut Self,
                            expr: &Expr,
                            position: usize,
                            script: &mut Script|
         -> Result<ValueId, Outside> {
            let value = this.expr(expr, script)?;
            let function = callee.function;
            // P11 of VERIFY-52 (AZ-0099, TYPES-19): a list the translation
            // knows is no argument of a parameter annotated `dict`.
            if this.is_list(&value)
                && this
                    .dict_params
                    .get(function)
                    .and_then(|params| params.get(position))
                    == Some(&true)
            {
                return Err(Outside::new(
                    &format!(
                        "argument {} of `{function}`, a list for a parameter annotated `dict`: \
                         expected dict, got list",
                        position + 1
                    ),
                    expr.span,
                ));
            }
            let ty = this.type_of(&value);
            // AZ-0145, section 3.6, rule 4: an owner or a reference is no
            // argument of a call in this slice.
            if ty.is_explicit() {
                return Err(Outside::new(
                    &format!(
                        "{}, as an argument of the call of `{function}`: a value of the explicit \
                         memory domain does not cross a function boundary",
                        describe_type(&ty)
                    ),
                    expr.span,
                ));
            }
            let expected = &callee.signature.types[position];
            if !reaches(&ty, expected, false) {
                return Err(Outside::new(
                    &argument_refusal(&callee.what, position + 1, &ty, expected),
                    expr.span,
                ));
            }
            // A box given to a parameter annotated `str` (AZ-0140, AZ-0324):
            // the callee reads the parameter as a string box, and only the
            // string analysis of the Typed IR proves the argument one on
            // every edge. Decided when the function is built, as the
            // lowering decides it.
            if expected == &Type::Str && this.is_box(&value) {
                this.note_string_argument(value.clone(), position + 1, &callee.what, expr.span);
            }
            // A scalar argument of a parameter annotated `T?` crosses as the
            // box of the union (AZ-0208): the parameter is a box.
            let value = match super::nullable::member_of(expected) {
                Some(member) if ty == member && !this.unknown.contains(&value) => {
                    this.boxed_as(&value, expected.clone(), expr.span)
                }
                _ => value,
            };
            if let ExprKind::Name(binding) = &expr.node
                && this.holds_a_place(binding)
            {
                read.push(binding.clone());
            }
            Ok(value)
        };
        let values = self.bound_values(callee, args, kwargs, span, script, &mut evaluate)?;
        Ok((values, read))
    }

    /// The value of an argument of a call through a function value, of a
    /// method on an instance or of a construction (AZ-0066, AZ-0158), before
    /// its box and after: the box as the form gives it, for
    /// [`Self::bound_values`]. A value of the explicit domain crosses no
    /// boundary; an argument whose type the parameter cannot take is refused
    /// by name ([`reaches`]): the entry unboxes a scalar parameter through
    /// R16 without a check of the box.
    pub(super) fn boxed_argument(
        &mut self,
        expr: &Expr,
        param: usize,
        script: &mut Script,
        callee: &Callee,
        what: &str,
    ) -> Result<(ValueId, ValueId), Outside> {
        let raw = self.element(expr, script)?;
        let ty = self.type_of(&raw);
        if ty.is_explicit() {
            return Err(Outside::new(
                &format!(
                    "{}, as an argument of {what}: a value of the explicit memory domain does \
                     not cross a function boundary",
                    describe_type(&ty)
                ),
                expr.span,
            ));
        }
        let expected = &callee.signature.types[param];
        if !reaches(&ty, expected, true) {
            return Err(Outside::new(
                &argument_refusal(&callee.what, param + 1, &ty, expected),
                expr.span,
            ));
        }
        let value = if self.is_box(&raw) {
            raw.clone()
        } else {
            self.boxed(&raw, expr.span)
        };
        Ok((raw, value))
    }
}
