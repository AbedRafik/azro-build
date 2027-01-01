//! The narrowing of a union that holds `None` (AZ-0208; the decision (568)).
//!
//! `T?` is `Type::Union([T, None])`, a box in the Typed IR as every union is:
//! no form, no service, no verifier rule and no lowering change. `T` is one
//! of the kinds an `unbox` lowers (`int`, `float`, `bool`). The narrowed
//! type lives in the facts of the translation, as a REBINDING of the tested
//! name in each arm of a null test ([`narrow`]) and on the path that is not
//! the null of `??` (`Builder::null_coalesce`); a store is a rebinding too,
//! so it clears a narrowing by itself; a join of two values of a declared
//! name — two of its members, or a member and the union itself — takes the
//! declared union ([`join_type`]), and a module-level binding narrowed on
//! one path alone is read anew after the join ([`read_anew`]): a declared
//! name never becomes `dynamic` at a join. "No result" is decided by
//! [`Returned`] and by the declared result, never read from `Type::None`.
//! This module is the one place that decides.

use azro_ast::{BinOp, Expr, ExprKind, FnDef, Span, TypeExpr};
use azro_ir::{Op, Type, ValueId};

use super::{Builder, ModuleBinding, Outside, describe_type, type_text};

/// A box in the Typed IR: a union, `dynamic` or a function value.
fn is_box(ty: &Type) -> bool {
    matches!(ty, Type::Dynamic | Type::Union(_) | Type::Function)
}

/// The kind `T` of a `T?` of this slice: one an `unbox` lowers. Another
/// kind waits for the lowering of its `unbox`.
fn member(name: &str) -> Option<Type> {
    match name {
        "int" => Some(Type::Int),
        "float" => Some(Type::Float),
        "bool" => Some(Type::Bool),
        _ => None,
    }
}

/// The type of the annotation `written` when it is `T?`: `union(T, none)`.
pub(super) fn annotation(written: &TypeExpr) -> Option<Type> {
    match written {
        TypeExpr::Optional(inner) => match &**inner {
            TypeExpr::Name(name) => member(name).map(nullable),
            _ => None,
        },
        _ => None,
    }
}

/// `T?`: the union of `ty` and the null, in the table order.
pub(super) fn nullable(ty: Type) -> Type {
    Type::Union(vec![ty, Type::None])
}

/// The non-null member `T` of a nullable union `[T, None]`: the predicate
/// every consumer asks. `None` for the null alone, a box, a scalar, and a
/// union that does not hold the null.
pub(super) fn member_of(ty: &Type) -> Option<Type> {
    match ty {
        Type::Union(members) if members.len() == 2 && members[1] == Type::None => {
            Some(members[0].clone())
        }
        _ => None,
    }
}

/// Whether a value of this type may be the null: the null, or a nullable union.
pub(super) fn may_be_null(ty: &Type) -> bool {
    *ty == Type::None || member_of(ty).is_some()
}

/// The name of a nullable union: `int?`; `None` for every other type.
pub(super) fn nullable_name(ty: &Type) -> Option<String> {
    member_of(ty).map(|member| format!("{member}?"))
}

/// The name of a type as a refusal writes it: `int?` for a nullable union,
/// its display otherwise.
pub(super) fn name(ty: &Type) -> String {
    nullable_name(ty).unwrap_or_else(|| ty.to_string())
}

/// The refusal of a use of a value of a nullable type that no test narrowed:
/// the one message, naming the name of the value when it has one.
pub(super) fn refusal(builder: &Builder<'_>, value: &ValueId, span: Span) -> Option<Outside> {
    if builder.unknown.contains(value) {
        return None;
    }
    let ty = builder.type_of(value);
    member_of(&ty)?;
    let named = builder
        .env
        .iter()
        .find(|(_, bound)| *bound == value)
        .map(|(name, _)| name.clone())
        .or_else(|| builder.module_read.get(value).cloned());
    let who = match named {
        Some(name) => format!("the value `{name}`"),
        None => "a value".to_owned(),
    };
    Some(Outside::new(
        &format!(
            "{who}, of type `{}`, which may be null: test it with `is null` or give it a \
             default with `??`",
            name(&ty)
        ),
        span,
    ))
}

/// The type a `let` annotation declares (AZ-0208, the decisions (568) and
/// (574)): `None` without an annotation and for `int`, `string` and `str`,
/// which are admitted and decide nothing, as before; `Some(union(T, none))`
/// for `T?`, at the top level as inside a function. A `T?` of another kind
/// and a nested `int??` are refused by name.
pub(super) fn let_type(written: &Option<TypeExpr>, span: Span) -> Result<Option<Type>, Outside> {
    match written {
        None => Ok(None),
        Some(TypeExpr::Name(name)) if matches!(name.as_str(), "int" | "string" | "str") => Ok(None),
        Some(written @ TypeExpr::Optional(_)) => match annotation(written) {
            Some(declared) => Ok(Some(declared)),
            None => Err(Outside::new(&refused_annotation(written), span)),
        },
        Some(_) => Err(Outside::new(
            "a type annotation other than `int`, `string` and a nullable `int?`",
            span,
        )),
    }
}

/// The refusal of an annotation `T?` the subset does not admit: a kind
/// whose `unbox` is not lowered, or a nested `T??`.
fn refused_annotation(written: &TypeExpr) -> String {
    match written {
        TypeExpr::Optional(inner) if matches!(&**inner, TypeExpr::Name(_)) => format!(
            "an annotation other than `int`, `string` and a nullable `int?`, `float?` or `bool?`: `{}`",
            type_text(written)
        ),
        _ => format!(
            "a nested annotation `{}`: the member of a `T?` is never a `T?`",
            type_text(written)
        ),
    }
}

/// The type the module body publishes for the binding `name` (AZ-0216, the
/// decision (574)): the declared union of a name annotated `T?`, whatever
/// the flow type of its value where the body ends, so that every function
/// reads the binding as `T?`; the type of its value for every other binding,
/// and for a declared name inside a function.
pub(super) fn published(builder: &Builder<'_>, name: &str, value: &ValueId) -> Type {
    builder
        .declared
        .get(name)
        .filter(|_| builder.module_body)
        .cloned()
        .unwrap_or_else(|| builder.type_of(value))
}

/// A read inside a function of a module-level binding annotated `T?`
/// (AZ-0216): the box of its slot is typed the declared union by the facts
/// of the translation, while its row stays `-> dynamic` for the Typed IR and
/// its verifier; the forms of AZ-0208 narrow it and an un-narrowed use is
/// refused by name. The name is declared in the function, as a parameter
/// annotated `T?` is: a join of two members takes the union, and a store of
/// another type is refused. A store is a rebinding in that function alone
/// and writes no slot.
pub(super) fn loaded(
    builder: &mut Builder<'_>,
    name: &str,
    binding: &ModuleBinding,
    loaded: ValueId,
) {
    if member_of(&binding.ty).is_none() {
        return;
    }
    builder.module_read.insert(loaded.clone(), name.to_owned());
    builder.types.insert(loaded, binding.ty.clone());
    builder
        .declared
        .entry(name.to_owned())
        .or_insert_with(|| binding.ty.clone());
}

/// Whether `value` may be stored into the name `name` declared `declared`
/// (rule 5): a member of the declared union, or a box the run time decides;
/// a value of another type is refused by name.
pub(super) fn store_refusal(value: &Type, declared: &Type, binding: &str) -> Option<String> {
    if matches!(declared, Type::Union(members) if members.contains(value)) || is_box(value) {
        return None;
    }
    Some(format!(
        "a value of type `{value}` assigned to `{binding}`, declared `{}`: a `T?` holds a value \
         of type `T` or the null",
        name(declared)
    ))
}

/// A store or a binding of `value` into the declared name `name` of the
/// builder: refused by name when the value is of another type.
pub(super) fn check_stored(
    builder: &Builder<'_>,
    name: &str,
    value: &ValueId,
    span: Span,
) -> Result<(), Outside> {
    match builder.declared.get(name) {
        Some(declared) => store_refusal(&builder.type_of(value), declared, name)
            .map(|message| Err(Outside::new(&message, span)))
            .unwrap_or(Ok(())),
        None => Ok(()),
    }
}

/// A null test on a name, the condition of an `if`, an `elif` or an
/// `unless`: the name, its value when the name is a local of the function
/// ([`Builder::env`]), the member `T` of its nullable type, and whether the
/// test says the null when it holds. A module-level binding annotated `T?`
/// is read anew at each use and is no local: `value` is `None` and
/// [`narrow`] reads it again on the path that is not the null — the module
/// slot is written by the module body alone, so every read of a function
/// gives the same box.
pub(super) struct NullTest {
    pub name: String,
    pub value: Option<ValueId>,
    pub member: Type,
    pub null_when_true: bool,
}

/// The null test `expr` makes on a name whose value is of a nullable type,
/// when it makes one: `name is null`, `is not null`, the literal at either
/// side. Any other condition, a test on a value already narrowed and a test
/// inside parentheses answer `None`: no narrowing (the decision (568),
/// decision 7).
pub(super) fn null_test(builder: &Builder<'_>, expr: &Expr) -> Option<NullTest> {
    let ExprKind::BinOp { left, op, right } = &expr.node else {
        return None;
    };
    if !matches!(op, BinOp::Is | BinOp::IsNot) {
        return None;
    }
    let name = match (&left.node, &right.node) {
        (ExprKind::Name(name), ExprKind::None) => name,
        (ExprKind::None, ExprKind::Name(name)) => name,
        _ => return None,
    };
    let null_when_true = *op == BinOp::Is;
    // A local of the function, or a parameter: its value narrows.
    if let Some(value) = builder.env.get(name) {
        let member = member_of(&builder.type_of(value))?;
        return Some(NullTest {
            name: name.clone(),
            value: Some(value.clone()),
            member,
            null_when_true,
        });
    }
    // A module-level binding annotated `T?` read by a function (AZ-0216).
    let binding = builder.module_binding(name)?;
    let member = member_of(&binding.ty)?;
    Some(NullTest {
        name: name.clone(),
        value: None,
        member,
        null_when_true,
    })
}

/// Rebinds the tested name at the entry of an arm: the null where the test
/// says the null (`const.none`, and the refusals of the null value apply to
/// any operation on it), and ONE `unbox` to `T` where it does not — a check
/// R16 makes that the test already decided. Every use in the arm reads the
/// scalar, typed `T`, without another test. A module-level binding is read
/// anew where it is not the null. The value is recorded as a narrowing
/// ([`Builder::narrowed`]): a join leaves it out where the other path holds
/// no entry for a module-level binding.
pub(super) fn narrow(
    builder: &mut Builder<'_>,
    test: &NullTest,
    null_here: bool,
    span: Span,
) -> Result<(), Outside> {
    if null_here {
        let none = builder.compute("k", Op::ConstNone, span);
        builder.narrowed.insert(none.clone());
        builder.env.insert(test.name.clone(), none);
        return Ok(());
    }
    let operand = match &test.value {
        Some(value) => value.clone(),
        None => {
            let binding = builder
                .module_binding(&test.name)
                .expect("a null test on a module-level binding annotated `T?`");
            builder.module_load(&test.name, &binding, span)
        }
    };
    let unboxed = builder.compute_typed("unbox.", Op::Unbox { operand }, test.member.clone(), span);
    builder.narrowed.insert(unboxed.clone());
    builder.env.insert(test.name.clone(), unboxed);
    Ok(())
}

/// The type of the block parameter of a join for a name declared `declared`
/// (D-U-2; B-9): the declared union when the two paths bind two different
/// values of it — two of its members, or one of its members and the union
/// itself, the box the name holds where no test narrowed it (a parameter,
/// the read of a slot); the scalar side is boxed on its edge by
/// `merge_paths`. A name no annotation declares takes the nullable union
/// one of the two values is: the type it holds at the entry of the branches.
/// A declared name never becomes `dynamic` at such a join. `None` keeps the
/// rule of every join (the common type, else `dynamic`).
pub(super) fn join_type(left: &Type, right: &Type, declared: Option<&Type>) -> Option<Type> {
    let nullable = |ty: &Type| member_of(ty).is_some().then(|| ty.clone());
    let union = declared
        .cloned()
        .or_else(|| nullable(left))
        .or_else(|| nullable(right))?;
    let Type::Union(members) = &union else {
        return None;
    };
    let within = |ty: &Type| *ty == union || members.contains(ty);
    (within(left) && within(right) && left != right).then_some(union)
}

/// The module-level binding `name` annotated `T?` the function declares
/// (AZ-0216): `None` for a local, a parameter, and a binding of another type.
pub(super) fn declared_binding(builder: &Builder<'_>, name: &str) -> Option<ModuleBinding> {
    let binding = builder.module_binding(name)?;
    (member_of(&binding.ty).is_some() && builder.declared.get(name) == Some(&binding.ty))
        .then_some(binding)
}

/// Whether a join leaves the entry `value` of one live path out because it
/// narrows the module-level binding annotated `T?` while the other path is
/// live and holds none (B-9): nothing merges, and the name is read anew
/// after the join, as its declared union — never `dynamic`, never refused
/// as a local of one path. Every read of the slot gives the box the test
/// read, so the narrowing is left out without loss. A store is never left
/// out that way: it rebinds the name in the function alone, and the slot
/// does not hold its value.
pub(super) fn read_anew(builder: &Builder<'_>, value: &ValueId, other_dead: bool) -> bool {
    !other_dead && builder.narrowed.contains(value)
}

/// What a function returns (AZ-0208, the decision (568), decision 2): the
/// marker that separates "no value" from the null value. `Nothing` is the
/// result `none` of the Typed IR, whose `ret` carries no value; a `Value`
/// keeps its value, the null included.
pub(super) enum Returned {
    Nothing,
    Value(Type),
}

impl Returned {
    /// The result the Typed IR writes.
    pub(super) fn ir_type(&self) -> Type {
        match self {
            Self::Nothing => Type::None,
            Self::Value(ty) => ty.clone(),
        }
    }

    /// Whether a `ret` without a value of the function returns `const.none`.
    pub(super) fn is_value(&self) -> bool {
        matches!(self, Self::Value(_))
    }
}

/// The type the result annotation of a function names for the null: `int`
/// and `T?` (`int?` alone is admitted as a result). `None` for no
/// annotation and for every other result.
pub(super) fn declared_result(written: &Option<TypeExpr>) -> Option<Type> {
    match written {
        Some(TypeExpr::Name(name)) if name == "int" => Some(Type::Int),
        Some(written @ TypeExpr::Optional(_)) if matches!(&written, TypeExpr::Optional(inner) if matches!(&**inner, TypeExpr::Name(_))) => {
            annotation(written).filter(|ty| *ty == nullable(Type::Int))
        }
        _ => None,
    }
}

/// What a function returns: a declared nullable result IS the result of the
/// function, whatever its paths return — every `return` was refused by name
/// unless it gives a member; a function that declares another result keeps
/// the rule of its paths: the one type of the values it returns when they
/// agree, and `dynamic` when they differ or when a path ends without a
/// value; a function that declares no result and returns no value, or the
/// null on every path, returns nothing.
pub(super) fn returned(
    def: &FnDef,
    returned: &[Type],
    returned_none: bool,
    falls_off: bool,
) -> Returned {
    if let Some(declared) = declared_result(&def.return_ty).filter(|ty| member_of(ty).is_some()) {
        return Returned::Value(declared);
    }
    let Some(first) = returned.iter().find(|ty| **ty != Type::None).cloned() else {
        return if def.return_ty.is_some() {
            Returned::Value(Type::Dynamic)
        } else {
            Returned::Nothing
        };
    };
    if returned_none || falls_off || returned.iter().any(|ty| *ty != first) {
        return Returned::Value(Type::Dynamic);
    }
    Returned::Value(first)
}

/// The refusal of a `return` of a value of type `value` in the function
/// `function` whose declared result is `declared` (rule 6; the `-> str`
/// rule of AZ-0191 words it): a result that is not nullable refuses the
/// null by name, as a `T?` refuses a value that is neither a member nor a
/// box.
pub(super) fn return_refusal(value: &Type, declared: &Type, function: &str) -> Option<String> {
    let refused = match declared {
        Type::Union(members) => !members.contains(value) && !is_box(value),
        _ => may_be_null(value),
    };
    refused.then(|| {
        format!(
            "`return` of {} in `{function}`, a function annotated `-> {}`: every `return` of the \
             function gives {}",
            describe_type(value),
            name(declared),
            describe_type(declared)
        )
    })
}

/// Whether `ty` is the member `T` of the declared nullable result: a scalar
/// that crosses its `ret` as the box of the union.
pub(super) fn member_returned(value: &Type, declared: &Type) -> bool {
    member_of(declared) == Some(value.clone())
}
