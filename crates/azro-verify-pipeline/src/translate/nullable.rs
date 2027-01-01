//! The narrowing of a union that holds `None` (AZ-0208; the decision (568)).
//!
//! `T?` is `Type::Union([T, None])`, a box in the Typed IR as every union is:
//! no form, no service, no verifier rule and no lowering change. `T` is one
//! of the kinds an `unbox` lowers (`int`, `float`, `bool`). The narrowed
//! type lives in the facts of the translation, as a REBINDING of the tested
//! name in each arm of a null test ([`narrow`]) and on the path that is not
//! the null of `??` (`Builder::null_coalesce`); a store is a rebinding too,
//! so it clears a narrowing by itself; a join of two members of a declared
//! name takes the declared union ([`join_type`]). "No result" is decided by
//! [`Returned`] and by the declared result, never read from `Type::None`.
//! This module is the one place that decides.

use azro_ast::{BinOp, Expr, ExprKind, FnDef, Span, TypeExpr};
use azro_ir::{Op, Type, ValueId};

use super::{Builder, Outside, describe_type, type_text};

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
        .map(|(name, _)| name.clone());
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

/// The type a `let` annotation declares (the decision (568), decisions 4, 5
/// and 9): `None` without an annotation and for `int`, `string` and `str`,
/// which are admitted and decide nothing, as before; `Some(union(T, none))`
/// for `T?`. A `T?` of another kind, a nested `int??` and any other
/// annotation are refused by name, and a module-level binding annotated
/// `T?` is refused until a function can narrow what it reads.
pub(super) fn let_type(
    written: &Option<TypeExpr>,
    module_body: bool,
    span: Span,
) -> Result<Option<Type>, Outside> {
    match written {
        None => Ok(None),
        Some(TypeExpr::Name(name)) if matches!(name.as_str(), "int" | "string" | "str") => Ok(None),
        Some(written @ TypeExpr::Optional(inner)) => {
            let declared = annotation(written);
            if declared.is_none() {
                // A `T?` of another kind, or a nested `int??`: refused by name.
                return Err(Outside::new(&refused_annotation(inner, written), span));
            }
            if module_body {
                return Err(Outside::new(
                    &format!(
                        "a module-level binding annotated `{}`: a function reads it without a \
                         narrowing",
                        type_text(written)
                    ),
                    span,
                ));
            }
            Ok(declared)
        }
        Some(_) => Err(Outside::new(
            "a type annotation other than `int`, `string` and a nullable `int?`",
            span,
        )),
    }
}

/// The refusal of an annotation `T?` the subset does not admit: a kind
/// whose `unbox` is not lowered, or a nested `T??`.
fn refused_annotation(inner: &TypeExpr, written: &TypeExpr) -> String {
    if matches!(inner, TypeExpr::Name(_)) {
        format!(
            "an annotation other than `int`, `string` and a nullable `int?`, `float?` or `bool?`: `{}`",
            type_text(written)
        )
    } else {
        format!(
            "a nested annotation `{}`: the member of a `T?` is never a `T?`",
            type_text(written)
        )
    }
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
/// `unless`: the name, its box, the member `T` of its nullable type, and
/// whether the test says the null when it holds.
pub(super) struct NullTest {
    pub name: String,
    pub value: ValueId,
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
    let value = builder.env.get(name)?.clone();
    let member = member_of(&builder.type_of(&value))?;
    Some(NullTest {
        name: name.clone(),
        value,
        member,
        null_when_true: *op == BinOp::Is,
    })
}

/// Rebinds the tested name at the entry of an arm: the null where the test
/// says the null (`const.none`, and the refusals of the null value apply to
/// any operation on it), and ONE `unbox` to `T` where it does not — a check
/// R16 makes that the test already decided. Every use in the arm reads the
/// scalar, typed `T`, without another test.
pub(super) fn narrow(
    builder: &mut Builder<'_>,
    test: &NullTest,
    null_here: bool,
    span: Span,
) -> Result<(), Outside> {
    if null_here {
        let none = builder.compute("k", Op::ConstNone, span);
        builder.env.insert(test.name.clone(), none);
        return Ok(());
    }
    let unboxed = builder.compute_typed(
        "unbox.",
        Op::Unbox {
            operand: test.value.clone(),
        },
        test.member.clone(),
        span,
    );
    builder.raising = true;
    builder.env.insert(test.name.clone(), unboxed);
    Ok(())
}

/// The type of the block parameter of a join for a name declared `declared`
/// (D-U-2): the declared union when the two paths bind two of its members,
/// the scalar side boxed on its edge by `merge_paths`; `None` keeps the rule
/// of every join (the common type, else `dynamic`).
pub(super) fn join_type(left: &Type, right: &Type, declared: Option<&Type>) -> Option<Type> {
    let declared = declared?;
    if matches!(declared, Type::Union(members) if members.contains(left) && members.contains(right))
        && left != right
    {
        return Some(declared.clone());
    }
    None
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
