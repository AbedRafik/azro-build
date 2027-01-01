//! The signature of a function: its parameters in the Typed IR
//! ([`check_signature`], [`lambda_parameter`], [`implicit_parameters`]) and the
//! stub of a function whose body is outside the fragment ([`stub`]). It hands
//! `check_signature`, `implicit_parameters` and `stub` to the crate and
//! `lambda_parameter` to the translation; it reads no field of `Builder`.

use std::collections::BTreeSet;

use azro_ast::{FnDef, Span, TypeExpr};
use azro_ir::{Block, FnName, Function, Instruction, Label, Op, Param, Terminator, Type, ValueId};

use super::{MEM_MANAGED, explicit_type, managed_refusal, nullable, uses_of};
use crate::Outside;
use crate::lines::Lines;

/// Checks the signature of `def` and returns its parameters of the IR: every
/// parameter is annotated `int`, `str`, `list` or `dict`, or has no
/// annotation (decision D0025, extended to `list` by AZ-0099, slice 4c, to
/// `dict` by slice 4d and to `str` by AZ-0140), and the return type is `int`,
/// `list`, `dict` or absent. A parameter with a default value is admitted by
/// the native entry (AZ-0167: a call binds its arguments by the signature,
/// the pre-scan of `Classes` keeps); the verification refuses it by name in
/// [`translate_in`] (D0025, condition 3). A parameter annotated
/// `list` or `dict` is a box of `dynamic` type that the translation knows to
/// be a list or a dict: the handle of the collection stays the caller's
/// (D-C10). A parameter annotated `str` is of type `str`: its argument
/// crosses as a box, a static string or a built string the caller owns (the
/// contract of a built string across a function boundary), and the verifier
/// and the lowering admit a `dynamic` argument there only when the string
/// analysis of the caller proves it a string box on every edge; the
/// verification refuses it in [`translate_in`], which keeps the parameters
/// of its fragment. A parameter annotated with another type takes the
/// function out of the fragment; an owner or a reference of the explicit
/// domain never crosses a function boundary (AZ-0145, section 3.6, rule 3).
/// A parameter annotated `str`, `list` or `dict` is refused in a `mem
/// explicit` function: the function holds owners and references alone
/// (AZ-0145; VERIFY-49, F3).
pub fn check_signature(def: &FnDef, span: Span) -> Result<Vec<Param>, Outside> {
    // A parameter the body calls is a function (AZ-0066, slice 1): the
    // arguments decide nothing about its type, and a call of it is a call
    // through a value, which the runtime checks. An explicit function holds
    // no function value, so its parameters stay as they were.
    let called = if def.mem_explicit.is_none() {
        uses_of(&def.body).1
    } else {
        BTreeSet::new()
    };
    let returns = match &def.return_ty {
        None => true,
        // `-> str` returns a string box the caller owns (AZ-0191, the
        // decision (544)); `float`, `bool` and every other stay outside.
        Some(TypeExpr::Name(name)) => {
            matches!(name.as_str(), "int" | "list" | "dict" | "str")
        }
        // A nullable result `int?` returns the null on purpose (AZ-0208).
        Some(written @ TypeExpr::Optional(_)) => {
            nullable::declared_result(&Some(written.clone())).is_some()
        }
        Some(_) => false,
    };
    if !returns {
        let explicit = def.return_ty.as_ref().and_then(explicit_type);
        return Err(Outside::new(
            &match explicit {
                Some(what) => format!(
                    "a return type other than `int`, `list`, `dict` and `str`: {what} of the explicit memory domain, which does not cross a function boundary"
                ),
                None => "a return type other than `int`, `list`, `dict` and `str`".to_owned(),
            },
            span,
        ));
    }
    def.params
        .iter()
        .map(|param| {
            let typed = match &param.ty {
                None => true,
                Some(TypeExpr::Name(name)) => {
                    name == "int" || name == "list" || name == "dict" || name == "str"
                }
                // A parameter annotated `T?` takes `T` or the null (AZ-0208).
                Some(written @ TypeExpr::Optional(_)) => nullable::annotation(written).is_some(),
                Some(_) => false,
            };
            if !typed {
                let explicit = param.ty.as_ref().and_then(explicit_type);
                return Err(Outside::new(
                    &match explicit {
                        Some(what) => format!(
                            "the parameter `{}`, annotated with {what} of the explicit memory domain, \
                             which does not cross a function boundary",
                            param.name
                        ),
                        None => format!(
                            "the parameter `{}`, which is annotated with a type other than `int`, `str`, `list` and `dict`",
                            param.name
                        ),
                    },
                    span,
                ));
            }
            // A parameter annotated `list` or `dict` is a box: the handle of
            // the collection is the caller's (D-C10, AZ-0099 slices 4c and 4d).
            let collection = match &param.ty {
                Some(TypeExpr::Name(name)) if name == "list" || name == "dict" => Some(name.as_str()),
                _ => None,
            };
            let boxed = collection.is_some();
            // A parameter annotated `str` (AZ-0140, the contract of a built
            // string across a function boundary): a value of type `str` whose
            // box may be a built string. The native entry admits it; the
            // verification refuses it in `translate_in`, where its mode is
            // known.
            let string = matches!(&param.ty, Some(TypeExpr::Name(name)) if name == "str");
            // A `mem explicit` function holds owners and references alone:
            // its frame holds no handle of a managed object. A list and a dict
            // are both managed objects (AZ-0145; VERIFY-49, F3); the argument
            // of a `str` parameter may be a built string, a managed object
            // the function would then read.
            if let Some(name) = collection
                && def.mem_explicit.is_some()
            {
                return Err(Outside::new(
                    &managed_refusal(&format!("a parameter annotated `{name}`"), name),
                    span,
                ));
            }
            if string && def.mem_explicit.is_some() {
                return Err(Outside::new(
                    &format!(
                        "a parameter annotated `str` inside a `mem explicit` function: its argument may be a \
                         built string, a managed object on the managed heap, and a `mem explicit` function \
                         holds owners and references of the explicit memory domain alone ({MEM_MANAGED})"
                    ),
                    span,
                ));
            }
            Ok(Param {
                name: ValueId::new(format!("{}.p", param.name)),
                ty: if boxed {
                    Type::Dynamic
                } else if string {
                    Type::Str
                } else if called.contains(&param.name) {
                    Type::Function
                } else if let Some(declared) = param.ty.as_ref().and_then(nullable::annotation) {
                    declared
                } else {
                    Type::Int
                },
            })
        })
        .collect()
}

/// The type of a parameter of a lambda annotated `ty` (AZ-0066, TYPES-23):
/// the type of the kind the annotation names, when the translation admits
/// that kind; `None` for any other annotation, which [`Builder::lambda`]
/// refuses by name, and for a parameter without annotation, which is a box of
/// any kind (`dynamic`). A parameter annotated `list` or `dict` is a box of
/// `dynamic` type that the translation knows to be a list or a dict, as a
/// parameter of a named function is ([`check_signature`]).
pub(super) fn lambda_parameter(ty: &TypeExpr) -> Option<Type> {
    match ty {
        TypeExpr::Name(name) => match name.as_str() {
            "int" => Some(Type::Int),
            "float" => Some(Type::Float),
            "bool" => Some(Type::Bool),
            "str" => Some(Type::Str),
            "list" | "dict" => Some(Type::Dynamic),
            "function" => Some(Type::Function),
            _ => None,
        },
        // A lambda parameter annotated `T?` (AZ-0208).
        written @ TypeExpr::Optional(_) => nullable::annotation(written),
        _ => None,
    }
}

/// The indexes of the parameters of `def` without annotation (decision
/// D0025): they carry the implicit precondition that the argument is an
/// integer.
pub fn implicit_parameters(def: &FnDef) -> Vec<usize> {
    def.params
        .iter()
        .enumerate()
        .filter(|(_, param)| param.ty.is_none())
        .map(|(index, _)| index)
        .collect()
}

/// The Typed IR of a function whose body (or signature) is outside the
/// fragment: one call to a function that exists nowhere, so that every
/// obligation that depends on the body stays UNKNOWN with the name of the
/// construct. The parameters stay, so that the `requires` of the function is
/// still checked at the call sites of the file.
pub fn stub(def: &FnDef, params: Vec<Param>, outside: &Outside, lines: &Lines) -> Function {
    let loc = lines.loc(outside.span.start);
    let value = ValueId::new("unknown".to_owned());
    Function {
        name: FnName::new(def.name.clone()),
        params,
        result: Type::Int,
        loc: None,
        slots: Vec::new(),
        blocks: vec![Block {
            label: Label::new("entry".to_owned()),
            params: Vec::new(),
            instrs: vec![Instruction {
                result: Some(value.clone()),
                ty: None,
                op: Op::Call {
                    callee: FnName::new(format!("<{}>", outside.construct)),
                    args: Vec::new(),
                    catch: None,
                },
                loc,
            }],
            term: Terminator::Ret {
                value: Some(value),
                loc,
            },
        }],
    }
}
