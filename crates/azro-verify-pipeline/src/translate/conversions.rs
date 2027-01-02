//! The conversions of the built-ins of the translation (AZ-0165): `int(x)`,
//! `str(x)`, `type(x)` and `ord(x)`, the string case of `float(x)`, and the loop over a
//! dict, which iterates the snapshot of the keys of the dict that R56 builds.
//!
//! A value the translation knows to be a number converts as it did (`int` of
//! an `int`, of a `bool`; `float` of a `float`, of an `int`); a string literal
//! given to `float` keeps its constant, as before. Everything else is a box
//! handed to a service: `str.parse_int`, `str.parse_float`, `value.text` or
//! `type.name`. The refusals name the conversion.

use azro_ast::{Expr, ExprKind, Span};
use azro_ir::{Op, Type, UnaryOp as IrUnaryOp, ValueId};

use super::{
    Builder, CHR, HEX, INT_CONVERSION, ORD, STR_CONVERSION, Script, TYPE_NAME, describe_type,
    mem_managed,
};
use crate::Outside;

impl<'a> Builder<'a> {
    /// `for k in d` over a dict (AZ-0165; the decision (496)): the dict is
    /// evaluated once and its keys snapshotted into a new list through R56,
    /// before the loop reads anything; the loop is then the loop over a list
    /// and the loop variable a key, in the order of the dict's entries. A
    /// dict assigned in the body of its own loop is a recorded limit: the
    /// snapshot is fixed. Inside a `mem explicit` function the loop is
    /// refused by name: it creates a managed object.
    pub(super) fn for_dict(
        &mut self,
        iter: &Expr,
        script: &mut Script,
    ) -> Result<Option<ValueId>, Outside> {
        self.list_domain("a `for` loop over a dict", iter.span)?;
        let dict = self.expr(iter, script)?;
        let keys = self.compute_typed("t", Op::DictKeys { dict }, Type::Dynamic, iter.span);
        self.lists.insert(keys.clone());
        Ok(Some(keys))
    }

    /// `int(x)` (AZ-0165): of an `int` the value itself, of a `bool` its
    /// `int`; of a `float` the truncation and of a string the parse of R58 at
    /// run time; of a box the same service, which refuses a kind it does not
    /// convert with the text of the retired interpreter. Anything else is
    /// refused by name.
    pub(super) fn int_conversion(
        &mut self,
        args: &[Expr],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let [arg] = args else {
            return Err(Outside::new(
                &format!(
                    "a call of `{INT_CONVERSION}` with {} arguments, where the conversion takes one",
                    args.len()
                ),
                span,
            ));
        };
        if let ExprKind::Str(_) = &arg.node {
            let text = self.element_box(arg, script)?;
            return Ok(self.parse_int(text, span));
        }
        let value = self.expr(arg, script)?;
        match self.type_of(&value) {
            Type::Int => Ok(value),
            Type::Bool => Ok(self.compute(
                "t",
                Op::Unary {
                    op: IrUnaryOp::B2I,
                    operand: value,
                },
                span,
            )),
            Type::Float | Type::Str => {
                let boxed = self.boxed(&value, span);
                Ok(self.parse_int(boxed, span))
            }
            Type::Dynamic if self.is_box(&value) => Ok(self.parse_int(value, span)),
            ty => Err(Outside::new(
                &format!(
                    "the conversion by `{INT_CONVERSION}` of {}",
                    describe_type(&ty)
                ),
                span,
            )),
        }
    }

    /// `str(x)` (AZ-0165): a string box the string plan of the Typed IR proves
    /// is itself; anything else is the text of its box, `value.text` (R51), the
    /// read of a module-level binding that holds a string included, whose box
    /// the plan proves nothing of (the decisions (556) and (561)).
    pub(super) fn str_conversion(
        &mut self,
        args: &[Expr],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let [arg] = args else {
            return Err(Outside::new(
                &format!(
                    "a call of `{STR_CONVERSION}` with {} arguments, where the conversion takes one",
                    args.len()
                ),
                span,
            ));
        };
        if self.explicit {
            return Err(mem_managed("a `str` conversion", span));
        }
        let value = self.element_box(arg, script)?;
        let ty = self.type_of(&value);
        if ty.is_explicit() {
            return Err(Outside::new(
                &format!(
                    "a `str` conversion of {}: the text service spells a box, and a value of that domain never becomes one",
                    describe_type(&ty)
                ),
                span,
            ));
        }
        if self.is_proven_string(&value) {
            return Ok(value);
        }
        Ok(self.compute_typed("t", Op::ValueText { operand: value }, Type::Dynamic, span))
    }

    /// `type(x)` (AZ-0165): the name of the kind of the box of `x`, `type.name`
    /// (R57), as the retired interpreter spelled it.
    pub(super) fn type_conversion(
        &mut self,
        args: &[Expr],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let [arg] = args else {
            return Err(Outside::new(
                &format!(
                    "a call of `{TYPE_NAME}` with {} arguments, where it takes one",
                    args.len()
                ),
                span,
            ));
        };
        if self.explicit {
            return Err(mem_managed("a `type` conversion", span));
        }
        let value = self.element_box(arg, script)?;
        let ty = self.type_of(&value);
        if ty.is_explicit() {
            return Err(Outside::new(
                &format!(
                    "a `type` conversion of {}: the name service spells a box, and a value of that domain never becomes one",
                    describe_type(&ty)
                ),
                span,
            ));
        }
        Ok(self.compute_typed("t", Op::TypeName { operand: value }, Type::Dynamic, span))
    }

    /// `ord(s)` (AZ-0325): the code point of the first scalar value of the
    /// string, `str.ord` (R63), as the retired interpreter answered. A string
    /// the translation knows takes the service, which raises the error 17 on
    /// an empty string at run time; anything else is refused by name.
    pub(super) fn ord_conversion(
        &mut self,
        args: &[Expr],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let [arg] = args else {
            return Err(Outside::new(
                &format!(
                    "a call of `{ORD}` with {} arguments, where it takes one",
                    args.len()
                ),
                span,
            ));
        };
        let value = self.expr(arg, script)?;
        let ty = self.type_of(&value);
        let string = match ty {
            Type::Str => self.boxed(&value, span),
            Type::Dynamic if self.string_service_operand(&value, arg, "an `ord`", span)? => value,
            _ => {
                return Err(Outside::new(
                    &format!("`ord` of {}", describe_type(&ty)),
                    span,
                ));
            }
        };
        Ok(self.compute_typed("t", Op::StrOrd { string }, Type::Int, span))
    }

    /// `chr(n)` (AZ-0342): the string of the UTF-8 encoding of the code point
    /// `n`, `int.chr` (R64), as a new managed string box that is a built
    /// string for the translation.
    pub(super) fn chr_conversion(
        &mut self,
        args: &[Expr],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        self.int_string(args, CHR, |operand| Op::IntChr { operand }, span, script)
    }

    /// `hex(n)` (AZ-0342): `0x` and the lowercase hexadecimal of the magnitude
    /// of `n`, `int.hex` (R65), as a new managed string box that is a built
    /// string for the translation.
    pub(super) fn hex_conversion(
        &mut self,
        args: &[Expr],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        self.int_string(args, HEX, |operand| Op::IntHex { operand }, span, script)
    }

    /// The body `chr` and `hex` share (AZ-0342): the form `op` of the Typed IR
    /// on the box of the one argument. An `int` is boxed for the service; a box
    /// of the file is taken as it is, and the service refuses a box of another
    /// kind at run time; anything else is refused by name. Inside a `mem
    /// explicit` function the call is refused by name: the service builds a
    /// managed string.
    ///
    /// The result is a built string (AZ-0350, the decision (B-60)): the
    /// translation takes it as it takes the text of a value, so `ord`, `len`,
    /// the concatenation, the interpolation, the comparison and a parameter
    /// annotated `str` receive it; the string plan of the Typed IR proves it a
    /// string box that carries a handle (its rule 8).
    fn int_string(
        &mut self,
        args: &[Expr],
        name: &str,
        op: fn(ValueId) -> Op,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let [arg] = args else {
            return Err(Outside::new(
                &format!(
                    "a call of `{name}` with {} arguments, where it takes one",
                    args.len()
                ),
                span,
            ));
        };
        if self.explicit {
            return Err(mem_managed(&format!("a call of `{name}`"), span));
        }
        let value = self.expr(arg, script)?;
        let operand = match self.type_of(&value) {
            Type::Int => self.boxed(&value, span),
            Type::Dynamic if self.is_box(&value) => value,
            ty => {
                return Err(Outside::new(
                    &format!("`{name}` of {}", describe_type(&ty)),
                    span,
                ));
            }
        };
        let result = self.compute_typed("t", op(operand), Type::Dynamic, span);
        self.built_strings.insert(result.clone());
        Ok(result)
    }

    /// The `str.parse_float` of the box `operand` (R59): the string case of
    /// `float(x)` ([`super::Builder::float_conversion`]).
    pub(super) fn parse_float(&mut self, operand: ValueId, span: Span) -> ValueId {
        self.compute_typed("t", Op::StrParseFloat { operand }, Type::Dynamic, span)
    }

    /// The `str.parse_int` of the box `operand` (R58).
    fn parse_int(&mut self, operand: ValueId, span: Span) -> ValueId {
        self.compute_typed("t", Op::StrParseInt { operand }, Type::Dynamic, span)
    }
}
