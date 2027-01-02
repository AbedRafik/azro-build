//! The services of a string the translation builds (AZ-0164): the index,
//! the slice, the repetition with `*` and `len`, as the Typed IR forms the
//! backend lowers to R52 to R55; and the five methods of a string value
//! (AZ-0171), `upper`, `split`, `contains`, `find` and `repeat`, through one
//! function, [`Builder::string_method`]. The unit of every one is the Unicode
//! scalar value.
//!
//! The operand is a string the translation knows ([`Builder::is_string`]): a
//! literal, a concatenation, a `value.text`, a slice, a repetition, a
//! parameter annotated `str`, or the box of a module-level binding that
//! holds a string, which a function reads (the decisions (556) and (561)).
//! The first ones are
//! string boxes the string plan of the Typed IR proves; the last is none
//! (the read of a slot), so the concatenation, the comparison and the
//! interpolation join it never ([`Builder::is_proven_string`]) and the
//! membership on it answers through `str.find`. Each form is refused by
//! name inside a `mem explicit` function, which creates a managed object
//! (E-MEM-MANAGED), as the concatenation is. The index of a box of unstated
//! kind follows the rule of a list today: admitted by the translation and
//! read at run time by the lowering's dispatch on the kind byte; a slice of
//! a box of unstated kind is refused by name, as the slice of such a box is
//! for a list.
//!
//! `len` and the index of a value typed `dynamic` are decided by one
//! predicate, [`Builder::string_service_operand`] (`translate/string_paths.rs`,
//! AZ-0200): the translation proves the value a string box on every path
//! reaching the use, or refuses it by name with the cause and the form.

use azro_ast::{Expr, Span};
use azro_ir::{BinaryOp, Op, OperatorCode, Type, ValueId};

use super::{Builder, Outside, Script, describe_type, mem_managed};

/// The refusal of a step that is not an integer literal, as for the slice of
/// a list (`Builder::list_slice`): the native path decides the walk from a
/// constant step. A step of zero is a literal, and the slice of a string
/// takes it as the slice of a list does: the error 9 is raised at run time.
const STEP_NOT_LITERAL: &str = "a slice whose step is not an integer literal: the native path \
                                decides the walk from a constant step";

/// The five methods of a string value (AZ-0171; the decision (542)), as a
/// refusal names them.
const METHODS_TEXT: &str = "`upper`, `split`, `contains`, `find` and `repeat`";

/// The refusal of `split()` without its argument: the interpreter splits on
/// whitespace, a form outside the native subset.
const SPLIT_WITHOUT_ARGUMENT: &str = "`split` of a string without an argument, which splits on \
                                       whitespace in the language: that form is outside the \
                                       native subset, which answers `split` on a separator";

/// The refusal of `split("")`: the interpreter answers the list of the
/// characters, a form outside the native subset.
const EMPTY_SEPARATOR: &str = "`split` of a string with an empty separator: the empty separator \
                                gives the list of the characters in the language, which is \
                                outside the native subset";

/// Whether `name` is one of the five methods of a string value (AZ-0171).
pub(super) fn is_string_method(name: &str) -> bool {
    matches!(name, "upper" | "split" | "contains" | "find" | "repeat")
}

impl Builder<'_> {
    /// The operand of the string forms as a box: a `str` value boxed there,
    /// a built string as it is.
    fn string_box(&mut self, string: &ValueId, span: Span) -> ValueId {
        if self.type_of(string) == Type::Str {
            self.boxed_as(string, Type::Dynamic, span)
        } else {
            string.clone()
        }
    }

    /// `len(s)` of a string the translation knows and proves a string box on
    /// every path ([`Builder::string_service_operand`]): `str.len` through
    /// R54, the count of scalar values.
    pub(super) fn string_len(&mut self, string: &ValueId, span: Span) -> Result<ValueId, Outside> {
        if self.explicit {
            return Err(mem_managed("`len` of a string", span));
        }
        let string = self.string_box(string, span);
        Ok(self.compute_typed("t", Op::StrLen { string }, Type::Int, span))
    }

    /// `s[i]` of a string the translation knows and proves a string box on
    /// every path ([`Builder::string_service_operand`]): the index as an `int`
    /// (0 or 1 for a `bool`, any other value unboxed through R16, which
    /// raises the recorded type error, as the index of a list), then
    /// `str.get` through R52, whose result is a built string.
    pub(super) fn string_index(
        &mut self,
        string: &ValueId,
        index: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        if self.explicit {
            return Err(mem_managed("an index of a string", span));
        }
        let read = self.expr(index, script)?;
        let index = self.int_operand(read, index.span)?;
        let string = self.string_box(string, span);
        let result = self.compute_typed("t", Op::StrGet { string, index }, Type::Dynamic, span);
        self.built_strings.insert(result.clone());
        Ok(result)
    }

    /// `s[a:b]` and `s[a:b:step]` of a string the translation knows: the
    /// scheme of the slice of a list. The operand, then each written bound, is
    /// evaluated once; the bounds are settled by the lowered code on the
    /// length read through R54 ([`Builder::slice_settled`], the settling of
    /// the list slice), then one `str.slice` through R53 builds the result.
    /// The step is an integer literal and a bound is an `int`, as for a list.
    /// A step of zero is the rule of both slices (AZ-0180, the decision
    /// (537)): the translation refuses it no longer; the bounds are evaluated
    /// as above, then R53 raises the code 9, `value error: slice step cannot
    /// be zero`, and the program stops, as a slice of a list stops. A slice
    /// never raises the error 17.
    pub(super) fn string_slice(
        &mut self,
        string: &ValueId,
        start: Option<&Expr>,
        end: Option<&Expr>,
        step: Option<&Expr>,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        if self.explicit {
            return Err(mem_managed("a slice of a string", span));
        }
        let step = match step {
            None => 1,
            Some(step) => match super::int_literal(step) {
                Some(step) => step,
                None => return Err(Outside::new(STEP_NOT_LITERAL, step.span)),
            },
        };
        let start = match start {
            Some(bound) => Some(self.slice_bound(bound, script)?),
            None => None,
        };
        let end = match end {
            Some(bound) => Some(self.slice_bound(bound, script)?),
            None => None,
        };
        let string = self.string_box(string, span);
        let n = self.compute_typed(
            "t",
            Op::StrLen {
                string: string.clone(),
            },
            Type::Int,
            span,
        );
        let (first, stop) = self.slice_settled(n, start, end, step, span);
        let step_value = self.compute("k", Op::ConstInt(step), span);
        let result = self.compute_typed(
            "t",
            Op::StrSlice {
                string,
                start: first,
                stop,
                step: step_value,
            },
            Type::Dynamic,
            span,
        );
        self.built_strings.insert(result.clone());
        Ok(result)
    }

    /// `"s" * n` and `n * "s"`: `str.repeat` through R55; `count_is_lhs`
    /// names the side that holds the count.
    pub(super) fn string_repetition(
        &mut self,
        lhs: &ValueId,
        rhs: &ValueId,
        count_is_lhs: bool,
        span: Span,
    ) -> Result<ValueId, Outside> {
        if self.explicit {
            return Err(mem_managed("the repetition of a string with `*`", span));
        }
        let (string, count) = if count_is_lhs { (rhs, lhs) } else { (lhs, rhs) };
        let string = self.string_box(string, span);
        let result = self.compute_typed(
            "t",
            Op::StrRepeat {
                string,
                count: count.clone(),
            },
            Type::Dynamic,
            span,
        );
        self.built_strings.insert(result.clone());
        Ok(result)
    }

    /// `part in string` on a string box the string plan of the Typed IR
    /// proves nothing of, the read of a module-level slot typed `str` (the
    /// decision (556)), where the lowering would read the membership as that
    /// of a list: `str.find` (R62) answers the index of the part or `-1`, and
    /// the comparison of that answer with zero is the membership, a `bool` as
    /// the `dyn.binop` form is, negated for `not in`. The answer is the one of
    /// R36 on a string box the plan proves.
    pub(super) fn string_membership(
        &mut self,
        string: &ValueId,
        part: &ValueId,
        negated: bool,
        span: Span,
    ) -> Result<ValueId, Outside> {
        let found = self.compute_typed(
            "t",
            Op::StrFind {
                string: string.clone(),
                needle: part.clone(),
            },
            Type::Int,
            span,
        );
        let zero = self.compute("k", Op::ConstInt(0), span);
        Ok(self.compute_typed(
            "t",
            Op::Binary {
                op: if negated {
                    BinaryOp::ILt
                } else {
                    BinaryOp::IGe
                },
                lhs: found,
                rhs: zero,
            },
            Type::Bool,
            span,
        ))
    }

    /// The name of the kind of `value` as a refusal of a method of a string
    /// writes it: a collection the translation knows, else the type of the
    /// value.
    fn kind_of(&self, value: &ValueId) -> String {
        if self.is_list(value) {
            return "a list".to_owned();
        }
        if self.dicts.contains(value) {
            return "a dict".to_owned();
        }
        if self.tuples.contains(value) {
            return "a tuple".to_owned();
        }
        describe_type(&self.type_of(value))
    }

    /// The name of the type of `value` without an article, as the type
    /// errors of the language spell it (`expected str, got int`).
    fn type_name_of(&self, value: &ValueId) -> String {
        if self.is_list(value) {
            return "list".to_owned();
        }
        if self.dicts.contains(value) {
            return "dict".to_owned();
        }
        if self.tuples.contains(value) {
            return "tuple".to_owned();
        }
        match self.type_of(value) {
            Type::Int => "int".to_owned(),
            Type::Float => "float".to_owned(),
            Type::Bool => "bool".to_owned(),
            Type::Str => "str".to_owned(),
            Type::None => "none".to_owned(),
            Type::Function => "function".to_owned(),
            Type::Dynamic | Type::Union(_) => "dynamic".to_owned(),
            explicit => describe_type(&explicit),
        }
    }

    /// The argument `expr` of the method `method` of a string as a box: a
    /// string the translation knows; an argument of another type is refused by
    /// name at the call.
    fn string_argument(
        &mut self,
        expr: &Expr,
        method: &str,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let value = self.expr(expr, script)?;
        if !self.is_string(&value) {
            return Err(Outside::new(
                &format!(
                    "argument 1 of `{method}` of a string: expected str, got {}",
                    self.type_name_of(&value)
                ),
                span,
            ));
        }
        Ok(self.string_box(&value, expr.span))
    }

    /// The refusal of a keyword argument: the methods of a string take
    /// positional arguments alone.
    fn keyword_argument(method: &str, span: Span) -> Outside {
        Outside::new(
            &format!(
                "the method `{method}` of a string with a keyword argument: the methods of a \
                 string take positional arguments alone"
            ),
            span,
        )
    }

    /// The refusal of a wrong count of arguments: `takes` names what the
    /// method takes.
    fn wrong_count(method: &str, takes: &str, args: &[Expr], span: Span) -> Outside {
        Outside::new(
            &format!(
                "a call of `{method}` of a string with {} argument{}, where the method takes \
                 {takes}",
                args.len(),
                if args.len() == 1 { "" } else { "s" }
            ),
            span,
        )
    }

    /// The methods of a string value (AZ-0171; the decision (542)), on a
    /// receiver the translation types `str`: `upper()` builds `str.upper`
    /// (R60), `split(sep)` on a non-empty separator `str.split` (R61), and
    /// `find(part)` `str.find` (R62); `contains(part)` is the membership
    /// `dyn.binop AZOP_IN` of `part in s`, which the backend lowers through
    /// R36, the substring membership of the retired interpreter, or, on a
    /// receiver the string plan proves nothing of, the answer of `find`
    /// ([`Self::string_membership`], the decision (556)); and
    /// `repeat(n)` is the `str.repeat` of `s * n` (R55). The receiver is
    /// boxed once, before the argument is evaluated. A method a string does
    /// not have, a wrong count of arguments, a keyword argument, an argument
    /// of another type and the empty separator are refused by name at the
    /// call, as every form is inside a `mem explicit` function, which creates
    /// a managed object (E-MEM-MANAGED).
    ///
    /// A receiver of another kind is refused by name when the method is one
    /// of the five: the text names the method and the five. `Ok(None)` for a
    /// receiver that may hold an instance, a box of unstated kind or a class:
    /// the method of its class or of its instance decides there.
    pub(super) fn string_method(
        &mut self,
        receiver: &ValueId,
        method: &str,
        args: &[Expr],
        kwargs: &[(String, Expr)],
        span: Span,
        script: &mut Script,
    ) -> Result<Option<ValueId>, Outside> {
        if !self.is_string(receiver) {
            let instance = self.instances.contains_key(receiver)
                || self.unstated_box(receiver)
                || self.class_boxes.contains_key(receiver);
            return if is_string_method(method) && !instance {
                Err(Outside::new(
                    &format!(
                        "the method `{method}` of a string on {}: the native subset answers \
                         {METHODS_TEXT} on a receiver typed `str` alone",
                        self.kind_of(receiver)
                    ),
                    span,
                ))
            } else {
                Ok(None)
            };
        }
        let positional = args.len() == 1 && kwargs.is_empty();
        let arity = |method: &str, takes: &str| {
            if kwargs.is_empty() {
                Self::wrong_count(method, takes, args, span)
            } else {
                Self::keyword_argument(method, span)
            }
        };
        match method {
            "upper" if args.is_empty() && kwargs.is_empty() => {
                if self.explicit {
                    return Err(mem_managed("`upper` of a string", span));
                }
                let string = self.string_box(receiver, span);
                let result = self.compute_typed("t", Op::StrUpper { string }, Type::Dynamic, span);
                self.built_strings.insert(result.clone());
                Ok(Some(result))
            }
            "upper" => Err(arity("upper", "none")),
            "split" if positional => {
                if super::str_literal(&args[0]) == Some("") {
                    return Err(Outside::new(EMPTY_SEPARATOR, span));
                }
                if self.explicit {
                    return Err(mem_managed("`split` of a string", span));
                }
                let string = self.string_box(receiver, span);
                let separator = self.string_argument(&args[0], "split", span, script)?;
                let result = self.compute_typed(
                    "t",
                    Op::StrSplit { string, separator },
                    Type::Dynamic,
                    span,
                );
                self.lists.insert(result.clone());
                Ok(Some(result))
            }
            "split" if args.is_empty() && kwargs.is_empty() => {
                Err(Outside::new(SPLIT_WITHOUT_ARGUMENT, span))
            }
            "split" => Err(arity("split", "one separator")),
            "contains" if positional => {
                if self.explicit {
                    return Err(mem_managed("`contains` of a string", span));
                }
                let string = self.string_box(receiver, span);
                let part = self.string_argument(&args[0], "contains", span, script)?;
                // A string box the string plan proves: the membership
                // `dyn.binop AZOP_IN`, which the backend lowers through R36. A
                // box the plan proves nothing of, the read of a module-level
                // slot typed `str` (the decision (556)), would be read as a
                // list there: `str.find` answers the membership.
                if !self.is_proven_string(receiver) {
                    return self
                        .string_membership(&string, &part, false, span)
                        .map(Some);
                }
                Ok(Some(self.compute_typed(
                    "t",
                    Op::DynBinop {
                        op: OperatorCode::In,
                        lhs: part,
                        rhs: string,
                    },
                    Type::Bool,
                    span,
                )))
            }
            "contains" => Err(arity("contains", "one")),
            "find" if positional => {
                if self.explicit {
                    return Err(mem_managed("`find` of a string", span));
                }
                let string = self.string_box(receiver, span);
                let needle = self.string_argument(&args[0], "find", span, script)?;
                Ok(Some(self.compute_typed(
                    "t",
                    Op::StrFind { string, needle },
                    Type::Int,
                    span,
                )))
            }
            "find" => Err(arity("find", "one")),
            "repeat" if positional => {
                let count = self.expr(&args[0], script)?;
                if self.type_of(&count) != Type::Int {
                    return Err(Outside::new(
                        &format!(
                            "argument 1 of `repeat` of a string: expected int, got {}",
                            self.type_name_of(&count)
                        ),
                        span,
                    ));
                }
                if self.explicit {
                    return Err(mem_managed("`repeat` of a string", span));
                }
                self.string_repetition(receiver, &count, false, span)
                    .map(Some)
            }
            "repeat" => Err(arity("repeat", "one")),
            _ => Err(Outside::new(
                &format!(
                    "the method `{method}` of a string: the native subset answers {METHODS_TEXT} \
                     alone"
                ),
                span,
            )),
        }
    }
}

impl<'a> Builder<'a> {
    /// Whether `value` is defined by a `str` constant of the function: the
    /// borrowed pair of the lowering (ABI 3.2). Every other `str` value (a
    /// parameter, a block parameter, a call result, a built string) is its
    /// box (ABI 3.3).
    pub(super) fn is_str_constant(&self, value: &ValueId) -> bool {
        self.current
            .instrs
            .iter()
            .chain(self.blocks.iter().flat_map(|block| &block.instrs))
            .any(|instruction| {
                instruction.result.as_ref() == Some(value)
                    && matches!(instruction.op, Op::ConstStr(_))
            })
    }
    /// Whether the module-level binding `name` holds a string, as
    /// [`ModuleBinding::holds_string`] states it: [`Self::module_load`] records
    /// the box of the binding among the loaded strings, and [`Self::for_list`]
    /// takes the loop over its characters.
    pub(super) fn module_binding_is_string(&self, name: &str) -> bool {
        self.module_binding(name)
            .is_some_and(|binding| binding.holds_string())
    }
    /// A string the translation knows: a `str` value, a built string, or the
    /// box of a module-level binding that holds a string, which a function
    /// reads (the decisions (556) and (561)). The services of a string take each: `len`, the
    /// index, the slice, the methods, the repetition and the loop.
    pub(super) fn is_string(&self, value: &ValueId) -> bool {
        self.is_proven_string(value) || self.loaded_strings.contains(value)
    }
    /// A string box the string plan of the Typed IR proves on every edge
    /// (its rules 1, 2 and 8): a `str` value, which its `box` makes a static
    /// string box, or a built string. The concatenation, the six comparisons
    /// and the interpolation join one alone: the plan proves nothing of the
    /// read of a slot, so a box read from a module-level binding stays out.
    pub(super) fn is_proven_string(&self, value: &ValueId) -> bool {
        self.type_of(value) == Type::Str || self.built_strings.contains(value)
    }
    /// The concatenation of two strings (slice 3): each operand as a box,
    /// `box -> dynamic` for a `str` value and the box of a `dynamic` one,
    /// then `dyn.binop AZOP_ADD` on the two boxes (4.11), which the backend
    /// lowers through R18. The result has the type `dynamic` and is recorded
    /// as a string, so it prints as a box and concatenates again. It crosses
    /// a function boundary as the rule of the handle says (AZ-0140): the
    /// callee releases nothing, the caller owns the handle; a parameter
    /// annotated `str` receives it when the caller proves it a string box
    /// on every edge.
    ///
    /// Inside a `mem explicit` function the concatenation is refused by name
    /// (AZ-0145, the decision (226); V39-1 of VERIFY-39; the
    /// section 1.1 of `HYBRID_MEMORY_AND_AI_VERIFICATION.md`: no collector
    /// executes on the call path of an explicit program). It creates a
    /// managed object, a string on the managed heap, and its lowering puts
    /// the services R18 and R19 on the call path of the function. This is
    /// the single place the concatenation is built, so a binding, an
    /// argument of a call and an augmented assignment are all refused here,
    /// before anything is emitted for it.
    ///
    /// An operand that is a box, not a `str` value, is proved a string box on
    /// every edge by the string analysis of the Typed IR, or the concatenation
    /// takes its dynamic form: the translation decides it by the same
    /// analysis when the function is built (AZ-0324, AZ-0343;
    /// [`Builder::note_string_concatenation`]). On the dynamic form the block
    /// of the `+` tests the kind byte of the unproved box, the string arm
    /// holds this addition and the other arm raises the type error of the
    /// retired interpreter through R10 ([`Builder::dynamic_concatenation`]);
    /// this addition is what both forms share.
    pub(super) fn string_concatenation(
        &mut self,
        lhs: ValueId,
        rhs: ValueId,
        span: Span,
    ) -> Result<ValueId, Outside> {
        if self.explicit {
            return Err(mem_managed(
                "the concatenation of two strings with `+` or `+=`",
                span,
            ));
        }
        let two_values = self.type_of(&lhs) == Type::Str && self.type_of(&rhs) == Type::Str;
        let lhs = if self.type_of(&lhs) == Type::Str {
            self.boxed_as(&lhs, Type::Dynamic, span)
        } else {
            lhs
        };
        let rhs = if self.type_of(&rhs) == Type::Str {
            self.boxed_as(&rhs, Type::Dynamic, span)
        } else {
            rhs
        };
        let result = self.compute_typed(
            "t",
            Op::DynBinop {
                op: OperatorCode::Add,
                lhs: lhs.clone(),
                rhs: rhs.clone(),
            },
            Type::Dynamic,
            span,
        );
        self.built_strings.insert(result.clone());
        if !two_values {
            self.note_string_concatenation(lhs, rhs, result.clone(), span);
        }
        Ok(result)
    }
}
