//! The destructuring assignment (AZ-0156): `let [a, b] = xs`, `[a, b] = xs`
//! and `let {k: v} = d`, a sequence of bindings read from the collection at
//! run time (`destructure`, `destructure_list`, `destructure_dict`), with a
//! rest (`rest_walk`); the count on a literal is decided by
//! `destructure_count`. It hands these methods to the translation; it reads
//! the environment, the types, the lists, the tuples, the dicts and the arms
//! of `Builder`.

use azro_ast::{DestructPattern, Expr, ExprKind, Span};
use azro_ir::{BinaryOp, Edge, Op, Param, Terminator, Type, ValueId};

use super::{Builder, Outside, Script, describe_type};

impl<'a> Builder<'a> {
    /// A destructuring assignment (AZ-0156): `let [a, b] = xs`, `[a, b] = xs`
    /// and `let {k: v} = d`, a sequence of bindings read from the collection
    /// at run time, in source order. The value is evaluated once, before any
    /// name is bound, so `[m, n] = [n, m]` swaps the two values. The parser
    /// gives one node to the form with `let` and to the form without, so a
    /// name binds as the target of an assignment binds: a name nothing
    /// defined yet is defined. A pattern inside an arm of an `if` or of a
    /// `match` is refused by name: the binding of its names on the arms of a
    /// conditional waits for its slice.
    pub(super) fn destructure(
        &mut self,
        pattern: &DestructPattern,
        value: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        if self.arms > 0 {
            return Err(Outside::new(
                "a destructuring `let` inside an arm of an `if` or of a `match`: the names of a \
                 pattern bound on the arms of a conditional wait for their slice",
                span,
            ));
        }
        match pattern {
            DestructPattern::List { names, rest } => {
                self.destructure_list(names, rest.as_deref(), value, span, script)
            }
            DestructPattern::Dict { entries, rest } => {
                self.destructure_dict(entries, rest.as_deref(), value, span, script)
            }
        }
    }
    /// The list pattern: each name is bound to the element at its index,
    /// read through R25, then the rest to a new list of the elements that
    /// follow ([`Self::rest_walk`]). The count is settled here: the value is
    /// a list literal or a tuple literal, whose count the translation knows.
    /// The language stops a program whose counts differ with
    /// `list destructuring expected N value(s), got M`, an error no entry of
    /// the runtime raises (the raise of the Typed IR carries a code alone),
    /// so a mismatch is refused by name, and a list whose length is known at
    /// run time alone is refused by name too. A tuple literal is read as the
    /// list of its elements: the pattern binds the elements alone, and the
    /// tuple is never a value of the program.
    fn destructure_list(
        &mut self,
        names: &[String],
        rest: Option<&str>,
        value: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        self.list_domain("a destructuring `let` of a list", span)?;
        // The count of a literal is settled here; anything else is read once
        // and checked at run time (the decision (502)).
        let items: Option<&[Expr]> = match &value.node {
            ExprKind::List(items) | ExprKind::Tuple(items) => Some(items),
            _ => None,
        };
        let Some(items) = items else {
            let list = self.expr(value, script)?;
            if !self.is_list(&list) {
                if self.is_dict(&list) {
                    return Err(Outside::new(
                        "a destructuring `let` of a list pattern on a dict",
                        span,
                    ));
                }
                if !self.is_box(&list) {
                    return Err(Outside::new(
                        &format!(
                            "a destructuring `let` of a list pattern on {}",
                            describe_type(&self.type_of(&list))
                        ),
                        span,
                    ));
                }
            }
            return self.destructure_runtime(&list, names, rest, span, script);
        };
        let expected = names.len();
        let got = items.len();
        let enough = match rest {
            None => got == expected,
            Some(_) => got >= expected,
        };
        if !enough {
            let construct = match rest {
                None => format!(
                    "a destructuring `let` that names {expected} value(s) where its list holds \
                     {got}: the program stops with `list destructuring expected {expected} \
                     value(s), got {got}`"
                ),
                Some(_) => format!(
                    "a destructuring `let` that names {expected} value(s) before `*rest` where \
                     its list holds {got}: too few for the names, before the rest is read"
                ),
            };
            return Err(Outside::new(&construct, span));
        }
        let list = self.list_literal(items, value.span, script)?;
        self.bind_names(&list, names, span, script);
        if let Some(rest) = rest {
            let n = self.compute_typed("t", Op::ListLen { list: list.clone() }, Type::Int, span);
            let tail = self.rest_walk(&list, &n, names.len(), span);
            self.bind_destructured(rest, tail, span, script);
        }
        Ok(())
    }
    /// The dict pattern: `v` of the entry `k: v` is bound to `d["k"]` through
    /// R30, whose absent key raises the recorded `key not found`; the keys
    /// the pattern does not name are ignored. The dict is one the translation
    /// knows, or a box of an unknown kind that R30 refuses at run time when
    /// it is no dict, as the index by a string key does. The parser gives no
    /// rest to a dict pattern: one is refused by name.
    fn destructure_dict(
        &mut self,
        entries: &[(String, String)],
        rest: Option<&str>,
        value: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        if rest.is_some() {
            return Err(Outside::new(
                "a destructuring `let` of a dict pattern with a rest: no rule of the slice \
                 decides it",
                span,
            ));
        }
        self.dict_domain("a destructuring `let` of a dict", span)?;
        let dict = self.expr(value, script)?;
        if !self.is_dict(&dict) {
            if self.is_list(&dict) {
                return Err(Outside::new(
                    "a destructuring `let` of a dict pattern on a list",
                    span,
                ));
            }
            if !self.is_box(&dict) {
                return Err(Outside::new(
                    &format!(
                        "a destructuring `let` of a dict pattern on {}",
                        describe_type(&self.type_of(&dict))
                    ),
                    span,
                ));
            }
        }
        for (key, alias) in entries {
            let key = self.compute("k", Op::ConstStr(key.clone()), value.span);
            let key = self.boxed(&key, value.span);
            let element = self.compute_typed(
                "t",
                Op::DictGet {
                    dict: dict.clone(),
                    key,
                },
                Type::Dynamic,
                span,
            );
            self.bind_destructured(alias, element, span, script);
        }
        Ok(())
    }
    /// Binds `name` to the `value` a pattern read: as the target of an
    /// assignment binds it (a name nothing defined yet is defined), with the
    /// store of a module-level binding the module body makes.
    pub(super) fn bind_destructured(
        &mut self,
        name: &str,
        value: ValueId,
        span: Span,
        script: &mut Script,
    ) {
        let at = self.lines.position(span.start);
        let defined = self.is_defined(name);
        self.store_module_binding(name, &value, span);
        self.env.insert(name.to_owned(), value);
        self.assigned(name, defined, script, at);
    }
    /// Binds each name of a list pattern to the element at its index, read
    /// through R25.
    pub(super) fn bind_names(
        &mut self,
        list: &ValueId,
        names: &[String],
        span: Span,
        script: &mut Script,
    ) {
        for (index, name) in names.iter().enumerate() {
            let index = self.compute("k", Op::ConstInt(index as i64), span);
            let element = self.compute_typed(
                "t",
                Op::ListGet {
                    list: list.clone(),
                    index,
                },
                Type::Dynamic,
                span,
            );
            self.bind_destructured(name, element, span, script);
        }
    }
    /// The rest of a list pattern (AZ-0156): a NEW list of the elements of
    /// `list` from the index `first`, built as a slice is: one `list.new` of
    /// no element, the length `n` read once through R24 by the caller, then a walk that reads
    /// `list[i]` through R25 and appends it through R27. The count of the
    /// pattern was settled, so `first` is at most the length and an index of
    /// the body is in `first..n`: R25 raises nothing there, and the increment
    /// of one cannot wrap.
    pub(super) fn rest_walk(
        &mut self,
        list: &ValueId,
        n: &ValueId,
        first: usize,
        span: Span,
    ) -> ValueId {
        let result = self.compute_typed(
            "t",
            Op::ListNew {
                elements: Vec::new(),
            },
            Type::Dynamic,
            span,
        );
        self.lists.insert(result.clone());
        let loc = self.lines.loc(span.start);
        let head = self.fresh_label();
        let body = self.fresh_label();
        let last = self.fresh_label();
        let start = self.compute("k", Op::ConstInt(first as i64), span);
        self.terminate(Terminator::Jump {
            target: head.clone(),
            args: vec![start],
            loc,
        });
        self.start(head.clone());
        let index = self.fresh_value("i");
        self.types.insert(index.clone(), Type::Int);
        self.current.params = vec![Param {
            name: index.clone(),
            ty: Type::Int,
        }];
        let inside = self.compute_typed(
            "t",
            Op::Binary {
                op: BinaryOp::ILt,
                lhs: index.clone(),
                rhs: n.clone(),
            },
            Type::Bool,
            span,
        );
        self.terminate(Terminator::Br {
            cond: inside,
            then_edge: Edge {
                target: body.clone(),
                args: Vec::new(),
            },
            else_edge: Edge {
                target: last.clone(),
                args: Vec::new(),
            },
            loc,
        });
        self.start(body);
        let element = self.compute_typed(
            "t",
            Op::ListGet {
                list: list.clone(),
                index: index.clone(),
            },
            Type::Dynamic,
            span,
        );
        self.emit(
            None,
            None,
            Op::ListAppend {
                list: result.clone(),
                value: element,
            },
            span,
        );
        let one = self.compute("k", Op::ConstInt(1), span);
        let next = self.compute_typed(
            "t",
            Op::Binary {
                op: BinaryOp::IAdd,
                lhs: index,
                rhs: one,
            },
            Type::Int,
            span,
        );
        self.terminate(Terminator::Jump {
            target: head,
            args: vec![next],
            loc,
        });
        self.start(last);
        result
    }
}
