//! The collections of a body: the literals (`list_literal`, `tuple_literal`, `dict_literal`), the
//! range and the walk that build a list (`range_call`, `walk`), the index and the store by index
//! (`collection_index`, `collection_index_assign`, `store_element`), the append, the membership,
//! and what the builder keeps of a list it knows (`is_list`, `list_domain`, the table of its
//! elements). It hands these methods to the translation; it reads the environment, the types, the
//! lists, the tuples, the dicts, their elements and the flags of `Builder`.

use azro_ast::{BinOp, Expr, ExprKind, Span};
use azro_ir::{BinaryOp, Edge, Op, OperatorCode, Param, Terminator, Type, ValueId};

use super::{Builder, Outside, Script, describe_type, int_literal, managed_refusal, nullable};

impl<'a> Builder<'a> {
    /// Whether `value` is a string the translation knows: a `str` value, or
    /// the `dynamic` result of a concatenation.
    /// Whether `value` is a list the translation knows: a list literal, a
    /// parameter annotated `list`, or the result of a call of a callee
    /// annotated `-> list` (AZ-0320).
    pub(super) fn is_list(&self, value: &ValueId) -> bool {
        self.lists.contains(value)
    }
    /// A list construct inside a `mem explicit` function is refused under the
    /// name of its `form` (the literal, the index, the store, the append):
    /// the domain holds owners and references alone in this slice, and the
    /// ownership analysis reads no list. The refusal carries E-MEM-MANAGED,
    /// as that of the concatenation: a list is a managed object, and the
    /// call path of an explicit function does no work of the collector
    /// (AZ-0145, the decision (226)).
    pub(super) fn list_domain(&self, form: &str, span: Span) -> Result<(), Outside> {
        if self.explicit {
            return Err(Outside::new(&managed_refusal(form, "list"), span));
        }
        Ok(())
    }
    /// The box of an element of a list: the null value is its box, a box is
    /// taken as it is, and a scalar is boxed (a `str` as `AZVK_STR_STATIC`).
    pub(super) fn element_box(
        &mut self,
        expr: &Expr,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let value = self.element(expr, script)?;
        if self.is_box(&value) {
            return Ok(value);
        }
        Ok(self.boxed(&value, expr.span))
    }
    /// The box of a key of a dict: the null value is no key of a dict
    /// (AZ-0170, the decision (564)), refused by name until the hash of its
    /// kind is decided; anything else is the box of the element.
    fn dict_key(&mut self, key: &Expr, script: &mut Script) -> Result<ValueId, Outside> {
        let value = self.element(key, script)?;
        if self.type_of(&value) == Type::None {
            return Err(Outside::new("a null value as a key of a dict", key.span));
        }
        if self.is_box(&value) {
            return Ok(value);
        }
        Ok(self.boxed(&value, key.span))
    }
    /// The value of an element of a list before its box: the null value as
    /// the constant, anything else as the expression gives it (a scalar or a
    /// box). [`Self::list_literal`] and [`Self::list_append`] keep it, so
    /// that `list.sum` knows the elements (AZ-0121, slice 2).
    pub(super) fn element(&mut self, expr: &Expr, script: &mut Script) -> Result<ValueId, Outside> {
        match &expr.node {
            ExprKind::None => Ok(self.compute("k", Op::ConstNone, expr.span)),
            _ => self.expr(expr, script),
        }
    }
    /// The list an index or an append names: a value the translation knows
    /// to be a list, or a box of another kind, which the service refuses at
    /// run time. A `str` value and a scalar are refused by name: an index of
    /// a `str` builds a string at run time (outside the subset), and the
    /// interpreter raises a type error for a scalar.
    pub(super) fn list_operand(
        &mut self,
        object: &Expr,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let list = self.expr(object, script)?;
        self.list_value(&list, object.span)
    }
    /// The checks of [`Self::list_operand`] on a value already read: the
    /// object of an index or of a store is evaluated once.
    fn list_value(&self, list: &ValueId, span: Span) -> Result<ValueId, Outside> {
        if self.is_list(list) {
            return Ok(list.clone());
        }
        if self.is_string(list) || self.type_of(list) == Type::Str {
            return Err(Outside::new(
                "an index of a `str` value, which builds a string at run time",
                span,
            ));
        }
        if !self.is_box(list) {
            return Err(Outside::new(
                &format!("an index of {}", describe_type(&self.type_of(list))),
                span,
            ));
        }
        Ok(list.clone())
    }
    /// A call of the built-in `range` (AZ-0066): `range(n)` is the list of
    /// `0` to `n - 1`, `range(a, b)` stops before `b`, and `range(a, b, step)`
    /// walks by a non-zero constant step, downward when it is negative.
    /// Another number of arguments and a step that is not a non-zero integer
    /// literal are refused by name: no recording decides them.
    pub(super) fn range_call(
        &mut self,
        args: &[Expr],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let (start, end, step) = match args {
            [end] => (None, end, 1),
            [start, end] => (Some(start), end, 1),
            [start, end, step] => match int_literal(step) {
                Some(0) => {
                    return Err(Outside::new(
                        "a call of `range` with a step of zero",
                        step.span,
                    ));
                }
                Some(step) => (Some(start), end, step),
                None => {
                    return Err(Outside::new(
                        "a call of `range` whose step is not an integer literal: the native path \
                         decides the walk from a constant step",
                        step.span,
                    ));
                }
            },
            _ => {
                return Err(Outside::new(
                    &format!(
                        "a call of `range` with {} arguments, where the built-in takes one, two \
                         or three",
                        args.len()
                    ),
                    span,
                ));
            }
        };
        let first = match start {
            Some(start) => self.expr(start, script)?,
            None => self.compute("k", Op::ConstInt(0), span),
        };
        let last = self.expr(end, script)?;
        self.walk(first, last, step, false, span)
    }
    /// The list of a range, built at run time (AZ-0066): `list.new` of no
    /// element, then a walk from `start` that appends each integer while it
    /// has not passed `end`, which is included when `inclusive`. Each
    /// operand is read as an `int` first, the left one first: as it is, as
    /// 0 or 1 for a `bool`, and as a box unboxed through R16 for anything
    /// else, which raises the recorded type error. The walk ends when its
    /// increment wraps, so the last integer of the type is reached without
    /// forming the one after it.
    pub(super) fn walk(
        &mut self,
        start: ValueId,
        end: ValueId,
        step: i64,
        inclusive: bool,
        span: Span,
    ) -> Result<ValueId, Outside> {
        self.list_domain("a range", span)?;
        let start = self.int_operand(start, span)?;
        let end = self.int_operand(end, span)?;
        let list = self.compute_typed(
            "t",
            Op::ListNew {
                elements: Vec::new(),
            },
            Type::Dynamic,
            span,
        );
        self.lists.insert(list.clone());
        let ascending = step > 0;
        let compare = match (ascending, inclusive) {
            (true, true) => BinaryOp::ILe,
            (true, false) => BinaryOp::ILt,
            (false, true) => BinaryOp::IGe,
            (false, false) => BinaryOp::IGt,
        };
        // A step of one cannot wrap unless the end is included.
        let guarded = inclusive || (step != 1 && step != -1);
        let loc = self.lines.loc(span.start);
        let head = self.fresh_label();
        let body = self.fresh_label();
        let last = self.fresh_label();
        let step_value = self.compute("k", Op::ConstInt(step), span);
        self.terminate(Terminator::Jump {
            target: head.clone(),
            args: vec![start],
            loc,
        });
        self.start(head.clone());
        let counter = self.fresh_value("i");
        self.types.insert(counter.clone(), Type::Int);
        self.current.params = vec![Param {
            name: counter.clone(),
            ty: Type::Int,
        }];
        let inside = self.compute_typed(
            "t",
            Op::Binary {
                op: compare,
                lhs: counter.clone(),
                rhs: end,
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
        let element = self.boxed(&counter, span);
        self.emit(
            None,
            None,
            Op::ListAppend {
                list: list.clone(),
                value: element,
            },
            span,
        );
        let next = self.compute_typed(
            "t",
            Op::Binary {
                op: BinaryOp::IAdd,
                lhs: counter.clone(),
                rhs: step_value,
            },
            Type::Int,
            span,
        );
        let back = Edge {
            target: head.clone(),
            args: vec![next.clone()],
        };
        let out = Edge {
            target: last.clone(),
            args: Vec::new(),
        };
        if guarded {
            let wrapped = self.compute_typed(
                "t",
                Op::Binary {
                    op: if ascending {
                        BinaryOp::ILt
                    } else {
                        BinaryOp::IGt
                    },
                    lhs: next,
                    rhs: counter,
                },
                Type::Bool,
                span,
            );
            self.terminate(Terminator::Br {
                cond: wrapped,
                then_edge: out,
                else_edge: back,
                loc,
            });
        } else {
            self.terminate(Terminator::Jump {
                target: head,
                args: vec![next],
                loc,
            });
        }
        self.start(last);
        Ok(list)
    }
    /// An operand of a range as an `int`: as it is, 0 or 1 for a `bool`, and
    /// any other value as a box unboxed through R16, which raises the
    /// recorded `type error: expected int, got <kind>`.
    pub(super) fn int_operand(&mut self, value: ValueId, span: Span) -> Result<ValueId, Outside> {
        // A value of a nullable type that no test narrowed (AZ-0208).
        if let Some(outside) = nullable::refusal(self, &value, span) {
            return Err(outside);
        }
        match self.type_of(&value) {
            Type::Int => Ok(value),
            Type::Bool => Ok(self.int_of_bool(value, span)),
            Type::Dynamic if self.unknown.contains(&value) => Ok(value),
            // No recording decides a `str`, the null value or a function as
            // an operand: refused by name, as the rule of the subset asks.
            Type::Str | Type::None | Type::Function => Err(Outside::new(
                &format!(
                    "a range whose operand is {}, where an operand is an `int`",
                    describe_type(&self.type_of(&value))
                ),
                span,
            )),
            _ => {
                let boxed = if self.is_box(&value) {
                    value
                } else {
                    self.boxed(&value, span)
                };
                let int = self.fresh_value("t");
                self.types.insert(int.clone(), Type::Int);
                self.emit(
                    Some(int.clone()),
                    Some(Type::Int),
                    Op::Unbox { operand: boxed },
                    span,
                );
                Ok(int)
            }
        }
    }
    /// The `int` of a `bool`: 1 or 0, chosen by a branch into the block that
    /// receives it (the lowering has no `b2i`).
    fn int_of_bool(&mut self, value: ValueId, span: Span) -> ValueId {
        let loc = self.lines.loc(span.start);
        let yes = self.fresh_label();
        let no = self.fresh_label();
        let end = self.fresh_label();
        let int = self.fresh_value("t");
        self.types.insert(int.clone(), Type::Int);
        self.terminate(Terminator::Br {
            cond: value,
            then_edge: Edge {
                target: yes.clone(),
                args: Vec::new(),
            },
            else_edge: Edge {
                target: no.clone(),
                args: Vec::new(),
            },
            loc,
        });
        self.start(yes);
        let one = self.compute("k", Op::ConstInt(1), span);
        self.terminate(Terminator::Jump {
            target: end.clone(),
            args: vec![one],
            loc,
        });
        self.start(no);
        let zero = self.compute("k", Op::ConstInt(0), span);
        self.terminate(Terminator::Jump {
            target: end.clone(),
            args: vec![zero],
            loc,
        });
        self.start(end);
        self.current.params = vec![Param {
            name: int.clone(),
            ty: Type::Int,
        }];
        int
    }
    /// `[a, b, ...]`: `list.new` of the boxes of the elements; the result is
    /// a value the translation knows to be a list. The values of the
    /// elements are kept for `list.sum` (AZ-0121, slice 2).
    pub(super) fn list_literal(
        &mut self,
        items: &[Expr],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        self.list_domain("a list literal", span)?;
        let mut elements = Vec::with_capacity(items.len());
        let mut values = Vec::with_capacity(items.len());
        for item in items {
            let value = self.element(item, script)?;
            values.push(value.clone());
            elements.push(if self.is_box(&value) {
                value
            } else {
                self.boxed(&value, item.span)
            });
        }
        let list = self.compute_typed("t", Op::ListNew { elements }, Type::Dynamic, span);
        self.lists.insert(list.clone());
        self.list_elements.insert(list.clone(), values);
        Ok(list)
    }
    /// `(a, b, ...)`: `tuple.new` of the boxes of the elements (AZ-0159); the
    /// result is a value the translation knows to be a tuple. The literal
    /// takes the domain of a list: inside `mem explicit` it is refused under
    /// E-MEM-MANAGED, as a list literal is.
    pub(super) fn tuple_literal(
        &mut self,
        items: &[Expr],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        self.list_domain("a tuple literal", span)?;
        let mut elements = Vec::with_capacity(items.len());
        for item in items {
            elements.push(self.element_box(item, script)?);
        }
        let tuple = self.compute_typed("t", Op::TupleNew { elements }, Type::Dynamic, span);
        self.tuples.insert(tuple.clone());
        Ok(tuple)
    }
    /// Whether `object` is a tuple the translation knows: a literal, or a
    /// name bound to one (AZ-0159, the refusals by name of the design).
    pub(super) fn is_tuple(&self, object: &Expr) -> bool {
        match &object.node {
            ExprKind::Tuple(_) => true,
            ExprKind::Name(name) => self
                .env
                .get(name)
                .is_some_and(|value| self.tuples.contains(value)),
            _ => false,
        }
    }
    /// `xs.append(v)`: `list.append` on a list the translation knows; the
    /// value of the call is the null value, as the interpreter gives (PRN-1).
    /// The value appended joins the elements the list is known to hold.
    pub(super) fn list_append(
        &mut self,
        object: &Expr,
        value: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        self.list_domain("an append to a list", span)?;
        let list = self.expr(object, script)?;
        if !self.is_list(&list) {
            return Err(Outside::new(
                "a call of `append` on a value the translation does not know to be a list",
                object.span,
            ));
        }
        let appended = self.element(value, script)?;
        if let Some(elements) = self.list_elements.get_mut(&list) {
            elements.push(appended.clone());
        }
        let value = if self.is_box(&appended) {
            appended
        } else {
            self.boxed(&appended, value.span)
        };
        self.emit(None, None, Op::ListAppend { list, value }, span);
        Ok(self.compute("k", Op::ConstNone, span))
    }
    /// Whether `value` is a dict the translation knows: a dict literal, a
    /// parameter annotated `dict` or the result of a callee annotated
    /// `-> dict` (AZ-0099, slice 4d).
    pub(super) fn is_dict(&self, value: &ValueId) -> bool {
        self.dicts.contains(value)
    }
    /// A dict construct inside a `mem explicit` function is refused under the
    /// name of its `form`, as a list construct is (`list_domain`).
    pub(super) fn dict_domain(&self, form: &str, span: Span) -> Result<(), Outside> {
        if self.explicit {
            return Err(Outside::new(&managed_refusal(form, "dict"), span));
        }
        Ok(())
    }
    /// The object of an index, a store or an attribute: its value, and
    /// whether the translation knows it to be a dict.
    pub(super) fn indexed(
        &mut self,
        object: &Expr,
        script: &mut Script,
    ) -> Result<(ValueId, bool), Outside> {
        let value = self.expr(object, script)?;
        let dict = self.is_dict(&value);
        Ok((value, dict))
    }
    /// `{k1: v1, ...}`: `dict.new` of the boxes of the keys and of the
    /// values; the result is a value the translation knows to be a dict.
    pub(super) fn dict_literal(
        &mut self,
        entries: &[(Expr, Expr)],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        self.dict_domain("a dict literal", span)?;
        let mut keys = Vec::with_capacity(entries.len());
        let mut values = Vec::with_capacity(entries.len());
        for (key, value) in entries {
            let key_box = self.dict_key(key, script)?;
            // A tuple is unhashable (AZ-0159): refused by name.
            if self.tuples.contains(&key_box) {
                return Err(Outside::new(
                    "a tuple as a key of a dict: a tuple is unhashable",
                    key.span,
                ));
            }
            keys.push(key_box);
            values.push(self.element_box(value, script)?);
        }
        let dict = self.compute_typed("t", Op::DictNew { keys, values }, Type::Dynamic, span);
        self.dicts.insert(dict.clone());
        Ok(dict)
    }
    /// `d[k]`: `dict.get`, whose result is a box.
    fn dict_index(
        &mut self,
        dict: &ValueId,
        key: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        self.dict_domain("an index of a dict by a key", span)?;
        let key = self.element_box(key, script)?;
        Ok(self.compute_typed(
            "t",
            Op::DictGet {
                dict: dict.clone(),
                key,
            },
            Type::Dynamic,
            span,
        ))
    }
    /// `xs[i]` or `d[k]`: `list.get` or `dict.get`, by what the translation
    /// knows the object to be (a box of another kind than a string goes to
    /// R25, which refuses it at run time if it is no list, as before). A
    /// `str` key on a box of an unknown kind (a value read from a dict, as
    /// `nested["x"]["y"]`) is `dict.get`: a string indexes a dict alone in the
    /// language, and R30 refuses a box that is no dict. The object and the
    /// index are each evaluated once.
    pub(super) fn collection_index(
        &mut self,
        object: &Expr,
        index: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let (value, dict) = self.indexed(object, script)?;
        if dict {
            return self.dict_index(&value, index, span, script);
        }
        // The refusal of the domain comes first, then that of a `str` object
        // or of a scalar, as before.
        // AZ-0359: a box of a kind the translation does not state takes the
        // string service behind a kind test, and the rule of a box of
        // unstated kind on the other arm; a `str` key stays `dict.get`.
        // Decided once the function is built. Inside a `mem explicit`
        // function the forms below refuse it by name.
        if !self.explicit
            && self.is_string(&value)
            && !self.lists.contains(&value)
            && !self.tuples.contains(&value)
        {
            let read = self.expr(index, script)?;
            let string_key = self.is_string(&read) || self.type_of(&read) == Type::Str;
            if string_key {
                self.dict_domain("an index of a dict by a key", span)?;
                let key = self.boxed(&read, index.span);
                return Ok(self.compute_typed(
                    "t",
                    Op::DictGet { dict: value, key },
                    Type::Dynamic,
                    span,
                ));
            }
            let at = self.int_operand(read, index.span)?;
            let value = self.string_box(&value, span);
            let result = self.compute_typed(
                "t",
                Op::StrGet {
                    string: value.clone(),
                    index: at.clone(),
                },
                Type::Dynamic,
                span,
            );
            self.built_strings.insert(result.clone());
            self.note_string_service(
                result.clone(),
                super::string_paths::ServiceForm::Index {
                    string: value,
                    index: at,
                },
                span,
            );
            return Ok(result);
        }
        // The index of a string the translation knows is `str.get`
        // (AZ-0164): admitted when proved a string box on every path,
        // refused by name otherwise (AZ-0200); a box of another kind than a
        // string follows the list.
        if self.string_service_operand(&value, object, "an index", span)? {
            return self.string_index(&value, index, span, script);
        }
        self.list_domain("an index of a list", span)?;
        let list = self.list_value(&value, object.span)?;
        let read = self.expr(index, script)?;
        let string_key = self.is_string(&read) || self.type_of(&read) == Type::Str;
        if string_key && !self.is_list(&list) && !self.tuples.contains(&list) {
            self.dict_domain("an index of a dict by a key", span)?;
            let key = self.boxed(&read, index.span);
            return Ok(self.compute_typed(
                "t",
                Op::DictGet { dict: list, key },
                Type::Dynamic,
                span,
            ));
        }
        let index = if self.type_of(&read) == Type::Int || self.is_box(&read) {
            read
        } else {
            self.boxed(&read, index.span)
        };
        Ok(self.compute_typed("t", Op::ListGet { list, index }, Type::Dynamic, span))
    }
    /// `d[k] = v`: `dict.set`, which defines no value.
    fn dict_index_assign(
        &mut self,
        dict: &ValueId,
        key: &Expr,
        value: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        self.dict_domain("a store to an entry of a dict", span)?;
        let key = self.dict_key(key, script)?;
        // A tuple is unhashable (AZ-0159): refused by name.
        if self.tuples.contains(&key) {
            return Err(Outside::new(
                "a tuple as a key of a dict: a tuple is unhashable",
                span,
            ));
        }
        let value = self.element_box(value, script)?;
        self.emit(
            None,
            None,
            Op::DictSet {
                dict: dict.clone(),
                key,
                value,
            },
            span,
        );
        Ok(())
    }
    /// `xs[i] = v` or `d[k] = v`: `list.set` or `dict.set`. A `str` key on a
    /// box of an unknown kind goes to `dict.set`, as a read of it goes to
    /// `dict.get` (`collection_index`). The table of the elements follows the
    /// store ([`Self::store_element`]): the index is read as the literal it is
    /// written as, before the value is evaluated.
    pub(super) fn collection_index_assign(
        &mut self,
        object: &Expr,
        index: &Expr,
        value: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        let (operand, dict) = self.indexed(object, script)?;
        if dict {
            return self.dict_index_assign(&operand, index, value, span, script);
        }
        // The object is evaluated once: the refusal of the domain comes
        // first, then the checks of the operand on the value read above.
        self.list_domain("a store to an element of a list", span)?;
        let list = self.list_value(&operand, object.span)?;
        // A tuple is immutable (AZ-0159): the store is refused by name.
        if self.tuples.contains(&list) {
            return Err(Outside::new(
                "an item assignment to a tuple: a tuple is immutable",
                object.span,
            ));
        }
        let literal = match &index.node {
            ExprKind::Int(literal) => Some(*literal),
            _ => None,
        };
        let read = self.expr(index, script)?;
        // A `str` key on a box of an unknown kind (a dict read from a dict, a
        // value of a callee annotated `-> dict`) is `dict.set`, as it is
        // `dict.get` for a read (`collection_index`): a string indexes a dict
        // alone in the language, and R31 refuses a box that is no dict at run
        // time. The object and the key are each evaluated once.
        if (self.is_string(&read) || self.type_of(&read) == Type::Str) && !self.is_list(&list) {
            self.dict_domain("a store to an entry of a dict by a key", span)?;
            let key = self.boxed(&read, index.span);
            let value = self.element_box(value, script)?;
            self.emit(
                None,
                None,
                Op::DictSet {
                    dict: list,
                    key,
                    value,
                },
                span,
            );
            return Ok(());
        }
        let index = if self.type_of(&read) == Type::Int || self.is_box(&read) {
            read
        } else {
            self.boxed(&read, index.span)
        };
        let stored = self.element(value, script)?;
        // After the value: a change the evaluation of the value does to the
        // same list (`xs[0] = xs.append(2.5)`) is recorded first.
        self.store_element(&list, literal, &stored);
        let value = if self.is_box(&stored) {
            stored
        } else {
            self.boxed(&stored, value.span)
        };
        self.emit(None, None, Op::ListSet { list, index, value }, span);
        Ok(())
    }
    /// What the store by index `literal` (`None` when the index is not an
    /// integer literal) does to the elements of `list` the translation
    /// knows, which `list.sum` reads ([`Self::list_sum`]). A literal that
    /// names an element of the list (a negative one counts from the end, as
    /// R26 resolves it) replaces that element: the entry is the value stored
    /// outside any conditional body, and otherwise the join of it with the
    /// element the list may still hold on a path that skips the store
    /// ([`Self::conditional`]). Any other store, by an index the translation
    /// does not read or one that names no element, forgets the elements of
    /// the list, whose sum is then refused by name as the sum of a list that
    /// never had an entry is. A list without an entry (a parameter annotated
    /// `list`, a module-level list a function stores into) keeps none.
    pub(super) fn store_element(&mut self, list: &ValueId, literal: Option<i64>, value: &ValueId) {
        let Some(elements) = self.list_elements.get(list) else {
            return;
        };
        let len = elements.len();
        let position = literal.and_then(|literal| {
            let position = if literal < 0 {
                len as i128 + i128::from(literal)
            } else {
                i128::from(literal)
            };
            usize::try_from(position)
                .ok()
                .filter(|position| *position < len)
        });
        let Some(position) = position else {
            self.list_elements.remove(list);
            return;
        };
        let replaced = if self.conditional == 0 {
            Some(value.clone())
        } else {
            self.joined_element(&elements[position], value)
        };
        match replaced {
            Some(replaced) => {
                self.list_elements
                    .get_mut(list)
                    .expect("the entry was read above")[position] = replaced;
            }
            // The list may keep an element that is no number: it is one whose
            // elements the translation no longer knows.
            None => {
                self.list_elements.remove(list);
            }
        }
    }
    /// The element a list holds once a store by index may have replaced
    /// `kept` by `stored`: the loop of `list.sum` adds an `int` element to a
    /// `float` accumulator and reads either by its kind, so the entry is the
    /// `float` one when either value is a `float`; `None` when either is no
    /// number, since the list may then hold one the sum refuses.
    fn joined_element(&self, kept: &ValueId, stored: &ValueId) -> Option<ValueId> {
        match (self.type_of(kept), self.type_of(stored)) {
            (Type::Int, Type::Int) => Some(kept.clone()),
            (Type::Int | Type::Float, Type::Float) => Some(stored.clone()),
            (Type::Float, Type::Int) => Some(kept.clone()),
            _ => None,
        }
    }
    /// Forgets the elements of `list` and of every list it holds (an element
    /// that is a list the translation knows an entry of): what a callee may
    /// change through `list` is no longer known to the translation.
    pub(super) fn forget_elements_of(&mut self, list: &ValueId) {
        let Some(elements) = self.list_elements.remove(list) else {
            return;
        };
        for element in elements {
            self.forget_elements_of(&element);
        }
    }
    /// `value` reaches a callee: an argument of a call, or a local a lambda
    /// captures and its body may hand to a call. A list the translation
    /// knows is given with the lists it holds, so their elements are
    /// forgotten; a box of another kind than a string or a function may hold
    /// such a list (a dict, a value of a kind the translation does not
    /// know), so every entry is forgotten. A scalar, a string and a function
    /// value hold none: the captures of a function value were given away
    /// where it was created.
    pub(super) fn value_given_away(&mut self, value: &ValueId) {
        if self.is_list(value) {
            self.forget_elements_of(value);
        } else if self.is_box(value)
            && !self.is_string(value)
            && self.type_of(value) != Type::Function
        {
            self.list_elements.clear();
        }
    }
    /// In the module body, every binding a function reads is given to each
    /// call: a function of the file reaches the module-level lists by their
    /// name, whatever the arguments of the call are.
    pub(super) fn bindings_read_by_functions_taken(&mut self) {
        if !self.module_body {
            return;
        }
        let Some(bindings) = self.module_bindings else {
            return;
        };
        let given: Vec<ValueId> = bindings
            .keys()
            .filter_map(|name| self.env.get(name).cloned())
            .collect();
        for value in &given {
            self.value_given_away(value);
        }
    }
    /// The lists a call takes: the bindings a function reads in the module
    /// body ([`Self::bindings_read_by_functions_taken`]), then each argument
    /// the callee receives.
    pub(super) fn call_takes_lists(&mut self, args: &[ValueId]) {
        self.bindings_read_by_functions_taken();
        for value in args {
            self.value_given_away(value);
        }
    }
    /// `k in d`: `dict.has`. `k not in d` is its negation, `beq` of the
    /// answer and `false`, as `not` is.
    ///
    /// `x in xs` on a list the translation knows, `x in t` on a tuple it
    /// knows (AZ-0159, the decision (472): R33 reads a tuple as a list, and
    /// compares a tuple element by its elements) and `part in text` on a
    /// string it knows (AZ-0099, slice 4e): `dyn.binop` with the code
    /// `AZOP_IN` or `AZOP_NOTIN` on the two boxes, which the backend lowers
    /// through R33 (a list or a tuple) or R36 (a string); a `not in` is
    /// negated there. Anything else keeps the refusal of the operator.
    pub(super) fn membership(
        &mut self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let rhs = self.expr(right, script)?;
        if !self.is_dict(&rhs) {
            // Not a dict the translation knows: a list, a tuple or a string,
            // or the refusal of the operator.
            let collection = if self.is_list(&rhs) {
                self.list_domain("`in` on a list", span)?;
                Some(rhs.clone())
            } else if self.tuples.contains(&rhs) {
                // A tuple takes the domain of a list (AZ-0159), as its
                // literal does; the lowering calls R33 as for a list.
                self.list_domain("`in` on a tuple", span)?;
                Some(rhs.clone())
            } else if self.is_string(&rhs) {
                if self.explicit {
                    return Err(Outside::new(
                        &managed_refusal("`in` on a string", "string of the managed heap"),
                        span,
                    ));
                }
                // A string box the string plan proves: the membership R36
                // reads. A box the plan proves nothing of, the read of a
                // module-level slot typed `str` (the decision (556)), would be
                // read as a list there: `str.find` answers the membership.
                if !self.is_proven_string(&rhs) {
                    let element = self.element_box(left, script)?;
                    return self.string_membership(&rhs, &element, op == BinOp::NotIn, span);
                }
                Some(if self.type_of(&rhs) == Type::Str {
                    self.boxed_as(&rhs, Type::Dynamic, span)
                } else {
                    rhs.clone()
                })
            } else {
                None
            };
            let Some(collection) = collection else {
                // AZ-0354: a right operand that is a box the translation
                // knows to be none of a dict, a list, a tuple or a string is
                // read by R12 at run time, with no kind test; a scalar on
                // the right keeps the refusal of the operator.
                if !self.explicit && self.is_box(&rhs) {
                    let element = self.element_box(left, script)?;
                    let code = if op == BinOp::In {
                        OperatorCode::In
                    } else {
                        OperatorCode::NotIn
                    };
                    return Ok(self.compute_typed(
                        "t",
                        Op::DynBinop {
                            op: code,
                            lhs: element,
                            rhs,
                        },
                        Type::Bool,
                        span,
                    ));
                }
                let lhs = self.expr(left, script)?;
                return self.binary(op, lhs, rhs, span);
            };
            let element = self.element_box(left, script)?;
            let code = if op == BinOp::In {
                OperatorCode::In
            } else {
                OperatorCode::NotIn
            };
            return Ok(self.compute_typed(
                "t",
                Op::DynBinop {
                    op: code,
                    lhs: element,
                    rhs: collection,
                },
                Type::Bool,
                span,
            ));
        }
        self.dict_domain("`in` on a dict", span)?;
        let key = self.element_box(left, script)?;
        let has = self.compute_typed("t", Op::DictHas { dict: rhs, key }, Type::Bool, span);
        if op == BinOp::In {
            return Ok(has);
        }
        let no = self.compute("k", Op::ConstBool(false), span);
        Ok(self.compute(
            "t",
            Op::Binary {
                op: BinaryOp::BEq,
                lhs: has,
                rhs: no,
            },
            span,
        ))
    }
}
