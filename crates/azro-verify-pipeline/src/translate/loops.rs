//! The loops of the native entry: `while`, `until`, `repeat` and `for`, in the shape of the
//! fixtures `while_loop` and `while_break_continue` (`loop_shape`), with the locals a loop
//! carries across its iterations and `break` and `continue` (`leave_loop`); the `for` over a
//! list, a dict or a string (`for_list`). A loop is a [`Loop`] of the builder, decided by a
//! [`Head`]. It hands these methods and the two types to the translation; it reads the
//! environment, the types, the built strings, the unknown values and the loops of `Builder`.

use std::collections::HashMap;

use azro_ast::{Expr, ExprKind, Span, Stmt};
use azro_ir::{BinaryOp, Edge, Label, Op, Param, Terminator, Type, ValueId};

use super::{
    Builder, Collection, Outside, Script, assigned_in, describe_type, is_range, mem_managed,
    str_literal,
};

const DICT_BINDING: bool = true;

/// The statements a loop of the native entry is translating: its edges, the
/// locals it carries and, for a `repeat`, its counter.
pub(super) struct Loop {
    head: Label,
    /// The parameters of the header; the counter of a `repeat` comes first.
    head_params: Vec<Param>,
    exit: Label,
    exit_params: Vec<Param>,
    carried: Vec<String>,
    /// `while`, `until`, `repeat` or `for`, as a refusal names the loop.
    keyword: &'static str,
    /// A `repeat` or a `for`: the value the counter holds in the body, which
    /// `continue` and the end of the body pass back to the header.
    counter: Option<ValueId>,
}

/// What decides the iterations of a loop of the native entry.
pub(super) enum Head<'e> {
    /// `while cond`, or `until cond` when `inverted`: the body then runs
    /// while the condition is false.
    Condition { condition: &'e Expr, inverted: bool },
    /// `repeat count`.
    Count(&'e Expr),
    /// `for name in list` (AZ-0099, slice 4c): the list is evaluated once
    /// before the header and its count read once through R24 (A10); the body
    /// reads its element through R25 at its start and binds it to `name`.
    List { list: ValueId, name: String },
    /// `for name in <string>` (AZ-0164): the string is evaluated once before
    /// the header and its count read once through R54 (A10); the body reads
    /// its scalar value through R52 at its start and binds it to `name`.
    String { string: ValueId, name: String },
}

impl<'a> Builder<'a> {
    /// The parameters that carry `carried` across a `while` loop, typed as
    /// the values they hold where the loop starts.
    fn carried_params(
        &mut self,
        carried: &[String],
        before: &HashMap<String, ValueId>,
    ) -> Result<Vec<Param>, Outside> {
        let mut params = Vec::new();
        for name in carried {
            let ty = match self.type_of(&before[name]) {
                Type::Int | Type::Bool => self.type_of(&before[name]),
                // A built string the loop carries (AZ-0140): a `dynamic`
                // parameter; the verifier decides whether every edge into the
                // header passes a string box.
                Type::Dynamic if self.built_strings.contains(&before[name]) => Type::Dynamic,
                // A `str` the loop assigns to (AZ-0140, slice (c)): the body
                // may build a string for it, so the parameter is `dynamic`
                // too. The entry edge passes the literal, which takes its
                // static box where the lowering crosses it (ABI 3.3), and the
                // back edge the string the body built: a string box on every
                // edge, which the verifier checks.
                Type::Str => Type::Dynamic,
                Type::Dynamic if self.provisional => Type::Int,
                ty => {
                    return Err(Outside::new(
                        &format!(
                            "the local `{name}`, which the loop assigns and which holds {}",
                            describe_type(&ty)
                        ),
                        Span::new(0, 0),
                    ));
                }
            };
            let value = self.fresh_value(&format!("{name}."));
            self.types.insert(value.clone(), ty.clone());
            if ty == Type::Dynamic {
                self.built_strings.insert(value.clone());
            }
            params.push(Param { name: value, ty });
        }
        Ok(params)
    }
    /// The values of `carried` in `env`, as the arguments of an edge to a
    /// block whose parameters they are.
    fn carried_args(&mut self, carried: &[String], env: &HashMap<String, ValueId>) -> Vec<ValueId> {
        carried.iter().map(|name| env[name].clone()).collect()
    }
    /// The arguments of an edge to the block of a loop whose parameters are
    /// `params`: the values the carried names hold here, each of the type
    /// of its parameter.
    fn loop_args(
        &mut self,
        carried: &[String],
        params: &[Param],
        keyword: &str,
    ) -> Result<Vec<ValueId>, Outside> {
        let mut args = Vec::new();
        for (name, param) in carried.iter().zip(params) {
            let value = self.env[name].clone();
            // A `str` the body assigns to a carried string (AZ-0140, slice
            // (c)): the edge passes the literal to the `dynamic` parameter as
            // the entry edge of the loop does, and the lowering boxes it where
            // it crosses.
            let literal = param.ty == Type::Dynamic && self.type_of(&value) == Type::Str;
            if !literal && !self.unknown.contains(&value) && self.type_of(&value) != param.ty {
                // (B-73) A carried local that the body assigns a value of
                // `dynamic` type becomes a box for the loop.
                if self.type_of(&value) == Type::Dynamic
                    && matches!(param.ty, Type::Int | Type::Float | Type::Bool)
                    && self.widen_carried(name, param)?
                {
                    // The back edge passes the box the body built.
                    args.push(value.clone());
                    continue;
                }
                return Err(Outside::new(
                    &format!(
                        "the local `{name}`, which the body of the `{keyword}` assigns a value of another type"
                    ),
                    Span::new(0, 0),
                ));
            }
            args.push(value);
        }
        Ok(args)
    }
    /// The arguments of the edge back to the header of the innermost loop:
    /// the values the carried names hold, and the counter of a `repeat` first.
    fn back_edge_args(&mut self) -> Result<Vec<ValueId>, Outside> {
        let Some(loopy) = self.loops.last() else {
            unreachable!("a loop is being translated");
        };
        let carried = loopy.carried.clone();
        let keyword = loopy.keyword;
        let counter = loopy.counter.clone();
        let skip = usize::from(counter.is_some());
        let params = loopy.head_params[skip..].to_vec();
        let mut args = self.loop_args(&carried, &params, keyword)?;
        if let Some(counter) = counter {
            args.insert(0, counter);
        }
        // The back edge passes the carried names their values: the proof of
        // a loop parameter reads them (AZ-0200).
        self.note_string_back_edge(args[skip..].to_vec());
        Ok(args)
    }
    /// (B-73) The carried local `name`, whose parameter of the header is
    /// `param`: the body of the loop assigns it a value of `dynamic` type
    /// (the result of a dynamic operation, AZ-0354), so it becomes a box for
    /// the loop. The parameter takes a new name and the type `dynamic`; the
    /// header unboxes it, once per iteration through R16, to the name the
    /// body reads; the entry edge boxes the value the local held before the
    /// loop; the back edge passes the box the body built. A program admitted
    /// before keeps its result. `Ok(false)` when `param` is not a parameter
    /// of the header (an exit parameter: the refusal stands).
    fn widen_carried(&mut self, name: &str, param: &Param) -> Result<bool, Outside> {
        let Some(loopy) = self.loops.last() else {
            unreachable!("a loop is being translated");
        };
        if !loopy.head_params.iter().any(|head| head.name == param.name) {
            return Ok(false);
        }
        let head = loopy.head.clone();
        let index = loopy
            .head_params
            .iter()
            .position(|head| head.name == param.name)
            .expect("the parameter is one of the header");
        let old = param.ty.clone();
        let boxed = self.fresh_value(&format!("{name}.d"));
        self.types.insert(boxed.clone(), Type::Dynamic);
        let loc = self.lines.loc(0);
        let header = self
            .blocks
            .iter()
            .position(|block| block.label == head)
            .ok_or_else(|| Outside::new("the header of a loop is not in the function: an internal error of the translation", Span::new(0, 0)))?;
        {
            let block = &mut self.blocks[header];
            let position = block
                .params
                .iter()
                .position(|candidate| candidate.name == param.name)
                .expect("the header holds the parameter");
            block.params[position].name = boxed.clone();
            block.params[position].ty = Type::Dynamic;
            block.instrs.insert(
                0,
                azro_ir::Instruction {
                    result: Some(param.name.clone()),
                    ty: Some(old),
                    op: Op::Unbox {
                        operand: boxed.clone(),
                    },
                    loc,
                },
            );
        }
        // The entry edge: the block before the header that jumps to it boxes
        // the value the local held before the loop.
        let entry = self.blocks[..header]
            .iter()
            .rposition(|block| match &block.term {
                Terminator::Jump { target, .. } => *target == head,
                Terminator::Br {
                    then_edge,
                    else_edge,
                    ..
                } => then_edge.target == head || else_edge.target == head,
                _ => false,
            })
            .ok_or_else(|| {
                Outside::new(
                    "no edge enters the header of a loop: an internal error of the translation",
                    Span::new(0, 0),
                )
            })?;
        let entry_box = self.fresh_value(&format!("{name}.b"));
        self.types.insert(entry_box.clone(), Type::Dynamic);
        let block = &mut self.blocks[entry];
        let edges: Vec<&mut Vec<ValueId>> = match &mut block.term {
            Terminator::Jump { args, .. } => vec![args],
            Terminator::Br {
                then_edge,
                else_edge,
                ..
            } => {
                let mut edges = Vec::new();
                if then_edge.target == head {
                    edges.push(&mut then_edge.args);
                }
                if else_edge.target == head {
                    edges.push(&mut else_edge.args);
                }
                edges
            }
            _ => unreachable!("the block enters the header"),
        };
        let arg = edges[0][index].clone();
        block.instrs.push(azro_ir::Instruction {
            result: Some(entry_box.clone()),
            ty: Some(Type::Dynamic),
            op: Op::Box { operand: arg },
            loc,
        });
        for edge in edges {
            edge[index] = entry_box.clone();
        }
        self.raising |= true;
        if let Some(loopy) = self.loops.last_mut() {
            loopy.head_params[index].name = boxed;
        }
        Ok(true)
    }

    /// The count of a `repeat`, evaluated once before the loop: an `int`. The
    /// interpreter refuses another type (`repeat count must be int`).
    fn repeat_count(&mut self, count: &Expr, script: &mut Script) -> Result<ValueId, Outside> {
        let total = self.expr(count, script)?;
        match self.type_of(&total) {
            Type::Int => Ok(total),
            // Open in a provisional pass; the final pass decides.
            Type::Dynamic if self.unknown.contains(&total) => Ok(total),
            ty => Err(Outside::new(
                &format!(
                    "a `repeat` count that is {}, where the count is an `int`",
                    describe_type(&ty)
                ),
                count.span,
            )),
        }
    }
    /// `while cond: body`, `until cond: body` and `repeat n: body`, with
    /// `break` and `continue` (the native entry), in the shape of the fixtures
    /// `while_loop` and `while_break_continue`: `head` receives the locals the
    /// body assigns, decides, and edges to `body` or to `exit` with the same
    /// locals; `continue` and the end of the body edge to `head`, `break` to
    /// `exit`. A local defined in the body lives in the body only. `until`
    /// swaps the two edges of the header. `repeat` counts: the counter is the
    /// first parameter of the header, starts at 0, and the body runs while it
    /// is below the count; the first value the body computes is the counter of
    /// the next iteration.
    pub(super) fn loop_shape(
        &mut self,
        given: Head,
        body: &[Stmt],
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        let keyword = match &given {
            Head::Condition {
                inverted: false, ..
            } => "while",
            Head::Condition { inverted: true, .. } => "until",
            Head::Count(_) => "repeat",
            Head::List { .. } | Head::String { .. } => "for",
        };
        let carried: Vec<String> = assigned_in(body)
            .into_iter()
            .filter(|name| self.env.contains_key(name))
            .collect();
        let before = self.env.clone();
        let loc = self.lines.loc(span.start);
        let head = self.fresh_label();
        let body_label = self.fresh_label();
        let exit = self.fresh_label();
        let carried_params = self.carried_params(&carried, &before)?;
        let exit_params = self.carried_params(&carried, &before)?;
        let mut args = self.carried_args(&carried, &before);
        let mut head_params = Vec::new();
        let total = match &given {
            Head::Count(count) => {
                let total = self.repeat_count(count, script)?;
                args.insert(0, self.compute("k", Op::ConstInt(0), span));
                let counter = self.fresh_value("k");
                self.types.insert(counter.clone(), Type::Int);
                head_params.push(Param {
                    name: counter,
                    ty: Type::Int,
                });
                Some(total)
            }
            // A10: the count of the list is read once, before the header, so
            // every R25 of the body reads an element of the box the entry
            // captured, as the retired interpreter iterates a copy.
            Head::String { string, .. } => {
                let total = self.compute_typed(
                    "t",
                    Op::StrLen {
                        string: string.clone(),
                    },
                    Type::Int,
                    span,
                );
                args.insert(0, self.compute("k", Op::ConstInt(0), span));
                let counter = self.fresh_value("k");
                self.types.insert(counter.clone(), Type::Int);
                head_params.push(Param {
                    name: counter,
                    ty: Type::Int,
                });
                Some(total)
            }
            Head::List { list, .. } => {
                let total =
                    self.compute_typed("t", Op::ListLen { list: list.clone() }, Type::Int, span);
                args.insert(0, self.compute("k", Op::ConstInt(0), span));
                let counter = self.fresh_value("k");
                self.types.insert(counter.clone(), Type::Int);
                head_params.push(Param {
                    name: counter,
                    ty: Type::Int,
                });
                Some(total)
            }
            Head::Condition { .. } => None,
        };
        head_params.extend(carried_params.iter().cloned());
        self.terminate(Terminator::Jump {
            target: head.clone(),
            args,
            loc,
        });
        self.start(head.clone());
        self.current.params = head_params.clone();
        // The header is a new block: each carried name refers to its
        // parameter of the header, as at the exit, so that the condition and
        // the body read the values of the current iteration and not the ones
        // the locals held where the loop starts.
        for (name, param) in carried.iter().zip(&carried_params) {
            self.env.insert(name.clone(), param.name.clone());
        }
        let cond = match &total {
            Some(total) => self.compute_typed(
                "t",
                Op::Binary {
                    op: BinaryOp::ILt,
                    lhs: head_params[0].name.clone(),
                    rhs: total.clone(),
                },
                Type::Bool,
                span,
            ),
            None => match &given {
                Head::Condition { condition, .. } => self.condition(condition, script)?,
                Head::Count(_) => unreachable!("a count was evaluated"),
                Head::List { .. } => unreachable!("the length of the list was evaluated"),
                Head::String { .. } => unreachable!("the length of the string was evaluated"),
            },
        };
        // The body is the `then` edge of the header, except for `until`.
        let exit_args = carried_params
            .iter()
            .map(|param| param.name.clone())
            .collect();
        let (then_edge, else_edge) = match &given {
            Head::Condition { inverted: true, .. } => (
                Edge {
                    target: exit.clone(),
                    args: exit_args,
                },
                Edge {
                    target: body_label.clone(),
                    args: Vec::new(),
                },
            ),
            _ => (
                Edge {
                    target: body_label.clone(),
                    args: Vec::new(),
                },
                Edge {
                    target: exit.clone(),
                    args: exit_args,
                },
            ),
        };
        self.terminate(Terminator::Br {
            cond,
            then_edge,
            else_edge,
            loc,
        });
        // The loop carries names: the proof of its parameters, a string box
        // on every path, is decided by its entry, its back edges and its
        // breaks (AZ-0200). The counter of a `repeat` or a `for` is no
        // carried name.
        let counter_first = usize::from(total.is_some());
        self.open_string_loop(
            head_params[counter_first..]
                .iter()
                .map(|param| param.name.clone())
                .collect(),
            exit_params.iter().map(|param| param.name.clone()).collect(),
            carried.iter().map(|name| before[name].clone()).collect(),
        );
        self.loops.push(Loop {
            head: head.clone(),
            head_params,
            exit: exit.clone(),
            exit_params,
            carried: carried.clone(),
            keyword,
            counter: None,
        });
        let exit_after = self
            .loops
            .last()
            .map(|loopy| loopy.exit_params.clone())
            .expect("the loop was pushed");
        self.start(body_label);
        if total.is_some() {
            let counter = self
                .loops
                .last()
                .map(|loopy| loopy.head_params[0].name.clone());
            let one = self.compute("k", Op::ConstInt(1), span);
            let next = self.compute(
                "t",
                Op::Binary {
                    op: BinaryOp::IAdd,
                    lhs: counter.expect("a `repeat` header has a counter"),
                    rhs: one,
                },
                span,
            );
            self.loops.last_mut().expect("the loop was pushed").counter = Some(next);
        }
        if let Head::List { list, name } = &given {
            // The element of the iteration: read through R25 with its own slot
            // of handle, and bound to the loop variable, a local of the body
            // alone (the translation refuses a loop variable that already
            // names a local).
            let index = self
                .loops
                .last()
                .map(|loopy| loopy.head_params[0].name.clone())
                .expect("the loop was pushed");
            let element = self.compute_typed(
                "t",
                Op::ListGet {
                    list: list.clone(),
                    index,
                },
                Type::Dynamic,
                span,
            );
            self.env.insert(name.clone(), element);
            script.local(name, self.lines.position(span.start));
        }
        if let Head::String { string, name } = &given {
            // The scalar value of the iteration: read through R52 as a built
            // string and bound to the loop variable, as the element of a list
            // is (AZ-0164).
            let index = self
                .loops
                .last()
                .map(|loopy| loopy.head_params[0].name.clone())
                .expect("the loop was pushed");
            let element = self.compute_typed(
                "t",
                Op::StrGet {
                    string: string.clone(),
                    index,
                },
                Type::Dynamic,
                span,
            );
            self.built_strings.insert(element.clone());
            self.env.insert(name.clone(), element);
            script.local(name, self.lines.position(span.start));
        }
        self.conditional_body(body, script)?;
        if !self.dead {
            let args = self.back_edge_args()?;
            self.terminate(Terminator::Jump {
                target: head.clone(),
                args,
                loc,
            });
        }
        self.loops.pop();
        self.close_string_loop();
        self.start(exit);
        self.current.params = exit_after;
        self.env = before;
        for (index, name) in carried.iter().enumerate() {
            self.env
                .insert(name.clone(), self.current.params[index].name.clone());
        }
        Ok(())
    }
    /// The list a `for` loop iterates, when the translation knows one
    /// (AZ-0099, slice 4c): a list literal, or a name the translation knows
    /// to be a list (a literal, a parameter annotated `list`). `None` for any
    /// other iterable: a name is refused by [`Self::for_refused`] with its
    /// kind, and any other iterable keeps the refusal by name of the loop.
    pub(super) fn for_list(
        &mut self,
        iter: &Expr,
        script: &mut Script,
    ) -> Result<Option<ValueId>, Outside> {
        // The iteration of a dict stays outside the slice (AZ-0099, slice 4d):
        // a rank-based iteration is not stable under an insertion. Refused by
        // name, before the loop is taken for one over a list.
        let is_dict = match &iter.node {
            ExprKind::Dict(_) => true,
            ExprKind::Name(name) => {
                self.env
                    .get(name)
                    .is_some_and(|value| self.dicts.contains(value))
                    || (DICT_BINDING
                        && self
                            .module_binding(name)
                            .is_some_and(|binding| binding.collection == Some(Collection::Dict)))
                    // A name read through its slot or load (a module-level
                    // binding): the value it evaluates to decides, as it does
                    // for `len`; a name refused below was a pure read.
                    || self
                        .expr(iter, script)
                        .is_ok_and(|value| self.dicts.contains(&value))
            }
            _ => false,
        };
        if is_dict {
            // The loop over a dict (AZ-0165): the snapshot of its keys, a new
            // list R56 builds before the loop reads it; the loop is then the
            // loop over a list, and the loop variable a key.
            return self.for_dict(iter, script);
        }
        // A string the translation knows, a literal or a name bound to one
        // (AZ-0164): a local, a parameter annotated `str` or a module-level
        // binding that holds a string (the decisions (556) and (561)). An
        // index loop over
        // `str.len` with `str.get`, never a list built from its characters.
        // Refused by name inside a `mem explicit` function, which creates a
        // managed object.
        if str_literal(iter).is_some()
            || match &iter.node {
                ExprKind::Name(name) => {
                    self.env
                        .get(name)
                        .is_some_and(|value| self.is_string(&value.clone()))
                        || self.module_binding_is_string(name)
                }
                _ => false,
            }
        {
            if self.explicit {
                return Err(mem_managed("a `for` loop over a string", iter.span));
            }
            let string = self.expr(iter, script)?;
            // A `str` value takes the box the string plan proves a string box;
            // a built string and the box of a module-level binding stay as
            // they are, the latter recorded among the loaded strings.
            let string = if self.type_of(&string) == Type::Str {
                let boxed = self.boxed_as(&string, Type::Dynamic, iter.span);
                self.built_strings.insert(boxed.clone());
                boxed
            } else {
                string
            };
            return Ok(Some(string));
        }
        let known = match &iter.node {
            ExprKind::List(_) | ExprKind::Tuple(_) | ExprKind::Range { .. } => true,
            ExprKind::Call {
                callee,
                args,
                kwargs,
            } => match &callee.node {
                // The built-in `range(..)`, unless a function of the file or a
                // module-level binding carries the name (BIND-7; the decision
                // on F3 of the review of LANG-28): a call of a binding is
                // decided by [`Builder::call`], which refuses by name a value
                // that is no function.
                ExprKind::Name(name) if self.module_binding(name).is_some() => {
                    self.expr(iter, script)?;
                    false
                }
                ExprKind::Name(name) => {
                    is_range(name, args.len(), kwargs.is_empty()) && !self.is_function_of_file(name)
                }
                _ => false,
            },
            // A name bound to a list, or to a box whose kind the translation
            // does not know: a list the callee returned, which the service
            // refuses at run time if it is no list. A box whose kind the
            // translation knows and that is no list (an instance, a class box,
            // a function value) is never one: [`Self::for_refused`] names it.
            // A module-level binding the module body knows to be a list is
            // that list inside the function too.
            ExprKind::Name(name) => {
                self.env.get(name).is_some_and(|value| {
                    self.lists.contains(value)
                        || (self.is_box(value)
                            && self.type_of(value) != Type::Function
                            && !self.instances.contains_key(value)
                            && !self.class_boxes.contains_key(value))
                }) || self
                    .module_binding(name)
                    .is_some_and(|binding| binding.collection == Some(Collection::List))
            }
            _ => false,
        };
        if !known {
            return Ok(None);
        }
        self.list_domain("a `for` loop over a list", iter.span)?;
        Ok(Some(self.list_operand(iter, script)?))
    }
    /// The refusal of a `for` loop whose iterable [`Self::for_list`] took for
    /// none (the decision (550)): over a name, the name and the kind of its
    /// value when the translation knows it, with the form the loop needs. A
    /// parameter written without an annotation is an integer (D0025): the
    /// refusal names the two annotations that translate, and no call site
    /// decides the kind of its argument. A name whose kind the translation
    /// cannot tell says so. `None` for any other iterable, which keeps the
    /// name of the statement.
    pub(super) fn for_refused(&self, iter: &Expr) -> Option<String> {
        const NEEDS: &str = "the loop needs a list, a dict or a string the compiler knows";
        let ExprKind::Name(name) = &iter.node else {
            return None;
        };
        let untold =
            || format!("a `for` loop over `{name}`, whose kind the compiler cannot tell: {NEEDS}");
        let of_kind =
            |kind: String| format!("a `for` loop over `{name}`, which is {kind}: {NEEDS}");
        if let Some(value) = self.env.get(name) {
            // While the body left it its integer (D0025); assigned a value of
            // another kind, the parameter is named as any local is.
            if self.unannotated.contains(name) && self.type_of(value) == Type::Int {
                return Some(format!(
                    "a `for` loop over `{name}`, a parameter without an annotation, which is an integer: \
                     annotate it `{name}: str` to loop over its characters, or `{name}: list` to loop \
                     over its elements"
                ));
            }
            return Some(of_kind(match self.collection_of(value) {
                Some(Collection::Instance) => "an instance".to_owned(),
                Some(Collection::Class) => "a class".to_owned(),
                _ => describe_type(&self.type_of(value)),
            }));
        }
        let Some(binding) = self.module_binding(name) else {
            return Some(untold());
        };
        Some(match (&binding.ty, binding.collection) {
            (_, Some(Collection::Instance)) => of_kind("an instance".to_owned()),
            (_, Some(Collection::Class)) => of_kind("a class".to_owned()),
            (Type::Int | Type::Float | Type::Bool | Type::Str | Type::Function, _) => {
                of_kind(describe_type(&binding.ty))
            }
            _ => untold(),
        })
    }
    /// `break` or `continue` of the innermost loop.
    pub(super) fn leave_loop(&mut self, break_: bool, span: Span) -> Result<(), Outside> {
        let Some(loopy) = self.loops.last() else {
            return Err(Outside::new(
                if break_ {
                    "a `break` outside a loop"
                } else {
                    "a `continue` outside a loop"
                },
                span,
            ));
        };
        let (target, args) = if break_ {
            let carried = loopy.carried.clone();
            let params = loopy.exit_params.clone();
            let keyword = loopy.keyword;
            let exit = loopy.exit.clone();
            let args = self.loop_args(&carried, &params, keyword)?;
            // The break passes its values to the exit parameters: the proof
            // of an exit parameter reads them (AZ-0200).
            self.note_string_break(args.clone());
            (exit, args)
        } else {
            (loopy.head.clone(), self.back_edge_args()?)
        };
        self.terminate(Terminator::Jump {
            target,
            args,
            loc: self.lines.loc(span.start),
        });
        self.dead = true;
        Ok(())
    }
}
