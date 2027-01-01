//! A `try` statement (AZ-0157): its body lifted into a function of the module (`lifted`), the
//! guarded call, the block of the `catch` clause and the `finally` on both paths (`try_statement`).
//! It hands the method to the translation; it reads the environment, the types, the blocks and the
//! lifted functions of `Builder`.

use std::collections::HashMap;

use azro_ast::{FnDef, Span, Stmt, TryCatch};
use azro_ir::{FnName, Op, Param, Terminator, Type, ValueId};

use super::{
    Builder, Outside, Refusal, Script, bindings_of, leaving, lifted, managed_path_refusal,
    nested_function, translate_in, uses_of,
};

impl<'a> Builder<'a> {
    /// A `try` statement with its `catch` clause and its `finally` body
    /// (AZ-0157, the design D-A). The body is lifted into a function
    /// `@<try L:C>` of result `none`, named by the position of the `try` and
    /// built as a lambda is ([`Self::lambda`]): every parameter or local of
    /// the enclosing function that the body reads is captured by value
    /// through the environment a `fn.closure` builds here, and the body
    /// assigns none of them. A `try` written in a `finally` is translated on
    /// both paths of the `try` of the `finally` and lifted once: the path
    /// after the first calls the function the first lifted
    /// ([`Self::lift_once`]). The statement is a guarded call: an error of
    /// the body reaches the block `c` with the error left pending. The normal
    /// path runs `finally` and jumps to the merge. The block `c` reads the
    /// code (`err.code`), takes the error (`err.take`) and binds the name of
    /// the clause to its text when the clause names one, runs `catch` then
    /// `finally`, and jumps to the merge; without a clause, `c` runs
    /// `finally` and ends with `raise.err`, so the original error continues
    /// outward with its text. The two paths merge as the arms of an `if` do
    /// ([`Self::merge_paths`]).
    ///
    /// Refused by name: the statement inside a `mem explicit` function
    /// (E-MEM-MANAGED: the take builds a managed string on the managed
    /// heap); an assignment inside the body to a local of the enclosing
    /// function; a function definition inside the body or inside the
    /// `finally` (AZ-0168, [`nested_function::definition_in`]); a `return`,
    /// `break` or `continue` that crosses the `try`,
    /// from its body or from its `catch` clause, and a `raise`, `return`,
    /// `break` or `continue` written in the body of its `finally`, which
    /// runs on the two paths of the `try` ([`leaving::signal_leaving`]); a
    /// `try` in a `finally` whose body the two paths do not give the same
    /// names of the same types ([`Self::lift_once`]).
    pub(super) fn try_statement(
        &mut self,
        body: &[Stmt],
        catch_clause: Option<&TryCatch>,
        finally_body: Option<&[Stmt]>,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        if self.explicit {
            return Err(Outside::new(
                &managed_path_refusal(
                    "a `try` statement inside a `mem explicit` function",
                    "the `catch` block reads the text of the error through R42, which creates a \
                     managed string on the managed heap",
                ),
                span,
            ));
        }
        // A signal that leaves one of the three blocks, each in its order:
        // the refusal names the signal, the block it stands in and its
        // position.
        let clauses = catch_clause.map(|catch| catch.body.as_slice());
        for (list, block) in [
            (Some(body), leaving::Block::Body),
            (clauses, leaving::Block::Catch),
            (finally_body, leaving::Block::Finally),
        ]
        .into_iter()
        .filter_map(|(list, block)| list.map(|list| (list, block)))
        {
            if let Some(leaving) = leaving::signal_leaving(list, false, block) {
                return Err(Outside::new(&leaving.refusal(), leaving.at));
            }
        }
        // A function definition in the lifted body or in the `finally` of the
        // `try` (AZ-0168): refused by name where the definition stands.
        if let Some(at) = nested_function::definition_in(body) {
            return Err(Outside::new(nested_function::IN_TRY_BODY, at));
        }
        if let Some(at) = finally_body.and_then(nested_function::definition_in) {
            return Err(Outside::new(nested_function::IN_FINALLY, at));
        }
        for (name, at) in bindings_of(body) {
            if self.env.contains_key(&name) {
                return Err(Outside::new(
                    &format!(
                        "an assignment to `{name}` inside the body of a `try`, where `{name}` is a \
                         local of the enclosing function: the body is lifted into a function of its \
                         own, which receives the locals it reads by value; an assignment inside the \
                         body to a local of the enclosing function is outside this slice"
                    ),
                    at,
                ));
            }
        }
        // The captures, as a lambda's: a name the body reads that is a
        // parameter or a local of the enclosing function. A function of the
        // file resolves in the lifted function as its callee; a module-level
        // binding a function reads is loaded there as it is here. The body
        // may give a captured list to a call that changes its elements, so
        // the elements of a captured list are no longer known here
        // ([`Self::value_given_away`]).
        let (read, _) = uses_of(body);
        let mut captured: Vec<(String, ValueId)> = Vec::new();
        for name in &read {
            if let Some(value) = self.env.get(name) {
                captured.push((name.clone(), value.clone()));
            }
        }
        for (_, value) in &captured {
            self.value_given_away(value);
        }
        let captured_values: Vec<ValueId> = captured
            .iter()
            .map(|(_, value)| {
                let ty = self.type_of(value);
                // A box is captured as it is; a scalar takes its box.
                if matches!(ty, Type::Dynamic | Type::Union(_) | Type::Function) {
                    value.clone()
                } else {
                    self.boxed(value, span)
                }
            })
            .collect();
        let capture_names: Vec<String> = captured.iter().map(|(name, _)| name.clone()).collect();
        let capture_types: Vec<(String, Type)> = captured
            .iter()
            .map(|(name, value)| (name.clone(), self.type_of(value)))
            .collect();
        let at = self.lines.loc(span.start);
        let name = format!("<try {}:{}>", at.line, at.column);
        // The body is lifted once: a `try` in a `finally` is translated on
        // both paths of the `try` of the `finally`, and the path after the
        // first calls the function the first lifted when it gives the body
        // the same names of the same types (AZ-0175; [`Builder::lift_once`]).
        let lift = self
            .lift_once(lifted::Construct::Try, &name, &capture_types)
            .map_err(|refusal| Outside::new(&refusal, span))?;
        if lift {
            let def = FnDef {
                name: name.clone(),
                params: Vec::new(),
                return_ty: None,
                body: body.to_vec(),
                mem_explicit: None,
                is_async: false,
                contracts: Vec::new(),
            };
            // The environment precedes the parameters of a lifted lambda; the
            // body of a `try` has no parameter of its own.
            let environment = (!capture_names.is_empty()).then(|| {
                let env = Param {
                    name: ValueId::new(format!("{name}.env")),
                    ty: Type::Function,
                };
                (env, capture_types.clone())
            });
            let callees = self.callees.clone();
            let dict_callees = self.dict_callees.clone();
            let translated = translate_in(
                &def,
                span,
                Vec::new(),
                &callees,
                self.results,
                self.provisional,
                self.lines,
                false,
                &dict_callees,
                &HashMap::new(),
                self.imports,
                self.units,
                // The lifted body reads the module-level bindings its enclosing
                // function reads (AZ-0149), and knows the classes of its file
                // (AZ-0158), as a lifted lambda does.
                self.module_bindings,
                environment,
                self.classes,
            )
            .map_err(|refusal| match refusal {
                Refusal::Outside(outside) => outside,
                Refusal::Ownership(_) => unreachable!("a `try` is never under the modifier"),
            })?;
            self.lambdas.extend(translated.lambdas);
            self.declarations.extend(translated.declarations);
            self.lambdas.push(translated.function);
        }
        // The guarded call: the environment of the lifted body is its one
        // argument when the body captures; the error of the body goes to `c`.
        let args: Vec<ValueId> = if capture_names.is_empty() {
            Vec::new()
        } else {
            vec![self.compute_typed(
                "f",
                Op::FnClosure {
                    callee: FnName::new(name.clone()),
                    captured: captured_values,
                },
                Type::Function,
                span,
            )]
        };
        let catch = self.fresh_label();
        let normal = self.fresh_label();
        let merge = self.fresh_label();
        let loc = self.lines.loc(span.start);
        self.compute_typed(
            "t",
            Op::Call {
                callee: FnName::new(name),
                args,
                catch: Some(catch.clone()),
            },
            Type::None,
            span,
        );
        // The block of the call ends here and the normal path continues in
        // its own block, as the block of a condition ends before the arms of
        // an `if`: the blocks the catch path closes then follow the block of
        // the call, whose error reaches them.
        let call_block = self.take(normal.clone());
        self.close(
            call_block,
            Terminator::Jump {
                target: normal,
                args: Vec::new(),
                loc,
            },
        );
        // The facts of an ordinary function are not replayed (`translate_in`),
        // and a `try` stands in no other: the events of the two paths are cut
        // away, so the facts of the statements after the `try` stay in order.
        let before = self.env.clone();
        let mark = script.mark();
        let resumed_normal = match finally_body {
            Some(list) => self.conditional_body(list, script),
            None => Ok(()),
        };
        let normal_env = std::mem::replace(&mut self.env, before.clone());
        // The open block becomes the block of the catch path.
        let normal_tail = self.take(catch.clone());
        script.cut(mark);
        let normal_dead = self.dead;
        resumed_normal?;

        // The catch path: the code, then the text of the pending error, which
        // clears it; the block starts with the two reads (V6). The text is a
        // string box that carries a handle: the string plan proves the take
        // one on every edge (the rule 8 of `azro_ir::strings`, AZ-0338), so
        // the concatenation and the interpolation join it as it is.
        let code = self.compute_typed("k", Op::ErrCode, Type::Int, span);
        let text = self.compute_typed("e", Op::ErrTake, Type::Dynamic, span);
        self.built_strings.insert(text.clone());
        let mark = script.mark();
        let caught = match catch_clause {
            Some(catch) => {
                if let Some(err_var) = &catch.err_var {
                    self.env.insert(err_var.clone(), text.clone());
                }
                self.conditional_body(&catch.body, script)
            }
            None => Ok(()),
        };
        // The name of the clause lives in the clause alone: the `finally` of
        // this path and the merge find the name as it was before the `try`.
        if let Some(catch) = catch_clause
            && let Some(err_var) = &catch.err_var
        {
            match before.get(err_var) {
                Some(value) => {
                    self.env.insert(err_var.clone(), value.clone());
                }
                None => {
                    self.env.remove(err_var);
                }
            }
        }
        let resumed_catch = match finally_body {
            Some(list) => self.conditional_body(list, script),
            None => Ok(()),
        };
        let catch_env = std::mem::replace(&mut self.env, before.clone());
        // Without a clause the original error continues outward: the code and
        // the text R42 took are restored by R43, and the error edge follows.
        // The block of the catch path ends with the restore, unless a
        // `finally` on this path ended it already.
        if catch_clause.is_none() && !self.dead {
            self.raising = true;
            let pending = self.take(merge.clone());
            self.close(pending, Terminator::RaiseErr { code, text, loc });
            self.dead = true;
        }
        // The open block is the tail of the catch path: empty when the path
        // ended; the merge starts in it.
        let catch_tail = self.take(merge.clone());
        script.cut(mark);
        let catch_dead = self.dead;
        caught?;
        resumed_catch?;
        self.merge_paths(
            normal_env,
            catch_env,
            normal_tail,
            catch_tail,
            normal_dead,
            catch_dead,
            merge,
            "defined on one path of a `try` only",
            span,
        )?;
        Ok(())
    }
}
