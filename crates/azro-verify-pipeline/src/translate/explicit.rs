//! The explicit memory domain (AZ-0145): the refusal of its forms outside
//! a `mem explicit` function (E-MEM-EXIT) and of a managed object inside
//! one (E-MEM-MANAGED), and the translation of its statements — the owners
//! (`own o = alloc T(v)`, `release(o)`, `*o`), the references (`let r = &o`,
//! the copy of a reference) and the points of its conditionals in the
//! Typed IR (A7). It hands the refusals and these methods to the
//! translation; it reads the owners, the references and the headers of
//! `Builder`.

use azro_ast::{Expr, ExprKind, Span, TypeExpr};
use azro_ir::{BLOCK_ALIGN, Op, Type, ValueId};

use super::{Builder, Outside, RELEASE, Script, describe_type, type_text};
use azro_ownership::Position;

/// The identifier of the refusal of an explicit form outside a `mem explicit`
/// function (proposal, line 37).
pub(super) const MEM_EXIT: &str = "E-MEM-EXIT";

/// The refusal of an explicit form outside a `mem explicit` function.
pub(super) fn mem_exit(construct: &str, span: Span) -> Outside {
    Outside::new(
        &format!("{construct} outside a `mem explicit` function ({MEM_EXIT})"),
        span,
    )
}

/// The identifier of the refusal of a construct that creates a managed
/// object inside a `mem explicit` function (AZ-0145, the decision (226), on
/// the mandate of the owner: the call path of an explicit program does no
/// work of the collector).
pub(crate) const MEM_MANAGED: &str = "E-MEM-MANAGED";

/// The refusal of a construct that creates a managed object inside a
/// `mem explicit` function: the message names the construct and the rule.
pub(super) fn mem_managed(construct: &str, span: Span) -> Outside {
    Outside::new(
        &format!(
            "{construct}, which creates a managed object on the managed heap: a `mem explicit` function \
             creates no managed object, so that its call path does no work of the collector \
             ({MEM_MANAGED})"
        ),
        span,
    )
}

/// The message of the refusal of a construct that puts a managed object on
/// the call path of a `mem explicit` function: the `form` of the construct
/// (a call, a parameter), the rule and E-MEM-MANAGED (AZ-0145; VERIFY-49,
/// F3). The refusals of the list forms, which share the rule, are written by
/// [`Builder::list_domain`].
pub(super) fn managed_refusal(form: &str, kind: &str) -> String {
    managed_path_refusal(
        form,
        &format!("a {kind} is a managed object on the managed heap"),
    )
}

/// The message of the refusal of a call whose result is a box of a kind the
/// translation does not know (VERIFY-63, R4): whatever the callee builds — a
/// list, or values its `return` statements do not agree on — it puts a
/// managed object on the call path of its caller, and the refusal names that
/// alone, not a kind.
pub(super) fn managed_boxed_call(form: &str) -> String {
    managed_path_refusal(
        form,
        "the result is a box, a managed object the callee puts on the call path of its caller",
    )
}

/// The refusal of `form` with `what` naming the managed object of the call
/// path.
pub(super) fn managed_path_refusal(form: &str, what: &str) -> String {
    format!(
        "{form} inside a `mem explicit` function, which holds owners and references of the explicit \
         memory domain alone: {what}, and a `mem explicit` function creates no managed object, so \
         that its call path does no work of the collector ({MEM_MANAGED})"
    )
}

/// The message of the refusal of a read of the module-level binding `name`,
/// whose value is of type `ty`, inside a `mem explicit` function (AZ-0149;
/// C-3 of the review VERIFY-70): `load.global` is no managed instruction,
/// but the value the function reads may be a managed object of the heap. A
/// scalar binding is not refused: its box is unboxed through R16, which
/// allocates nothing and never collects.
pub(super) fn managed_binding_refusal(name: &str, ty: &Type) -> String {
    managed_path_refusal(
        &format!("a read of the module-level binding `{name}`"),
        &format!(
            "{} may be a managed object on the managed heap (a list, a dict or a built string), \
             which the call path would read",
            describe_type(ty)
        ),
    )
}

impl<'a> Builder<'a> {
    /// A7: the header of a conditional of an explicit function, published as
    /// a statement of its own. Its span is the condition; a position inside
    /// it resolves to the entry of the terminator of the block that holds
    /// the condition, which is `after`, the point before the branch. The
    /// analysis places a site that follows a last use in the header before
    /// that branch (VERIFY-24, F1.1): resolved to the whole conditional, the
    /// site was lowered after the merge, and a rebind of the owner in the
    /// arms then read through the block released and released it twice.
    pub(super) fn header(&mut self, condition: &Expr, at: crate::IrPoint) {
        if !self.explicit {
            return;
        }
        self.headers.push(crate::StatementPoint {
            start: self.lines.position(condition.span.start),
            end: self.lines.position(condition.span.end),
            at,
            after: self.point(),
        });
    }
    /// The index of the owner local `name`, when the function declared one.
    pub(super) fn owner_index(&self, name: &str) -> Option<usize> {
        self.owners.iter().position(|owner| owner.name == name)
    }
    /// Whether `name` is an owner local of the function.
    pub(super) fn is_owner(&self, name: &str) -> bool {
        self.owner_index(name).is_some()
    }
    /// Whether `name` is a local bound to a value of the explicit domain: an
    /// owner, or a reference.
    pub(super) fn is_explicit_local(&self, name: &str) -> bool {
        self.is_owner(name) || self.references.contains(name)
    }
    /// Whether `name` is a local of the function before an assignment
    /// defines it.
    pub(super) fn is_defined(&self, name: &str) -> bool {
        self.env.contains_key(name)
    }
    /// Whether the ownership facts name `name`: a parameter, a local, an
    /// owner or a reference of the function, which has a place in its frame.
    /// A module-level binding has none (AZ-0149) — its value is loaded from
    /// the slot of the module — so a `return`, an assignment or a call that
    /// holds it records no use of a place for it: the replay of the facts
    /// looks every name it receives up among the locals.
    pub(super) fn holds_a_place(&self, name: &str) -> bool {
        self.is_defined(name)
    }
    /// The ownership event of an assignment that stores a computed value
    /// into `name`: a write when `name` is a local already, and its
    /// declaration otherwise. The native entry defines a name nothing
    /// defined yet, as a `let` does, and the script of a `mem explicit`
    /// function must hold that declaration before any write into it: the
    /// replay looks the local up (AZ-0145; the panic F5 of VERIFY-51 names).
    pub(super) fn assigned(&self, name: &str, defined: bool, script: &mut Script, at: Position) {
        if defined {
            script.write(name, at);
        } else {
            script.local(name, at);
        }
    }
    /// The element type of an allocation `alloc T(v)`: `int` or `float`, the
    /// two element types of the first slice (V11). Anything else is refused
    /// by name, as is a written alignment, which waits for its slice.
    pub(super) fn element_type(
        ty: &TypeExpr,
        align: Option<u32>,
        span: Span,
    ) -> Result<Type, Outside> {
        if let Some(align) = align {
            return Err(Outside::new(
                &format!(
                    "the alignment `align {align}` of an allocation of the explicit memory domain, \
                     which waits for a later slice (E-MEM-LAYOUT)"
                ),
                span,
            ));
        }
        match ty {
            TypeExpr::Name(name) if name == "int" => Ok(Type::Int),
            TypeExpr::Name(name) if name == "float" => Ok(Type::Float),
            _ => Err(Outside::new(
                &format!(
                    "an explicit block of `{}`, where the first slice admits `int` and `float`",
                    type_text(ty)
                ),
                span,
            )),
        }
    }
    /// The one argument of `expr` when it is the explicit release
    /// `release(o)`: a call of the name `release` that no parameter, no local,
    /// no function of the file and no module-level binding binds, with one
    /// positional argument (AZ-0145, section 1.4: the release is recognised
    /// by its name, as `print` is; BIND-7: a module-level binding of the name
    /// wins inside a function, and the call is then a call of that binding,
    /// refused by name in a `mem explicit` function as every call through a
    /// function value is). `None` in an ordinary function, where the name is a
    /// call, and for a call of any other name or with another number of
    /// arguments: that call is decided by the rules of every call
    /// ([`Builder::call`]). The argument is read only once the
    /// conditions hold (`then`, not `then_some`: the closure runs after the
    /// test), so a call with no argument is not an index out of bounds
    /// (AZ-0145, the repair of F-T17-3 of TYPES-17).
    pub(super) fn release_call<'e>(&self, expr: &'e Expr) -> Option<&'e Expr> {
        if !self.explicit {
            return None;
        }
        let ExprKind::Call {
            callee,
            args,
            kwargs,
        } = &expr.node
        else {
            return None;
        };
        let ExprKind::Name(name) = &callee.node else {
            return None;
        };
        (kwargs.is_empty()
            && name == RELEASE
            && !self.env.contains_key(name)
            && !self.is_function_of_file(name)
            && self.module_binding(name).is_none()
            && args.len() == 1)
            .then(|| &args[0])
    }
    /// `release(o)`: the explicit release of an owner (R21 at run time). The
    /// argument is an owner local that holds a value here; the instruction
    /// defines no value and raises nothing. In the facts the release moves
    /// the value out of the owner, so a later use is refused by the analysis.
    pub(super) fn release(
        &mut self,
        span: Span,
        place: &Expr,
        script: &mut Script,
    ) -> Result<(), Outside> {
        let ExprKind::Name(name) = &place.node else {
            return Err(Outside::new(
                "`release(v)` with an argument that is not the name of an owner",
                place.span,
            ));
        };
        if !self.is_owner(name) {
            return Err(Outside::new(
                &format!("`release({name})`, where `{name}` is not an owner declared with `own`"),
                place.span,
            ));
        }
        let owner = self.owner_value(name, place.span, script)?;
        self.emit(None, None, Op::MemBlockRelease { owner }, span);
        script.release(name, self.lines.position(span.start));
        Ok(())
    }
    /// The value of the owner local `name`, which must hold one on every
    /// path that reaches `span`: a use of an owner that a branch initialized
    /// only on some paths is refused here, by name and with the position
    /// (A2: such a local has no value of the IR after the join). The read
    /// is recorded in the facts.
    pub(super) fn owner_value(
        &mut self,
        name: &str,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let Some(value) = self.env.get(name).cloned() else {
            return Err(Outside::new(
                &format!(
                    "a use of the owner `{name}`, which is not initialized on every path that reaches it"
                ),
                span,
            ));
        };
        script.read(name, self.lines.position(span.start));
        Ok(value)
    }
    /// Declares the owner local `name` (AZ-0145, A2): the local has one frame
    /// slot and one layout, whose element type is the one the source wrote
    /// (`own o: float`) and `int` when the declaration writes none (`own o`):
    /// a later allocation of another element type is refused by name, and the
    /// refusal names the default. In the facts the local is an owner of pure
    /// memory, not initialized.
    pub(super) fn declare_owner(
        &mut self,
        name: &str,
        element: Option<Type>,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        if self.is_parameter(name) {
            return Err(Outside::new(
                &format!("an owner `{name}` that shadows the parameter `{name}`"),
                span,
            ));
        }
        if self.is_owner(name) {
            return Err(Outside::new(
                &format!("the owner `{name}`, which is declared already"),
                span,
            ));
        }
        if self.env.contains_key(name) {
            return Err(Outside::new(
                &format!(
                    "the owner `{name}`, which names a local of the function already: \
                     an owner is declared by its first `own`"
                ),
                span,
            ));
        }
        self.owners.push(crate::OwnerLocal {
            name: name.to_owned(),
            element: element.unwrap_or(Type::Int),
            align: BLOCK_ALIGN,
            values: Vec::new(),
        });
        script.owner(name, self.lines.position(span.start));
        Ok(())
    }
    /// The value of `expr`, which initializes a block whose element type is
    /// `element`: the value must be of that type, as the verifier requires of
    /// `mem.block.alloc` (V11); a conversion is not invented.
    pub(super) fn element_value(
        &mut self,
        expr: &Expr,
        element: &Type,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let value = self.expr(expr, script)?;
        let ty = self.type_of(&value);
        if &ty != element {
            return Err(Outside::new(
                &format!(
                    "the value of an explicit block of `{element}`, which is {}",
                    describe_type(&ty)
                ),
                span,
            ));
        }
        Ok(value)
    }
    /// `own o = alloc T(v)` or `o = alloc T(v)`: one allocation through R20,
    /// whose result is bound to the owner local `o`. The layout of `o` is
    /// fixed by its first allocation: a second allocation of another element
    /// type is refused (A5, one layout per owner local, since the release
    /// recomputes the layout from the type). In the facts the statement is
    /// an initialization of the owner, which the analysis reads as releasing
    /// any value it held before.
    pub(super) fn bind_owner(
        &mut self,
        name: &str,
        value: ValueId,
        element: Type,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        let index = self.owner_index(name).expect("an owner local");
        let owner = &self.owners[index];
        if owner.element != element || owner.align != BLOCK_ALIGN {
            let held = owner.element.clone();
            return Err(Outside::new(
                &format!(
                    "an explicit block of `{element}` into the owner `{name}`, which holds `{held}` \
                     (the element type of its declaration, `int` when `own {name}` wrote none): \
                     one layout per owner (the release recomputes the layout from the type)"
                ),
                span,
            ));
        }
        let result = self.compute_typed(
            "o",
            Op::MemBlockAlloc {
                value,
                align: BLOCK_ALIGN,
            },
            Type::Own {
                element: Box::new(element),
                align: BLOCK_ALIGN,
            },
            span,
        );
        self.env.insert(name.to_owned(), result.clone());
        self.owners[index].values.push(result);
        script.init(name, self.lines.position(span.start));
        Ok(())
    }
    /// `r = &o`, `let r = &o`: the shared borrow of the owner `o` (rule 3 of
    /// the proposal); the reference is the address of the block of `o`, no
    /// service is called. `r` becomes a reference local, declared in the
    /// facts as a shared reference; a local that holds another kind of value
    /// is refused.
    pub(super) fn borrow_into(
        &mut self,
        name: &str,
        place: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        let ExprKind::Name(owner) = &place.node else {
            return Err(Outside::new(
                "a borrow `&p` of a place that is not the name of an owner: the first slice borrows an owner by its name",
                place.span,
            ));
        };
        if !self.is_owner(owner) {
            return Err(Outside::new(
                &format!(
                    "a borrow `&{owner}`, where `{owner}` is not an owner declared with `own`"
                ),
                place.span,
            ));
        }
        let value = self.owner_value(owner, place.span, script)?;
        let Type::Own { element, .. } = self.type_of(&value) else {
            unreachable!("the value of an owner local has the type of an owner");
        };
        let result = self.compute_typed(
            "r",
            Op::MemBlockBorrow { owner: value },
            Type::Ref { element },
            span,
        );
        let at = self.lines.position(span.start);
        if self.declare_reference(name, span)? {
            script.ref_local(name, at);
        }
        self.env.insert(name.to_owned(), result);
        script.borrow(name, owner, at);
        Ok(())
    }
    /// `s = r` for a reference `r`: the copy of the holder of a loan, which
    /// keeps the owner of `r` live as long as `s` is. `s` becomes a reference
    /// local.
    pub(super) fn copy_reference(
        &mut self,
        name: &str,
        source: &str,
        value: ValueId,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        let at = self.lines.position(span.start);
        if self.declare_reference(name, span)? {
            script.ref_local(name, at);
        }
        self.env.insert(name.to_owned(), value);
        script.copy(name, source, at);
        Ok(())
    }
    /// The local `name` receives a reference: it is declared as a reference
    /// local when it is new, and must be one when it exists. Returns whether
    /// it is new, so that the caller declares it in the facts.
    fn declare_reference(&mut self, name: &str, span: Span) -> Result<bool, Outside> {
        if self.is_parameter(name) {
            return Err(Outside::new(
                &format!("a reference `{name}` that shadows the parameter `{name}`"),
                span,
            ));
        }
        if self.is_owner(name) {
            return Err(Outside::new(
                &format!("a reference assigned to the owner `{name}`"),
                span,
            ));
        }
        if !self.references.insert(name.to_owned()) {
            return Ok(false);
        }
        if self.env.contains_key(name) {
            self.references.remove(name);
            return Err(Outside::new(
                &format!(
                    "a reference assigned to `{name}`, which holds a value that is not a reference"
                ),
                span,
            ));
        }
        Ok(true)
    }
}
