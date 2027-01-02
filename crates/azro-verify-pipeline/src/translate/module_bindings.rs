//! The module-level bindings a function reads and stores (AZ-0149): the slot, the type and the
//! collection or the class of the value of a binding ([`ModuleBinding`], [`Collection`]), what the
//! module body keeps of a name it binds (`collection_of`, `note_binding`), and the value of a name
//! in a function — a local, a function of the file or a module-level binding (`name`,
//! `module_load`, `store_module_binding`). It hands these to the translation; it reads the
//! environment, the types, the collections, the classes, the imports and the slots of `Builder`.

use azro_ast::Span;
use azro_ir::{Op, SlotId, Type, ValueId};

use super::{
    Builder, Imported, MEM_MANAGED, Outside, Script, managed_binding_refusal, module_calls,
    nullable,
};

/// The collection a `dynamic` module-level binding holds, as the translation
/// of the module body knows it (AZ-0149): every value the body binds to the
/// name is a list, or every one is a dict. A function that reads the binding
/// then knows the collection it indexes, stores into or appends to, as the
/// body knows its own value. A name the body binds to values of two kinds,
/// or to a value that is no collection, is no collection for a function.
/// A class box or an instance a binding holds is published the same way
/// (AZ-0158): a function then constructs through the class, and reads,
/// stores or calls on the instance.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Collection {
    List,
    Dict,
    Class,
    Instance,
}

/// A module-level binding a function may read (AZ-0149).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleBinding {
    /// The type of its value.
    pub ty: Type,
    /// The collection its value is, for a `dynamic` binding the module body
    /// knows one for ([`Collection`]); `None` for every other binding.
    pub collection: Option<Collection>,
    /// The class a [`Collection::Class`] binding holds, or the class an
    /// [`Collection::Instance`] binding instantiates (AZ-0158); `None` for
    /// every other binding.
    pub class: Option<String>,
    /// Whether the module body built the value the binding holds as a string
    /// (a concatenation, a repetition, an interpolation): a string box the
    /// Typed IR types `dynamic` (the decision (561)). The module body
    /// publishes the strings it built in [`Translated::built_strings`].
    pub built_string: bool,
}

impl ModuleBinding {
    /// Whether the binding holds a string: typed `str`, or a string the
    /// module body built. The one place the kind of a binding is stated for
    /// the strings (the decisions (556) and (561)): a function reads it as a
    /// string, the services of a string alone, the forms the string plan of
    /// the Typed IR decides staying refused on its box as on any box read
    /// from a slot.
    pub fn holds_string(&self) -> bool {
        self.ty == Type::Str || self.built_string || self.int_and_str()
    }

    /// Whether the binding holds an `int` or a `str`, and nothing else
    /// (AZ-0361; T5): the module body publishes it as the union `int | str`
    /// ([`Builder::locals`]), a function reads it as a box, and a binary
    /// operation on that box dispatches on its kind
    /// ([`Builder::member_dispatch`]).
    pub fn int_and_str(&self) -> bool {
        matches!(&self.ty, Type::Union(members)
            if members.len() == 2 && members.contains(&Type::Int) && members.contains(&Type::Str))
    }
}

/// The module-level slot of the binding `name` (AZ-0149): the slot the module
/// body stores and a function loads.
pub fn module_slot(name: &str) -> SlotId {
    SlotId::new(format!("global.{name}"))
}

impl<'a> Builder<'a> {
    /// The collection `value` is, when the builder knows it to be a list, a
    /// dict, a class box or an instance; `None` for any other value.
    pub(super) fn collection_of(&self, value: &ValueId) -> Option<Collection> {
        if self.lists.contains(value) {
            Some(Collection::List)
        } else if self.dicts.contains(value) {
            Some(Collection::Dict)
        } else if self.class_boxes.contains_key(value) {
            Some(Collection::Class)
        } else if self.instances.contains_key(value) {
            Some(Collection::Instance)
        } else {
            None
        }
    }
    /// The module body binds `name` to `value` (AZ-0149): the collection of
    /// the binding stays the one of the values bound to it so far while they
    /// agree, and becomes none as soon as one differs. A function that reads
    /// the binding is told a collection only when every value the body gives
    /// the name is that collection, whatever the path the body takes. The
    /// class of a binding that holds a class box or an instance follows the
    /// same rule (AZ-0158).
    pub(super) fn note_binding(&mut self, name: &str, value: &ValueId) {
        let holds = self.collection_of(value);
        let collection = self.collections.entry(name.to_owned()).or_insert(holds);
        if *collection != holds {
            *collection = None;
        }
        // A function value a binding holds alone is published the same way
        // (AZ-0167): a function reading the binding binds the arguments of
        // its call by the signature of that function.
        let class = self
            .class_boxes
            .get(value)
            .or_else(|| self.instances.get(value))
            .or_else(|| self.function_of.get(value))
            .cloned();
        let recorded = self
            .classes_of
            .entry(name.to_owned())
            .or_insert(class.clone());
        if *recorded != class {
            *recorded = None;
        }
        // The kinds the binding holds (AZ-0361, T5): the type of each value
        // bound to the name, a built string being a `str` and any other box
        // `dynamic`; at most three are kept, enough to tell two from more.
        let kind = if self.is_proven_string(value) {
            Type::Str
        } else {
            self.type_of(value)
        };
        let kinds = self.binding_kinds.entry(name.to_owned()).or_default();
        if !kinds.contains(&kind) && kinds.len() < 3 {
            kinds.push(kind);
        }
    }
    /// Why `name` is no value of the function: neither a parameter nor a
    /// local, or a name an import bound (AZ-0121), which the native path
    /// calls and never gives a value to.
    pub(super) fn unbound(&self, name: &str) -> String {
        // A name an import of a unit bound (AZ-0306): a function of another
        // unit is called and never passed, and a module binding is called
        // through.
        if let Some(construct) = self.unit_unbound(name) {
            return construct;
        }
        match self.imports.get(name) {
            Some(Imported::Module(module)) => format!(
                "`{name}`, which an import binds to the module `{module}`: the native path calls \
                 its functions ({}) and gives no value to a module",
                module_calls(module, name)
            ),
            Some(Imported::Function {
                module,
                name: function,
            }) => format!(
                "`{name}`, which an import binds to `{function}` of the module `{module}`: the \
                 native path calls it (`{name}(x)`) and gives no value to a function"
            ),
            None => format!("`{name}`, which is neither a parameter nor a local of the function"),
        }
    }
    pub(super) fn name(
        &mut self,
        name: &str,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let value = match self.env.get(name).cloned() {
            Some(value) => value,
            None => {
                // A function of the file used as a value (AZ-0066, slice 1): the box
                // of its descriptor, through `fn.ref`. The verification keeps to its
                // fragment, and an explicit function holds no function value: a call
                // of one may put a managed object on the call path.
                if self.executable() && self.is_function_of_file(name) {
                    if self.explicit {
                        return Err(Outside::new(
                            &format!(
                                "the function `{name}` as a value inside a `mem explicit` function: a call of \
                             the value may put a managed object on the call path ({MEM_MANAGED})"
                            ),
                            span,
                        ));
                    }
                    // The name is read here: a reference above the definition of
                    // the function is a read before a definition, as a call is.
                    script.read(name, self.lines.position(span.start));
                    return Ok(self.function_value(name, span));
                }
                // A module-level binding read inside a function (AZ-0149): the
                // box of its module-level slot, unboxed to a scalar kind. A
                // `mem explicit` function reads a scalar or the null value
                // alone (C-3 of the review VERIFY-70; the decision (226)): a
                // binding of any other type may hold a managed object, a list,
                // a dict or a built string, whose box carries a global handle.
                match self.module_binding(name) {
                    Some(binding) => {
                        if self.explicit
                            && !matches!(
                                binding.ty,
                                Type::Int | Type::Float | Type::Bool | Type::None
                            )
                        {
                            return Err(Outside::new(
                                &managed_binding_refusal(name, &binding.ty),
                                span,
                            ));
                        }
                        return Ok(self.module_load(name, &binding, span));
                    }
                    None => return Err(Outside::new(&self.unbound(name), span)),
                }
            }
        };
        script.read(name, self.lines.position(span.start));
        Ok(value)
    }
    /// The module-level binding `name`, when a function may read it.
    pub(super) fn module_binding(&self, name: &str) -> Option<ModuleBinding> {
        self.module_bindings.as_ref()?.get(name).cloned()
    }
    /// A read of the module-level binding `name` inside a function (AZ-0149):
    /// `load.global` of its slot gives a box; a scalar binding is unboxed to
    /// its kind through R16, and a static string or a managed value stays the
    /// box, which carries a global handle when the value is managed. The box
    /// of a binding the module body knows to be a list or a dict is a list or
    /// a dict the function knows too: the index, the store, the append, `len`
    /// and `in` recognise it, and the services resolve its global handle. A
    /// binding that holds a string, typed `str` or built as a string by the
    /// module body, is a string the services of a string take inside the
    /// function, as at the top level (the decisions (556) and (561)); a
    /// binding of another kind keeps its rule. A binding annotated `T?` at
    /// the top level is read as that union by the facts of the translation,
    /// narrowed by `??` and by a null test (AZ-0216; [`nullable::loaded`]).
    pub(super) fn module_load(
        &mut self,
        name: &str,
        binding: &ModuleBinding,
        span: Span,
    ) -> ValueId {
        let slot = module_slot(name);
        self.module_slots.insert(slot.as_str().to_owned());
        let loaded = self.compute_typed("global.", Op::LoadGlobal { slot }, Type::Dynamic, span);
        // A binding of two kinds (AZ-0361): its box is the operand of the
        // member dispatch of the binary operations that take it.
        if binding.int_and_str() {
            self.union_loads.insert(loaded.clone());
        }
        match &binding.ty {
            Type::Int | Type::Float | Type::Bool => {
                return self.compute_typed(
                    "unbox.",
                    Op::Unbox { operand: loaded },
                    binding.ty.clone(),
                    span,
                );
            }
            _ => {}
        }
        // The declared union of a binding annotated `T?` (AZ-0216).
        nullable::loaded(self, name, binding, loaded.clone());
        match binding.collection {
            Some(Collection::List) => {
                self.lists.insert(loaded.clone());
            }
            Some(Collection::Dict) => {
                self.dicts.insert(loaded.clone());
            }
            // A class box or an instance the body binds (AZ-0158): the
            // function knows the class of the value it reads.
            Some(Collection::Class) => {
                if let Some(class) = &binding.class {
                    self.class_boxes.insert(loaded.clone(), class.clone());
                }
            }
            Some(Collection::Instance) => {
                if let Some(class) = &binding.class {
                    self.instances.insert(loaded.clone(), class.clone());
                }
            }
            None => {}
        }
        // The box of a string the module body binds, a `str` or one it built:
        // recorded apart from the built strings, since the string plan proves
        // no string box of the read of a slot ([`Self::is_proven_string`]).
        // The kind of the binding is stated by [`ModuleBinding::holds_string`]
        // alone.
        if binding.holds_string() {
            self.loaded_strings.insert(loaded.clone());
        }
        loaded
    }
    /// A write of the module-level binding `name` by the module body
    /// (AZ-0149): beside the local the body keeps reading, the box of the
    /// value goes to the module-level slot through `store.box`, so a function
    /// called later reads it. A managed value makes the body raising: its
    /// lowering registers the value in the global root table, a call whose
    /// status takes the error edge.
    pub(super) fn store_module_binding(&mut self, name: &str, value: &ValueId, span: Span) {
        if !self.module_body {
            return;
        }
        // Every binding of the module body counts, including those of the
        // pass that settles the kinds before the functions are translated.
        self.note_binding(name, value);
        if self.module_binding(name).is_none() {
            return;
        }
        let managed = self.lists.contains(value)
            || self.dicts.contains(value)
            || self.built_strings.contains(value)
            // A class box or an instance (AZ-0158) is registered as a list is.
            || self.class_boxes.contains_key(value)
            || self.instances.contains_key(value);
        let boxed = if self.is_box(value) {
            value.clone()
        } else {
            self.boxed(value, span)
        };
        let slot = module_slot(name);
        self.module_slots.insert(slot.as_str().to_owned());
        self.emit(
            None,
            None,
            Op::StoreBox {
                slot,
                operand: boxed,
            },
            span,
        );
        self.raising |= managed;
    }
}
