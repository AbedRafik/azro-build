//! The managed instructions of the Typed IR: the forms whose lowering puts a
//! service of the managed heap on the call path of their function, the
//! functions that hold one or call one of them, and the predicates that the
//! translation (`azro-verify-pipeline`) and the lowering (`azro-codegen`)
//! share to refuse them inside a function published as `mem explicit`
//! (AZ-0145; VERIFY-52, condition 1; VERIFY-59; the decision (320) of the
//! Director).
//!
//! The call path of a `mem explicit` function does no work of the collector
//! (E-MEM-MANAGED). An instruction of such a function breaks the rule when it
//! is a managed instruction ([`is_managed_instruction`]) or when it calls a
//! function of the closure ([`calls_managed_function`], over
//! [`managed_functions`]). The translation refuses the call at its source
//! line; the lowering refuses the same instruction as unsupported, at its
//! position in the IR. The two read this module and keep no copy, so a form
//! added here reaches the two refusals together.

use std::collections::{BTreeSet, HashMap};

use crate::{Function, Instruction, Op, Type};

/// Whether `instruction` is a managed instruction: `dyn.binop` (the
/// concatenation R18), the list forms (R23 to R27), the forms of a callback
/// `list.map` and `list.filter` (R38, AZ-0066) and the dict forms (R28 to
/// R32), whose lowering puts a service of the managed heap on the call
/// path; `dyn.call`, whose callee is not known and may create or read a
/// managed object (AZ-0066); `fn.closure`, which creates the environment of
/// a capturing lambda on the managed heap through R39, and `closure.get`,
/// which reads a captured value through R40 (AZ-0066, slice 2); the five
/// forms of the class (R46 to R50, AZ-0158), which create a class object or
/// an instance, read and store a field and call a method; and a `call`
/// whose result is a box (VERIFY-49, F3): the callee creates the managed
/// object on the call path of its caller. The other forms do no work of the
/// collector by themselves: a `box` is built inline, a `fn.ref` is a constant
/// of the executable, and a `call` whose result is a scalar is refused by its
/// callee alone ([`calls_managed_function`]).
pub fn is_managed_instruction(instruction: &Instruction) -> bool {
    matches!(
        instruction.op,
        Op::DynBinop { .. }
            | Op::ErrTake
            | Op::ValueText { .. }
            | Op::StrGet { .. }
            | Op::StrSlice { .. }
            | Op::StrLen { .. }
            | Op::StrRepeat { .. }
            // R60 to R62 return a status (AZ-0171) and read through handles.
            | Op::StrUpper { .. }
            | Op::StrSplit { .. }
            | Op::StrFind { .. }
            | Op::StrOrd { .. }
            // R64 and R65 return a status (AZ-0342) and build a managed string.
            | Op::IntChr { .. }
            | Op::IntHex { .. }
            | Op::DictKeys { .. }
            | Op::TypeName { .. }
            | Op::ListNew { .. }
            | Op::TupleNew { .. }
            | Op::ListLen { .. }
            | Op::ListGet { .. }
            | Op::ListSet { .. }
            | Op::ListAppend { .. }
            | Op::ListMap { .. }
            | Op::ListFilter { .. }
            | Op::DynCall { .. }
            | Op::FnClosure { .. }
            | Op::ClosureGet { .. }
            | Op::DictNew { .. }
            | Op::DictLen { .. }
            | Op::DictGet { .. }
            | Op::DictSet { .. }
            | Op::DictHas { .. }
            | Op::ClassNew { .. }
            | Op::InstanceNew { .. }
            | Op::InstanceGet { .. }
            | Op::InstanceSet { .. }
            | Op::InstanceCall { .. }
    ) || matches!(
        (&instruction.op, instruction.ty.as_ref()),
        (Op::Call { .. }, Some(Type::Dynamic | Type::Union(_)))
    )
}

/// Whether `instruction` is a `call` of a function of `managed`
/// ([`managed_functions`]): the callee puts a managed object on the call path
/// of the function of the instruction, whatever the type of the result of the
/// call. An instruction that is no `call` calls none.
pub fn calls_managed_function(instruction: &Instruction, managed: &BTreeSet<&str>) -> bool {
    match &instruction.op {
        Op::Call { callee, .. } => managed.contains(callee.as_str()),
        _ => false,
    }
}

/// The functions of `functions` that put a managed object on the call path of
/// their caller: a function that holds a managed instruction
/// ([`is_managed_instruction`]), a declaration, and a function that calls one
/// of them, through as many calls as it takes (AZ-0145; VERIFY-52, condition
/// 1). A declaration is a function without blocks (V17): it names a function
/// whose body is in another unit of the program, which this closure does not
/// read, and nothing proves that the body does no work of the collector, so
/// the declaration stands in the set as a holder does (AZ-0309). The set
/// grows from the holders and the declarations to their callers, each added
/// once: a cycle of calls (a function that calls itself, two that call each
/// other) terminates, and joins the set only when one of its functions holds
/// a managed instruction or is a declaration; a clean function a holder
/// calls stays out of it.
pub fn managed_functions(functions: &[Function]) -> BTreeSet<&str> {
    // A holder, or a declaration whose body is in another unit.
    let mut managed: BTreeSet<&str> = functions
        .iter()
        .filter(|function| {
            function.blocks.is_empty() || instructions(function).any(is_managed_instruction)
        })
        .map(|function| function.name.as_str())
        .collect();
    let mut callers: HashMap<&str, Vec<&str>> = HashMap::new();
    for function in functions {
        for instruction in instructions(function) {
            if let Op::Call { callee, .. } = &instruction.op {
                callers
                    .entry(callee.as_str())
                    .or_default()
                    .push(function.name.as_str());
            }
        }
    }
    let mut pending: Vec<&str> = managed.iter().copied().collect();
    while let Some(callee) = pending.pop() {
        for caller in callers.get(callee).into_iter().flatten() {
            if managed.insert(caller) {
                pending.push(caller);
            }
        }
    }
    managed
}

/// The instructions of `function`, in the order of its blocks.
fn instructions(function: &Function) -> impl Iterator<Item = &Instruction> {
    function.blocks.iter().flat_map(|block| block.instrs.iter())
}

#[cfg(test)]
mod tests {
    use std::collections::BTreeSet;

    use super::{calls_managed_function, is_managed_instruction, managed_functions};
    use crate::{
        BLOCK_ALIGN, Block, FnName, Function, Instruction, Label, Op, OperatorCode, SourceLoc,
        Terminator, Type, ValueId,
    };

    fn v(name: &str) -> ValueId {
        ValueId::from(name)
    }

    /// An instruction of `op`, with the written result type `ty`.
    fn instruction(ty: Option<Type>, op: Op) -> Instruction {
        Instruction {
            result: Some(v("r")),
            ty,
            op,
            loc: SourceLoc::new(1, 1),
        }
    }

    /// `call @callee() -> ty`.
    fn call(callee: &str, ty: Type) -> Instruction {
        instruction(
            Some(ty),
            Op::Call {
                callee: FnName::from(callee),
                args: Vec::new(),
                catch: None,
            },
        )
    }

    /// A function `fn @name() -> none` whose entry block holds `instrs`.
    fn function(name: &str, instrs: Vec<Instruction>) -> Function {
        Function {
            name: FnName::from(name),
            params: Vec::new(),
            result: Type::None,
            loc: None,
            slots: Vec::new(),
            blocks: vec![Block {
                label: Label::from("entry"),
                params: Vec::new(),
                instrs,
                term: Terminator::Ret {
                    value: None,
                    loc: SourceLoc::new(1, 1),
                },
            }],
        }
    }

    /// A function `fn @name() -> none` of two blocks: `entry` jumps to
    /// `b1`, whose instructions are `instrs`.
    fn function_of_a_second_block(name: &str, instrs: Vec<Instruction>) -> Function {
        let mut function = function(name, Vec::new());
        function.blocks[0].term = Terminator::Jump {
            target: Label::from("b1"),
            args: Vec::new(),
            loc: SourceLoc::new(1, 1),
        };
        function.blocks.push(Block {
            label: Label::from("b1"),
            params: Vec::new(),
            instrs,
            term: Terminator::Ret {
                value: None,
                loc: SourceLoc::new(1, 1),
            },
        });
        function
    }

    /// The names of the functions of `managed_functions(functions)`.
    fn managed_names(functions: &[Function]) -> BTreeSet<&str> {
        managed_functions(functions)
    }

    /// Every form of the managed heap is a managed instruction, written with
    /// a result type or without one: the concatenation, the five list forms
    /// and the five dict forms. None of them is a `call`.
    #[test]
    fn the_forms_of_the_managed_heap_are_managed_instructions() {
        let (a, b, c) = (v("a"), v("b"), v("c"));
        let forms = [
            Op::DynBinop {
                op: OperatorCode::Add,
                lhs: a.clone(),
                rhs: b.clone(),
            },
            Op::ListNew {
                elements: vec![a.clone()],
            },
            Op::ListLen { list: a.clone() },
            Op::ListGet {
                list: a.clone(),
                index: b.clone(),
            },
            Op::ListSet {
                list: a.clone(),
                index: b.clone(),
                value: c.clone(),
            },
            Op::ListAppend {
                list: a.clone(),
                value: b.clone(),
            },
            Op::DictNew {
                keys: vec![a.clone()],
                values: vec![b.clone()],
            },
            Op::DictLen { dict: a.clone() },
            Op::DictGet {
                dict: a.clone(),
                key: b.clone(),
            },
            Op::DictSet {
                dict: a.clone(),
                key: b.clone(),
                value: c.clone(),
            },
            Op::DictHas {
                dict: a.clone(),
                key: b.clone(),
            },
        ];
        let callees = BTreeSet::from(["a", "b", "c"]);
        for form in &forms {
            let boxed = instruction(Some(Type::Dynamic), form.clone());
            assert!(is_managed_instruction(&boxed), "{form:?}");
            let untyped = instruction(None, form.clone());
            assert!(is_managed_instruction(&untyped), "{form:?}");
            assert!(
                !calls_managed_function(&untyped, &callees),
                "{form:?} is no call"
            );
        }
    }

    /// A `call` whose result is a box is a managed instruction: the callee
    /// creates the managed object on the call path of its caller. A `call`
    /// whose result is not a box is not, whatever its callee.
    #[test]
    fn a_call_is_managed_by_its_box_and_never_by_its_name() {
        let boxes = [
            call("alloc", Type::Dynamic),
            call("alloc", Type::Union(vec![Type::Int, Type::Str])),
        ];
        for boxed in &boxes {
            assert!(is_managed_instruction(boxed), "{boxed:?}");
        }
        let scalars = [
            call("alloc", Type::Int),
            call("alloc", Type::Float),
            call("alloc", Type::Bool),
            call("alloc", Type::Str),
            call("alloc", Type::None),
            call("alloc", Type::Function),
            call(
                "alloc",
                Type::Own {
                    element: Box::new(Type::Int),
                    align: BLOCK_ALIGN,
                },
            ),
            call(
                "alloc",
                Type::Ref {
                    element: Box::new(Type::Int),
                },
            ),
        ];
        for scalar in &scalars {
            assert!(!is_managed_instruction(scalar), "{scalar:?}");
        }
    }

    /// A `call` whose callee stands in the managed set puts a managed object
    /// on the call path of its function, whatever the type of its result: it
    /// is the instruction the two refusals name. A `call` of a function
    /// outside the set, a `call` with an empty set, and an instruction that
    /// is no `call` are not.
    #[test]
    fn a_call_of_a_function_of_the_managed_set_calls_a_managed_function() {
        let managed = BTreeSet::from(["alloc"]);
        assert!(calls_managed_function(&call("alloc", Type::Int), &managed));
        assert!(calls_managed_function(
            &call("alloc", Type::Dynamic),
            &managed
        ));
        assert!(!calls_managed_function(
            &call("scalars", Type::Int),
            &managed
        ));
        assert!(!calls_managed_function(
            &call("alloc", Type::Int),
            &BTreeSet::new()
        ));
        let list = instruction(
            Some(Type::Dynamic),
            Op::ListNew {
                elements: vec![v("a")],
            },
        );
        assert!(is_managed_instruction(&list));
        assert!(!calls_managed_function(&list, &managed));
    }

    /// The forms outside the managed heap are not managed instructions: a
    /// `box` is built inline, a block of the explicit domain is allocated
    /// through the host allocator (R20), and a constant calls no service.
    /// Neither is a `call` of a function of scalars alone.
    #[test]
    fn the_forms_outside_the_managed_heap_are_not_managed_instructions() {
        let outside = [
            instruction(Some(Type::Dynamic), Op::Box { operand: v("a") }),
            instruction(
                Some(Type::Own {
                    element: Box::new(Type::Int),
                    align: BLOCK_ALIGN,
                }),
                Op::MemBlockAlloc {
                    value: v("a"),
                    align: BLOCK_ALIGN,
                },
            ),
            instruction(None, Op::ConstInt(1)),
            instruction(None, Op::ConstNone),
        ];
        for form in &outside {
            assert!(!is_managed_instruction(form), "{form:?}");
            assert!(!calls_managed_function(form, &BTreeSet::from(["a"])));
        }
        let scalar = call("scalars", Type::Int);
        assert!(!is_managed_instruction(&scalar));
        assert!(!calls_managed_function(
            &scalar,
            &managed_names(&[function(
                "scalars",
                vec![instruction(None, Op::ConstInt(1))]
            )])
        ));
    }

    /// The closure holds the functions that hold a managed instruction and
    /// their callers, through as many calls as it takes, through a recursion
    /// and through a cycle of calls; it reads every block of a function. A
    /// function that calls a scalar function alone stays out of it, and so
    /// does a clean function a holder calls.
    #[test]
    fn the_closure_grows_from_the_holders_to_their_callers_and_stops_at_clean_functions() {
        let list = || Op::ListNew {
            elements: vec![v("a")],
        };
        let functions = [
            function("scalars", vec![instruction(None, Op::ConstInt(1))]),
            function("alloc", vec![instruction(Some(Type::Dynamic), list())]),
            function("mid", vec![call("alloc", Type::Int)]),
            // The call stands in the second block of `h`, not in its entry.
            function_of_a_second_block(
                "h",
                vec![call("mid", Type::Int), call("scalars", Type::Int)],
            ),
            function("clean", vec![call("scalars", Type::Int)]),
            // A holder that calls a clean function: `sum` stays out.
            function(
                "m",
                vec![
                    instruction(Some(Type::Dynamic), list()),
                    call("sum", Type::Int),
                ],
            ),
            function("sum", vec![call("sum", Type::Int)]),
            function("even", vec![call("odd", Type::Int)]),
            function(
                "odd",
                vec![
                    call("even", Type::Int),
                    instruction(None, Op::DictLen { dict: v("d") }),
                ],
            ),
            // A function whose call returns a box is a holder by itself.
            function("boxes", vec![call("make", Type::Dynamic)]),
            function("make", vec![instruction(None, Op::ConstNone)]),
        ];
        assert_eq!(
            managed_names(&functions),
            BTreeSet::from(["alloc", "boxes", "even", "h", "m", "mid", "odd"])
        );
        assert!(managed_names(&[]).is_empty());
    }

    /// A holder is read like any other function, block by block: a managed
    /// instruction that stands outside the entry block of a function makes it
    /// a holder, and its callers join the set through it (VERIFY-63, R2). A
    /// function whose second block calls a function of scalars alone, or
    /// holds a scalar alone, is clean wherever the call stands.
    #[test]
    fn a_managed_instruction_outside_the_entry_block_makes_its_function_a_holder() {
        let list = || Op::ListNew {
            elements: vec![v("a")],
        };
        let functions = [
            // The `list.new` is the second instruction of the second block.
            function_of_a_second_block(
                "late",
                vec![
                    instruction(None, Op::ConstInt(1)),
                    instruction(Some(Type::Dynamic), list()),
                ],
            ),
            function("caller", vec![call("late", Type::Int)]),
            function_of_a_second_block("chain", vec![call("caller", Type::Int)]),
            function("scalars", vec![instruction(None, Op::ConstInt(1))]),
            function_of_a_second_block("clean", vec![call("scalars", Type::Int)]),
            function_of_a_second_block("bare", vec![instruction(None, Op::ConstInt(1))]),
        ];
        assert_eq!(
            managed_names(&functions),
            BTreeSet::from(["caller", "chain", "late"])
        );
    }
}
