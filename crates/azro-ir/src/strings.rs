//! The string analysis of a function of the Typed IR: which of its values
//! are string boxes, which may carry a handle, and which of its blocks exit
//! the function.
//!
//! A *string box* is a `dynamic` value whose box is `AZVK_STR_STATIC` or
//! `AZVK_STR` (`docs/architecture/RUNTIME_ABI.md`, 3.3): the box of a `str`
//! value, or the result of a concatenation. The Typed IR has no concatenation
//! row: `+` on two strings is `dyn.binop Add` on two boxes (`TYPED_IR.md`,
//! 4.11), which the lowering builds as the concatenation R18 when this
//! analysis knows both operands to be string boxes.
//!
//! The analysis reads the function alone and needs nothing else: no LLVM and
//! no side table of the translation. Two callers share it. The verifier, whose
//! row of the six comparisons of strings `seq` to `sge` admits a `dynamic`
//! operand only when the analysis proves it a string box
//! (`verify::operand_types`): the one exception of the type model to a typed
//! operation that consumes a `dynamic` value is a proved fact of the function,
//! not an assertion of the producer. And the lowering
//! (`azro_codegen::abi::string_plan`), which follows the same plan.
//!
//! # The rules
//!
//! [`string_plan`] computes the greatest fixpoint of five rules over the
//! blocks of the function:
//!
//! 1. The `box` of a value of type `str` is a string box, static
//!    (`AZVK_STR_STATIC`).
//! 2. The result of a `dyn.binop Add` whose two operands are string boxes is a
//!    concatenation (R18): a string box, managed (`AZVK_STR`), that carries a
//!    handle.
//! 3. A block parameter is a string box when at least one edge enters its
//!    block and *every* edge into its block passes it a string box: a value
//!    the rules prove one, or a value of type `str`, which the lowering boxes
//!    as `AZVK_STR_STATIC` where the edge passes it (4.3). One edge passing a
//!    value that is not a string box makes the parameter unknown: the analysis
//!    then proves nothing about it, whatever the other edges pass.
//! 4. Every block whose terminator exits the function (`ret`, `ret_err` or
//!    `raise`) is an exit.
//! 5. The result of a `list.new` or of a `list.get` is a list or the element
//!    of one read through its handle (AZ-0099, slice 4b): it may carry a
//!    handle, and is never a string box.
//!
//! Rule 3 is applied optimistically, since a loop header receives its own
//! parameter back through its back edge: every parameter of a block at least
//! one edge reaches is a string box at first, the rules run to a fixpoint
//! under that assumption, and a parameter an edge then contradicts (an edge
//! passes it a value the fixpoint does not prove a string box) is withdrawn,
//! until no edge contradicts any parameter. A loop header whose body
//! concatenates its own parameter is thus proven (the body's result is a
//! string box whenever the header's is, and the entry edge passes one), while
//! a parameter with a mixed edge is withdrawn in the first round. The
//! parameter of a block no edge reaches is never assumed: no edge contradicts
//! it, and nothing proves it either.
//!
//! Nothing else is a string box, and nothing else may carry a handle. A
//! parameter of the function is one never: nothing in the function proves
//! what a caller passes. The result of a call, an `unbox`, the read of a slot
//! or the box of a value of another type is one neither. The verifier refuses
//! such a value as a `dynamic` operand of the six comparisons, and the
//! lowering builds no concatenation on it.
//!
//! A block parameter that receives a concatenation result, a new list or a
//! read element on one edge *may* carry a handle on that edge:
//! [`StringPlan::managed`] follows any edge, since the function keeps the
//! handle alive whatever edge is taken, while [`StringPlan::strings`] follows
//! every edge, since a service that receives the box must find a string on
//! every path.

use std::collections::{BTreeSet, HashMap};

use crate::{Function, Instruction, Label, Op, OperatorCode, Terminator, Type, ValueId};

/// What a function does with strings of the managed heap, as the verifier
/// and the lowering read it from the Typed IR alone.
#[derive(Debug, Default, Clone, PartialEq, Eq)]
pub struct StringPlan<'a> {
    /// The values a concatenation defines: each registers a handle, and the
    /// function releases every one of them on each of its exits.
    pub concatenations: BTreeSet<&'a str>,
    /// The values that may carry a handle: a concatenation result, a new list
    /// or a read element (`list.new`, `list.get`), or a block parameter one
    /// of them reaches through an edge. Such a value stays in its function:
    /// the lowering refuses it as an argument or a returned value, since the
    /// function releases the handle on its exit.
    pub managed: BTreeSet<&'a str>,
    /// The values that are string boxes on every path, static
    /// (`AZVK_STR_STATIC`, the `box` of a `str`) or managed (`AZVK_STR`): the
    /// box of a `str`, the result of a concatenation, and a parameter of a
    /// block at least one edge enters where every edge into its block passes
    /// it a string box or a `str` value (which the lowering boxes on that
    /// edge, rule 3). A block no edge reaches proves nothing about its
    /// parameters.
    pub strings: BTreeSet<&'a str>,
    /// The blocks whose terminator exits the function (`ret`, `ret_err` or
    /// `raise`): each releases every handle the function registered.
    pub exits: BTreeSet<&'a str>,
}

impl StringPlan<'_> {
    /// Whether the analysis proves `value` a string box on every path: the
    /// fact the verifier asks of a `dynamic` operand of the six comparisons of
    /// strings.
    #[must_use]
    pub fn is_string_box(&self, value: &ValueId) -> bool {
        self.strings.contains(value.as_str())
    }
}

/// The type a definition writes, as the verifier fixes it: the written
/// `-> T`, else the type of its row for the rows the plan reads.
fn definition_type(instruction: &Instruction) -> Option<Type> {
    instruction.ty.clone().or(match &instruction.op {
        Op::ConstStr(_) => Some(Type::Str),
        Op::DynBinop { .. } | Op::DynUnop { .. } => Some(Type::Dynamic),
        _ => None,
    })
}

/// Whether a terminator exits the function.
fn exits(term: &Terminator) -> bool {
    matches!(
        term,
        Terminator::Ret { .. } | Terminator::RetErr | Terminator::Raise { .. }
    )
}

/// The edges a terminator ends its block with: the target of each and the
/// arguments it passes. An exit has none; `raise.type` and `raise.undefined`
/// reach the error block implicitly and pass nothing.
fn edges(term: &Terminator) -> Vec<(&Label, &[ValueId])> {
    match term {
        Terminator::Jump { target, args, .. } => vec![(target, args.as_slice())],
        Terminator::Br {
            then_edge,
            else_edge,
            ..
        } => vec![
            (&then_edge.target, then_edge.args.as_slice()),
            (&else_edge.target, else_edge.args.as_slice()),
        ],
        Terminator::Ret { .. }
        | Terminator::RetErr
        | Terminator::Raise { .. }
        | Terminator::RaiseType { .. }
        | Terminator::RaiseUndefined { .. } => Vec::new(),
    }
}

/// The string plan of `function`: the greatest fixpoint of the five rules
/// over the blocks of the function.
#[must_use]
pub fn string_plan(function: &Function) -> StringPlan<'_> {
    // The type of every value: a parameter of the function, a parameter of a
    // block, or the result of an instruction.
    let types: HashMap<&str, Type> = function
        .params
        .iter()
        .map(|param| (param.name.as_str(), param.ty.clone()))
        .chain(function.blocks.iter().flat_map(|block| {
            block
                .params
                .iter()
                .map(|param| (param.name.as_str(), param.ty.clone()))
                .chain(block.instrs.iter().filter_map(|instruction| {
                    instruction
                        .result
                        .as_ref()
                        .zip(definition_type(instruction))
                        .map(|(id, ty)| (id.as_str(), ty))
                }))
        }))
        .collect();
    // The index of each block by its label: the first of a duplicated label,
    // which V4 reports after the rules that read the types.
    let mut index: HashMap<&str, usize> = HashMap::new();
    for (b, block) in function.blocks.iter().enumerate() {
        index.entry(block.label.as_str()).or_insert(b);
    }
    // The arguments of every edge into each block, in textual order.
    let mut incoming: Vec<Vec<&[ValueId]>> = vec![Vec::new(); function.blocks.len()];
    for block in &function.blocks {
        for (target, args) in edges(&block.term) {
            if let Some(&t) = index.get(target.as_str()) {
                incoming[t].push(args);
            }
        }
    }
    // The parameters the plan may prove string boxes: every parameter of a
    // block an edge reaches, at first (rule 3, applied optimistically). A
    // block no edge reaches proves nothing about its parameters.
    let mut assumed: BTreeSet<&str> = function
        .blocks
        .iter()
        .enumerate()
        .filter(|(t, _)| !incoming[*t].is_empty())
        .flat_map(|(_, block)| block.params.iter().map(|param| param.name.as_str()))
        .collect();
    loop {
        // Rules 1, 2, 4 and 5 under the assumption, to their fixpoint.
        let mut plan = StringPlan {
            strings: assumed.clone(),
            ..StringPlan::default()
        };
        let mut changed = true;
        while changed {
            changed = false;
            for block in &function.blocks {
                for instruction in &block.instrs {
                    let Some(id) = instruction.result.as_ref().map(ValueId::as_str) else {
                        continue;
                    };
                    match &instruction.op {
                        Op::Box { operand } if types.get(operand.as_str()) == Some(&Type::Str) => {
                            changed |= plan.strings.insert(id);
                        }
                        Op::DynBinop {
                            op: OperatorCode::Add,
                            lhs,
                            rhs,
                        } if plan.strings.contains(lhs.as_str())
                            && plan.strings.contains(rhs.as_str()) =>
                        {
                            changed |= plan.strings.insert(id);
                            changed |= plan.managed.insert(id);
                            changed |= plan.concatenations.insert(id);
                        }
                        // Rule 5: a new list and a read element may carry a
                        // handle, as a new dict and a read value (slice 4d).
                        Op::ListNew { .. }
                        | Op::ListGet { .. }
                        | Op::DictNew { .. }
                        | Op::DictGet { .. } => {
                            changed |= plan.managed.insert(id);
                        }
                        _ => {}
                    }
                }
                if exits(&block.term) {
                    changed |= plan.exits.insert(block.label.as_str());
                }
            }
        }
        // Rule 3: an edge contradicts a parameter when it passes it a value
        // the fixpoint does not prove a string box. An edge that passes no
        // argument for the parameter (V5 reports the edge) passes it none.
        let is_string_box = |plan: &StringPlan<'_>, arg: &ValueId| {
            plan.strings.contains(arg.as_str()) || types.get(arg.as_str()) == Some(&Type::Str)
        };
        let mut contradicted = Vec::new();
        for (t, block) in function.blocks.iter().enumerate() {
            for (position, param) in block.params.iter().enumerate() {
                let param = param.name.as_str();
                if assumed.contains(param)
                    && !incoming[t].iter().all(|args| {
                        args.get(position)
                            .is_some_and(|arg| is_string_box(&plan, arg))
                    })
                {
                    contradicted.push(param);
                }
            }
        }
        if contradicted.is_empty() {
            // A parameter may carry a handle when any edge into its block
            // passes it a value that may: to a fixpoint, since an edge can
            // pass a parameter to a block before it.
            let mut changed = true;
            while changed {
                changed = false;
                for (t, block) in function.blocks.iter().enumerate() {
                    for (position, param) in block.params.iter().enumerate() {
                        if incoming[t].iter().any(|args| {
                            args.get(position)
                                .is_some_and(|arg| plan.managed.contains(arg.as_str()))
                        }) {
                            changed |= plan.managed.insert(param.name.as_str());
                        }
                    }
                }
            }
            return plan;
        }
        for param in contradicted {
            assumed.remove(param);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Block, Edge, Param, SourceLoc};

    /// A function of the plan: its blocks, each ended by its terminator.
    fn plan_function(blocks: Vec<(&str, Vec<Instruction>, Terminator)>) -> Function {
        let blocks = blocks
            .into_iter()
            .map(|(label, instrs, term)| Block {
                label: Label::new(label.to_owned()),
                params: Vec::new(),
                instrs,
                term,
            })
            .collect();
        Function {
            name: crate::FnName::new("f".to_owned()),
            params: Vec::new(),
            result: Type::None,
            loc: None,
            slots: Vec::new(),
            blocks,
        }
    }

    fn str(value: &str, text: &str) -> Instruction {
        Instruction {
            result: Some(ValueId::new(value.to_owned())),
            ty: None,
            op: Op::ConstStr(text.to_owned()),
            loc: SourceLoc::new(1, 1),
        }
    }

    fn boxed(value: &str, operand: &str) -> Instruction {
        Instruction {
            result: Some(ValueId::new(value.to_owned())),
            ty: Some(Type::Dynamic),
            op: Op::Box {
                operand: ValueId::new(operand.to_owned()),
            },
            loc: SourceLoc::new(1, 1),
        }
    }

    fn add(value: &str, lhs: &str, rhs: &str) -> Instruction {
        Instruction {
            result: Some(ValueId::new(value.to_owned())),
            ty: Some(Type::Dynamic),
            op: Op::DynBinop {
                op: OperatorCode::Add,
                lhs: ValueId::new(lhs.to_owned()),
                rhs: ValueId::new(rhs.to_owned()),
            },
            loc: SourceLoc::new(1, 1),
        }
    }

    fn int(value: &str, number: i64) -> Instruction {
        Instruction {
            result: Some(ValueId::new(value.to_owned())),
            ty: None,
            op: Op::ConstInt(number),
            loc: SourceLoc::new(1, 1),
        }
    }

    fn value(name: &str) -> ValueId {
        ValueId::new(name.to_owned())
    }

    fn param(name: &str) -> Param {
        Param {
            name: value(name),
            ty: Type::Dynamic,
        }
    }

    fn jump(target: &str, arg: &str) -> Terminator {
        Terminator::Jump {
            target: Label::new(target.to_owned()),
            args: vec![value(arg)],
            loc: SourceLoc::new(1, 1),
        }
    }

    /// `br %cond, then(%then_arg), else(%else_arg)`; an empty argument makes
    /// the edge pass none.
    fn branch(then: &str, then_arg: &str, else_: &str, else_arg: &str) -> Terminator {
        let edge = |target: &str, arg: &str| Edge {
            target: Label::new(target.to_owned()),
            args: if arg.is_empty() {
                Vec::new()
            } else {
                vec![value(arg)]
            },
        };
        Terminator::Br {
            cond: value("cond"),
            then_edge: edge(then, then_arg),
            else_edge: edge(else_, else_arg),
            loc: SourceLoc::new(1, 1),
        }
    }

    fn ret() -> Terminator {
        Terminator::Ret {
            value: None,
            loc: SourceLoc::new(1, 1),
        }
    }

    /// A block with one parameter `%<label>.s: dynamic` that returns.
    fn merge(label: &str) -> Block {
        Block {
            label: Label::new(label.to_owned()),
            params: vec![param(&format!("{label}.s"))],
            instrs: Vec::new(),
            term: ret(),
        }
    }

    /// The boxed literal `"a"`: `%a = const.str "a"`, `%ba = box %a`.
    fn boxed_a() -> Vec<Instruction> {
        vec![str("a", "a"), boxed("ba", "a")]
    }

    /// The box of the integer 1: `%one = const.int 1`, `%bone = box %one`.
    fn boxed_int() -> Vec<Instruction> {
        vec![int("one", 1), boxed("bone", "one")]
    }

    fn strings(function: &Function) -> BTreeSet<&str> {
        string_plan(function).strings
    }

    /// `? "a" + "b"`: two literals boxed, one `dyn.binop Add` that the plan
    /// makes a concatenation; the block that returns is the one exit.
    #[test]
    fn the_plan_names_the_concatenations_and_the_exits() {
        let function = plan_function(vec![(
            "entry",
            vec![
                str("a", "a"),
                str("b", "b"),
                boxed("ba", "a"),
                boxed("bb", "b"),
                add("c", "ba", "bb"),
            ],
            Terminator::RetErr,
        )]);
        let plan = string_plan(&function);
        assert_eq!(plan.concatenations, BTreeSet::from(["c"]));
        assert_eq!(plan.managed, BTreeSet::from(["c"]));
        assert_eq!(plan.strings, BTreeSet::from(["ba", "bb", "c"]));
        assert!(plan.is_string_box(&value("c")));
        // A `str` value is not a box: the lowering boxes it where needed.
        assert!(!plan.is_string_box(&value("a")));
        assert_eq!(plan.exits, BTreeSet::from(["entry"]));
    }

    /// A `dyn.binop Add` on an operand that is not a string box (an integer
    /// box) is not a concatenation: it stays the dynamic operation the
    /// lowering refuses, and no exit releases anything for it.
    #[test]
    fn the_plan_refuses_a_dynamic_addition_that_is_not_a_concatenation() {
        let function = plan_function(vec![(
            "entry",
            vec![
                str("a", "a"),
                int("one", 1),
                boxed("ba", "a"),
                boxed("bone", "one"),
                add("c", "ba", "bone"),
            ],
            Terminator::RetErr,
        )]);
        let plan = string_plan(&function);
        assert_eq!(plan.concatenations, BTreeSet::from([]));
        assert_eq!(plan.managed, BTreeSet::from([]));
        assert_eq!(plan.strings, BTreeSet::from(["ba"]));
    }

    /// A concatenation result that crosses a block edge reaches the block
    /// parameter, which is a string that may carry a handle; a loop header
    /// receives its own parameter back through the back edge, which the
    /// fixpoint resolves; every block that returns is an exit.
    #[test]
    fn the_plan_follows_a_managed_string_across_block_edges() {
        let mut function = plan_function(vec![
            (
                "entry",
                vec![
                    str("a", "a"),
                    str("b", "b"),
                    boxed("ba", "a"),
                    boxed("ba2", "b"),
                    add("c", "ba", "ba"),
                ],
                jump("loop", "c"),
            ),
            (
                "loop",
                vec![add("d", "loop.s", "ba2")],
                branch("loop", "d", "exit", "d"),
            ),
            ("exit", vec![], ret()),
        ]);
        function.blocks[1].params.push(param("loop.s"));
        function.blocks[2].params.push(param("exit.s"));
        let plan = string_plan(&function);
        assert_eq!(plan.concatenations, BTreeSet::from(["c", "d"]));
        assert_eq!(plan.managed, BTreeSet::from(["c", "d", "loop.s", "exit.s"]));
        // The header receives a concatenation result on its entry edge and
        // the result of the body on its back edge: a string box on both.
        assert_eq!(
            plan.strings,
            BTreeSet::from(["ba", "ba2", "c", "d", "loop.s", "exit.s"])
        );
        assert_eq!(plan.exits, BTreeSet::from(["exit"]));
    }

    /// A block parameter is a string box when every edge into its block
    /// passes one: the two edges of a branch, each passing a concatenation
    /// result to its own merge.
    #[test]
    fn a_block_parameter_is_a_string_box_when_every_edge_passes_one() {
        let mut entry = boxed_a();
        entry.push(add("c", "ba", "ba"));
        entry.push(add("d", "ba", "ba"));
        let mut function = plan_function(vec![("entry", entry, branch("then", "c", "else", "d"))]);
        function.blocks.push(merge("then"));
        function.blocks.push(merge("else"));
        assert_eq!(
            strings(&function),
            BTreeSet::from(["ba", "c", "d", "then.s", "else.s"])
        );
    }

    /// One edge passing a value that is not a string box (the box of an
    /// integer) makes the block parameter unknown: the analysis proves nothing
    /// about it, although it may carry a handle on the other edge; a block no
    /// edge reaches proves nothing about its parameters either.
    #[test]
    fn a_mixed_edge_keeps_the_block_parameter_unknown() {
        let mut entry = boxed_a();
        entry.extend(boxed_int());
        entry.push(add("c", "ba", "ba"));
        let mut function = plan_function(vec![(
            "entry",
            entry,
            branch("merge", "c", "merge", "bone"),
        )]);
        function.blocks.push(merge("merge"));
        function.blocks.push(merge("orphan"));
        let plan = string_plan(&function);
        assert_eq!(plan.strings, BTreeSet::from(["ba", "c"]));
        // The handle of the concatenation reaches the merge on one edge.
        assert!(plan.managed.contains("merge.s"));
        assert!(!plan.managed.contains("orphan.s"));
    }

    /// A loop header is what its two edges pass: a string box when its back
    /// edge passes the concatenation of its own parameter (the greatest
    /// fixpoint), unknown when the back edge passes the box of an integer, and
    /// then the parameter of the exit it reaches is unknown too.
    #[test]
    fn a_loop_header_is_what_its_back_edge_passes() {
        let mut entry = boxed_a();
        entry.extend(boxed_int());
        entry.push(add("c", "ba", "ba"));
        let mut function = plan_function(vec![
            ("entry", entry, jump("head", "c")),
            ("head", vec![], branch("body", "", "exit", "head.s")),
            ("body", vec![add("d", "head.s", "ba")], jump("head", "d")),
            ("exit", vec![], ret()),
        ]);
        function.blocks[1].params.push(param("head.s"));
        function.blocks[3].params.push(param("exit.s"));
        // The back edge passes the concatenation of the header's parameter:
        // the header is proven by its own result, and the exit receives it.
        let plan = string_plan(&function);
        assert_eq!(
            plan.strings,
            BTreeSet::from(["ba", "c", "d", "head.s", "exit.s"])
        );
        assert_eq!(plan.concatenations, BTreeSet::from(["c", "d"]));
        assert!(plan.managed.contains("exit.s"));
        // The back edge passes a box of an integer instead: the header, the
        // concatenation that read it and the exit are all unknown, and no
        // handle is registered for `d`; the exit may still carry the handle
        // of the entry edge, which the first iteration passes it.
        function.blocks[2].term = jump("head", "bone");
        let plan = string_plan(&function);
        assert_eq!(plan.strings, BTreeSet::from(["ba", "c"]));
        assert_eq!(plan.concatenations, BTreeSet::from(["c"]));
        assert!(plan.managed.contains("head.s"));
        assert!(plan.managed.contains("exit.s"));
        assert!(!plan.managed.contains("d"));
    }

    /// A `str` value an edge passes to a `dynamic` parameter is a static
    /// string box on that edge: the lowering boxes it where the edge passes
    /// it.
    #[test]
    fn a_str_value_an_edge_passes_is_a_static_string_box() {
        let mut entry = boxed_a();
        entry.push(add("c", "ba", "ba"));
        entry.push(str("t", "t"));
        let mut function =
            plan_function(vec![("entry", entry, branch("merge", "c", "merge", "t"))]);
        function.blocks.push(merge("merge"));
        assert_eq!(strings(&function), BTreeSet::from(["ba", "c", "merge.s"]));
    }

    /// A block of two parameters is proven parameter by parameter, each at
    /// its own position: the edges passing a string box, then a string box,
    /// and a string box, then the box of an integer, prove the first
    /// parameter alone; the mirror edges prove the second alone.
    #[test]
    fn a_block_of_two_parameters_proves_each_at_its_own_position() {
        // `br %cond, merge(<then>), merge(<else>)`: each edge passes two
        // arguments, one per parameter of the merge.
        let branch_of_two = |then: [&str; 2], else_: [&str; 2]| {
            let edge = |args: [&str; 2]| Edge {
                target: Label::new("merge".to_owned()),
                args: args.map(value).into_iter().collect(),
            };
            Terminator::Br {
                cond: value("cond"),
                then_edge: edge(then),
                else_edge: edge(else_),
                loc: SourceLoc::new(1, 1),
            }
        };
        // The entry boxes `"a"` and the integer 1; the merge of two
        // parameters returns.
        let with_merge = |term| {
            let mut entry = boxed_a();
            entry.extend(boxed_int());
            let mut function = plan_function(vec![("entry", entry, term)]);
            function.blocks.push(Block {
                label: Label::new("merge".to_owned()),
                params: vec![param("merge.first"), param("merge.second")],
                instrs: Vec::new(),
                term: ret(),
            });
            function
        };
        // A string box on both edges at position 0, a string box then the
        // box of an integer at position 1: the first parameter alone.
        let function = with_merge(branch_of_two(["ba", "ba"], ["ba", "bone"]));
        let plan = string_plan(&function);
        assert_eq!(plan.strings, BTreeSet::from(["ba", "merge.first"]));
        // The mirror: the second parameter alone.
        let function = with_merge(branch_of_two(["ba", "ba"], ["bone", "ba"]));
        let plan = string_plan(&function);
        assert_eq!(plan.strings, BTreeSet::from(["ba", "merge.second"]));
    }

    /// The rules run to their fixpoint whatever the textual order of the
    /// blocks (VERIFY-37, Q5): a concatenation whose definition is written
    /// after the block that reads its result is still a concatenation, and
    /// the concatenation that reads it is one too. One pass in textual order
    /// would visit the reader first and prove nothing about it.
    #[test]
    fn a_definition_written_after_its_use_still_converges() {
        let mut definition = boxed_a();
        definition.push(add("d", "ba", "ba"));
        let function = plan_function(vec![
            ("reader", vec![add("e", "d", "d")], ret()),
            ("definition", definition, Terminator::RetErr),
        ]);
        let plan = string_plan(&function);
        assert_eq!(plan.concatenations, BTreeSet::from(["d", "e"]));
        assert_eq!(plan.strings, BTreeSet::from(["ba", "d", "e"]));
        assert_eq!(plan.exits, BTreeSet::from(["reader", "definition"]));
    }

    /// A parameter of the function is never a string box (nothing in the
    /// function proves what a caller passes); the box of a `str` parameter is
    /// a static one, and the box of a `dynamic` parameter is not a string box.
    #[test]
    fn a_parameter_of_the_function_is_not_a_string_box() {
        let mut function = plan_function(vec![(
            "entry",
            vec![boxed("bxx", "x"), boxed("bx", "s"), add("c", "bx", "bx")],
            Terminator::RetErr,
        )]);
        function.params = vec![param("x")];
        function.params.push(Param {
            name: value("s"),
            ty: Type::Str,
        });
        let plan = string_plan(&function);
        assert_eq!(plan.strings, BTreeSet::from(["bx", "c"]));
        assert!(!plan.is_string_box(&value("x")));
        assert!(!plan.is_string_box(&value("bxx")));
    }

    /// `%l = list.new [%element] -> dynamic`.
    fn list_new(list: &str, elements: &[&str]) -> Instruction {
        Instruction {
            result: Some(value(list)),
            ty: Some(Type::Dynamic),
            op: Op::ListNew {
                elements: elements.iter().map(|element| value(element)).collect(),
            },
            loc: SourceLoc::new(1, 1),
        }
    }

    /// `%e = list.get %list, %index -> dynamic`.
    fn list_get(element: &str, list: &str, index: &str) -> Instruction {
        Instruction {
            result: Some(value(element)),
            ty: Some(Type::Dynamic),
            op: Op::ListGet {
                list: value(list),
                index: value(index),
            },
            loc: SourceLoc::new(1, 1),
        }
    }

    /// The list forms (AZ-0099, slice 4b; the rule of the lists): the results
    /// of `list.new` and of `list.get` may carry a handle, so the plan names
    /// them; a block parameter an edge passes one of them to may too, even
    /// when another edge passes it a box that is not a list; and nothing else
    /// does: not the box of an element, not the length, not the parameter
    /// every edge passes the box of the element to. The list forms prove no
    /// string box and name no exit.
    #[test]
    fn the_plan_names_the_results_of_the_list_forms_and_their_block_parameters() {
        // `%one = const.int 1`, `%bone = box %one`, `%l = list.new [%bone]`,
        // `%i = const.int 0`, `%e = list.get %l, %i`, `%n = list.len %l`;
        // `br %cond, merge(%e, %bone), merge(%bone, %e)`.
        let mut entry = boxed_int();
        entry.push(list_new("l", &["bone"]));
        entry.push(int("i", 0));
        entry.push(list_get("e", "l", "i"));
        entry.push(Instruction {
            result: Some(value("n")),
            ty: Some(Type::Int),
            op: Op::ListLen { list: value("l") },
            loc: SourceLoc::new(1, 1),
        });
        let edge = |args: [&str; 2]| Edge {
            target: Label::new("merge".to_owned()),
            args: args.map(value).into_iter().collect(),
        };
        let term = Terminator::Br {
            cond: value("cond"),
            then_edge: edge(["e", "bone"]),
            else_edge: edge(["bone", "e"]),
            loc: SourceLoc::new(1, 1),
        };
        let mut function = plan_function(vec![("entry", entry, term)]);
        function.blocks.push(Block {
            label: Label::new("merge".to_owned()),
            params: vec![param("merge.first"), param("merge.second")],
            instrs: Vec::new(),
            term: ret(),
        });
        let plan = string_plan(&function);
        // Each parameter receives the read on one edge: both may carry its
        // handle, whatever the other edge passes.
        assert_eq!(
            plan.managed,
            BTreeSet::from(["l", "e", "merge.first", "merge.second"])
        );
        // The same function whose edges both pass the box of the element at
        // the second position: the second parameter carries no handle.
        if let Terminator::Br { else_edge, .. } = &mut function.blocks[0].term {
            else_edge.args = vec![value("e"), value("bone")];
        }
        let plan = string_plan(&function);
        assert_eq!(plan.managed, BTreeSet::from(["l", "e", "merge.first"]));
        assert!(plan.concatenations.is_empty());
        assert!(plan.strings.is_empty());
        assert_eq!(plan.exits, BTreeSet::from(["merge"]));
    }
}
