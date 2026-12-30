//! The arms of a conditional expression beside a built string (AZ-0140; F3
//! of VERIFY-51): a built string in one arm and a value of another kind in
//! the other (`s if 1 else 5`) merges into a `dynamic` parameter, and the
//! arm of the other kind crosses its edge as the box its own block builds.
//! Before the repair the box went into a block the merge drops: the edge
//! passed a value nothing defined, and the verifier refused the program with
//! V1 ("argument ... of jump is not defined") where the translation decides.
//! The union of two scalars (`1.5 if 1 else 5`) boxes each arm the same way,
//! and a box beside a scalar stays refused by name, with a message of its
//! own; an arm that is a box already (a `union`, a list) beside a string
//! crosses its edge as it is, not boxed again.

use azro_ir::verify::verify_module;
use azro_ir::{Block, Module, Op, Terminator, Type};

/// The module `source` translates to, which must pass the verifier of the
/// Typed IR.
fn translated(source: &str) -> Module {
    let ast = azro_parser::parse(source).expect("the source parses");
    let module = azro_verify_pipeline::translate_module(&ast, "program", source)
        .unwrap_or_else(|diagnostics| panic!("refused: {diagnostics:?}"));
    verify_module(&module).expect("the module passes the verifier");
    module
}

/// The function `name` of the module. The module body is not the first
/// function: a function the file defines may come first.
fn function<'m>(module: &'m Module, name: &str) -> &'m azro_ir::Function {
    module
        .functions
        .iter()
        .find(|function| function.name.as_str() == name)
        .unwrap_or_else(|| panic!("no function {name}: {module:?}"))
}

/// The function of the Typed IR that holds the statements of the top level
/// of the file.
fn body(module: &Module) -> &azro_ir::Function {
    function(module, azro_verify_pipeline::MODULE_BODY)
}

/// The one block of `function` whose single parameter has the type `ty`: the
/// merge of the arms of a conditional expression.
fn merge(function: &azro_ir::Function, ty: Type) -> &Block {
    let merges: Vec<&Block> = function
        .blocks
        .iter()
        .filter(|block| block.params.len() == 1 && block.params[0].ty == ty)
        .collect();
    assert_eq!(merges.len(), 1, "one merge of the arms: {function:?}");
    merges[0]
}

/// For each edge into the block `label` of `function`, the argument it
/// passes and the block the edge leaves.
fn edges_into<'m>(function: &'m azro_ir::Function, label: &str) -> Vec<(String, &'m Block)> {
    let mut edges = Vec::new();
    for block in &function.blocks {
        match &block.term {
            Terminator::Jump { target, args, .. } if target.as_str() == label => {
                for arg in args {
                    edges.push((arg.as_str().to_owned(), block));
                }
            }
            Terminator::Br {
                then_edge,
                else_edge,
                ..
            } => {
                for edge in [then_edge, else_edge] {
                    if edge.target.as_str() == label {
                        for arg in &edge.args {
                            edges.push((arg.as_str().to_owned(), block));
                        }
                    }
                }
            }
            _ => {}
        }
    }
    edges
}

/// Whether `block` defines the value `name` with an op `is`.
fn defines(block: &Block, name: &str, is: fn(&Op) -> bool) -> bool {
    block.instrs.iter().any(|instruction| {
        instruction
            .result
            .as_ref()
            .is_some_and(|result| result.as_str() == name)
            && is(&instruction.op)
    })
}

/// Whether a block of `function` defines `name` by a concatenation.
fn concatenated(function: &azro_ir::Function, name: &str) -> bool {
    function
        .blocks
        .iter()
        .any(|block| defines(block, name, is_concatenation))
}

fn is_box(op: &Op) -> bool {
    matches!(op, Op::Box { .. })
}

fn is_concatenation(op: &Op) -> bool {
    matches!(op, Op::DynBinop { .. })
}

/// The type of the parameter `name` of a block of `function`, if a block has
/// one so named.
fn parameter_type(function: &azro_ir::Function, name: &str) -> Option<Type> {
    function.blocks.iter().find_map(|block| {
        block
            .params
            .iter()
            .find(|param| param.name.as_str() == name)
            .map(|param| param.ty.clone())
    })
}

/// The op of the instruction of `function` whose result is `name`.
fn op_of<'m>(function: &'m azro_ir::Function, name: &str) -> Option<&'m Op> {
    function
        .blocks
        .iter()
        .flat_map(|block| &block.instrs)
        .find(|instruction| {
            instruction
                .result
                .as_ref()
                .is_some_and(|result| result.as_str() == name)
        })
        .map(|instruction| &instruction.op)
}

/// An arm that is a box already (AZ-0140; F2 of VERIFY-55): the union of two
/// scalars, the merge of a nested conditional expression or of `and`, a list
/// literal or a call returning a list, beside a string (built or a `str`).
/// Like a scalar beside a string, it merges into a `dynamic` parameter, and
/// the box crosses its edge as it is. Before the repair the arm boxed it
/// again, and the verifier refused the program (R5: `box` takes a scalar and
/// got `union(int, float)`). No edge passes a box its own block builds.
#[test]
fn an_arm_that_is_a_box_already_crosses_its_edge_as_it_is() {
    let mut failures = Vec::new();
    for (source, name) in [
        // The union of a nested conditional expression beside a built string,
        // in the second arm and in the first.
        (
            "s = \"a\" + \"b\"\nd = s if 1 else (1 if 1 else 1.5)\n? d\n",
            azro_verify_pipeline::MODULE_BODY,
        ),
        (
            "s = \"a\" + \"b\"\nd = (1 if 1 else 1.5) if 1 else s\n? d\n",
            azro_verify_pipeline::MODULE_BODY,
        ),
        // The union beside a `str`, and the union of `and`.
        (
            "d = \"a\" if 1 else (1 if 1 else 1.5)\n? d\n",
            azro_verify_pipeline::MODULE_BODY,
        ),
        (
            "n = 1\nd = \"a\" if 1 else (n and 1.5)\n? d\n",
            azro_verify_pipeline::MODULE_BODY,
        ),
        // A list literal, and a call returning a list, beside a `str`.
        (
            "d = \"a\" if 1 else [1]\n? d\n",
            azro_verify_pipeline::MODULE_BODY,
        ),
        (
            "fn g(n) -> list:\n    return [n]\nd = \"a\" if 1 else g(1)\n? d\n",
            azro_verify_pipeline::MODULE_BODY,
        ),
        // The same inside a function: its merge is in the function.
        (
            "fn f(n) -> int:\n    d = \"a\" if n else (1 if n else 1.5)\n    ? d\n    return 1\n\
             ? f(1)\n? f(0)\n",
            "f",
        ),
    ] {
        // Every shape is judged: a failure of one does not hide the others.
        if let Err(failure) = crosses_as_it_is(source, name) {
            failures.push(format!("{source:?}: {failure}"));
        }
    }
    assert!(
        failures.is_empty(),
        "{} shape(s) failed:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

/// Whether the merge of the arms of the one conditional expression of the
/// function `name` of the module built from `source` passes the string on
/// one edge and the box already on the other, and the module passes the
/// verifier.
fn crosses_as_it_is(source: &str, name: &str) -> Result<(), String> {
    let ast = azro_parser::parse(source).expect("the source parses");
    let module = azro_verify_pipeline::translate_module(&ast, "program", source)
        .map_err(|diagnostics| format!("refused: {diagnostics:?}"))?;
    let function = function(&module, name);
    let merge = merge(function, Type::Dynamic);
    let edges = edges_into(function, merge.label.as_str());
    if edges.len() != 2 {
        return Err(format!("two edges into the merge, {edges:?}"));
    }
    let strings = edges
        .iter()
        .filter(|(arg, _)| {
            concatenated(function, arg) || matches!(op_of(function, arg), Some(Op::ConstStr(_)))
        })
        .count();
    if strings != 1 {
        return Err(format!("one edge passes the string, {edges:?}"));
    }
    let boxes = edges
        .iter()
        .filter(|(arg, _)| {
            matches!(parameter_type(function, arg), Some(Type::Union(_)))
                || matches!(
                    op_of(function, arg),
                    Some(Op::ListNew { .. } | Op::Call { .. })
                )
        })
        .count();
    if boxes != 1 {
        return Err(format!(
            "one edge passes a value that is a box already, {edges:?}"
        ));
    }
    for (arg, block) in &edges {
        if defines(block, arg, is_box) {
            return Err(format!(
                "{arg} is boxed again in the block of its edge: {:?}",
                block.instrs
            ));
        }
    }
    verify_module(&module).map_err(|error| error.to_string())
}

/// A box beside a scalar has no union: refused by name. The message names
/// the arms of a conditional expression (F3 of VERIFY-55); `and` and `or`
/// keep theirs.
#[test]
fn a_box_beside_a_scalar_stays_refused_by_name() {
    for source in [
        "d = [1] if 1 else 5\n? d\n",
        "fn f(n) -> list:\n    return [n]\nd = f(1) if 1 else 5\n? d\n",
    ] {
        let ast = azro_parser::parse(source).expect("the source parses");
        let diagnostics =
            azro_verify_pipeline::translate_module(&ast, "program", source).expect_err("refused");
        assert_eq!(
            diagnostics[0].message,
            "a conditional expression whose arms have no common type: one arm is a boxed value \
             (`union` or `dynamic`) and the other is not a string, so the arms are neither two \
             scalars nor a string beside a value of another kind",
            "{source:?}"
        );
    }
    // `and` and `or` keep their message: the box is the right operand (the
    // left one is a condition, refused elsewhere when it is a box).
    for source in ["n = 1\nd = n and [1]\n? d\n", "d = 1 or [1]\n? d\n"] {
        let ast = azro_parser::parse(source).expect("the source parses");
        let diagnostics =
            azro_verify_pipeline::translate_module(&ast, "program", source).expect_err("refused");
        assert_eq!(
            diagnostics[0].message, "a logical operator on a boxed value",
            "{source:?}"
        );
    }
}

/// A value of the explicit domain as an arm of a conditional expression
/// (AZ-0140; F2 of VERIFY-58): an owner or a reference merges with a value
/// of its own type only and never becomes a box, as the merge of an `if`
/// does, so the expression is refused by name whatever the other arm is: a
/// scalar, a string, an owner of another type, in either arm. Before the
/// repair an owner beside a scalar was refused with a text that named a
/// boxed value for both arms, and an owner beside a string was admitted by
/// the translation, then refused by the verifier with an internal error.
#[test]
fn an_owner_or_a_reference_as_an_arm_is_refused_by_name() {
    const RULE: &str = "; a value of the explicit memory domain merges with a value of its own type only and never becomes a box";
    const OWNER: &str = "an owner `own<int, 8>` of the explicit memory domain, which holds a `int`";
    const OWNER_OF_FLOAT: &str =
        "an owner `own<float, 8>` of the explicit memory domain, which holds a `float`";
    const REFERENCE: &str =
        "a reference `ref<int>` into an owner of the explicit memory domain, which holds a `int`";
    let mut failures = Vec::new();
    for (assignment, then, other) in [
        ("let d = o if 1 else 5\n", OWNER, "an `int`"),
        ("let d = r if 1 else 5\n", REFERENCE, "an `int`"),
        ("let d = o if 1 else p\n", OWNER, OWNER_OF_FLOAT),
        ("let d = o if 1 else \"a\"\n", OWNER, "a `str`"),
        ("let d = 5 if 1 else o\n", "an `int`", OWNER),
    ] {
        let source = format!(
            "fn f(n) mem explicit -> int:\n    own o = alloc int(n)\n    let r = &o\n    own p = alloc float(1.5)\n    {assignment}    return 1\n? f(1)\n"
        );
        let expected = format!(
            "a conditional expression whose arms have no common type: one arm is {then} and \
             the other {other}{RULE}"
        );
        // Every shape is judged: a failure of one does not hide the others.
        let ast = azro_parser::parse(&source).expect("the source parses");
        match azro_verify_pipeline::translate_module(&ast, "program", &source) {
            Err(diagnostics) if diagnostics[0].message == expected => {}
            Err(diagnostics) => failures.push(format!(
                "{source:?}: refused as {:?}, expected {expected:?}",
                diagnostics[0].message
            )),
            Ok(module) => failures.push(format!(
                "{source:?}: admitted by the translation, the verifier says {:?}",
                verify_module(&module).err().map(|error| error.to_string())
            )),
        }
    }
    assert!(
        failures.is_empty(),
        "{} shape(s) failed:\n{}",
        failures.len(),
        failures.join("\n")
    );
}

/// The box instruction of `block` whose result is `name`.
fn box_of<'a>(block: &'a Block, name: &str) -> &'a azro_ir::Instruction {
    block
        .instrs
        .iter()
        .find(|instruction| {
            instruction
                .result
                .as_ref()
                .is_some_and(|result| result.as_str() == name)
                && is_box(&instruction.op)
        })
        .unwrap_or_else(|| panic!("{name} is not boxed in its block: {:?}", block.instrs))
}

/// A built string in one arm and a scalar in the other: the merge takes a
/// `dynamic` parameter; the edge of the string passes it as it is, and the
/// edge of the scalar passes the box the block of that arm builds, the last
/// instruction of the block before its jump. Both programs of each shape,
/// the string in the first arm and in the second.
#[test]
fn a_built_string_beside_a_value_of_another_kind_translates() {
    for source in [
        "s = \"a\" + \"b\"\nd = s if 1 else 5\n? d\n",
        "s = \"a\" + \"b\"\nd = s if 1 else 1.5\n? d\n",
        "s = \"a\" + \"b\"\nd = s if 1 else true\n? d\n",
        "s = \"a\" + \"b\"\nd = 5 if 1 else s\n? d\n",
    ] {
        let module = translated(source);
        let merge = merge(body(&module), Type::Dynamic);
        let edges = edges_into(body(&module), merge.label.as_str());
        assert_eq!(edges.len(), 2, "{source:?}: two edges into the merge");
        let strings = edges
            .iter()
            .filter(|(arg, _)| concatenated(body(&module), arg))
            .count();
        let boxes = edges
            .iter()
            .filter(|(arg, block)| defines(block, arg, is_box))
            .count();
        assert_eq!(
            strings, 1,
            "{source:?}: one edge passes the built string, {edges:?}"
        );
        assert_eq!(
            boxes, 1,
            "{source:?}: one edge passes a box of its own block, {edges:?}"
        );
        for (arg, block) in &edges {
            if defines(block, arg, is_box) {
                let index = block
                    .instrs
                    .iter()
                    .position(|instruction| std::ptr::eq(instruction, box_of(block, arg)))
                    .expect("the box is in the block of its edge");
                assert_eq!(
                    index,
                    block.instrs.len() - 1,
                    "{source:?}: the box is the last instruction of the arm: {:?}",
                    block.instrs
                );
                let operand = match &box_of(block, arg).op {
                    Op::Box { operand } => operand.as_str(),
                    _ => unreachable!("a box"),
                };
                assert!(
                    defines(block, operand, |op| {
                        matches!(op, Op::ConstInt(_) | Op::ConstFloat(_) | Op::ConstBool(_))
                    }),
                    "{source:?}: the box takes the literal of the arm"
                );
            }
        }
    }
}

/// The union of two scalars: each arm crosses its edge as the box its own
/// block builds, with the union of their types. Before the repair both boxes
/// were lost and the verifier refused the program with V1.
#[test]
fn a_union_of_two_scalars_boxes_each_arm_in_its_own_block() {
    let module = translated("d = 1.5 if 1 else 5\n? d\n");
    let merge = merge(body(&module), Type::Union(vec![Type::Int, Type::Float]));
    let edges = edges_into(body(&module), merge.label.as_str());
    assert_eq!(edges.len(), 2, "two edges into the merge");
    for (arg, block) in &edges {
        assert!(
            defines(block, arg, is_box),
            "{arg} is not boxed in the block of its edge: {:?}",
            block.instrs
        );
        assert_eq!(
            box_of(block, arg).ty,
            Some(Type::Union(vec![Type::Int, Type::Float])),
            "the box carries the union of the types of the arms"
        );
    }
}

/// The merge holds a box on every edge, so the print takes it as it is: the
/// value of the merge is recorded as a built string (F8 of VERIFY-51 keeps
/// the comparison and the concatenation on it refused where they matter).
#[test]
fn the_merge_of_a_string_and_a_scalar_prints() {
    let module = translated("s = \"a\" + \"b\"\nd = s if 1 else 5\n? d\n");
    let merge = merge(body(&module), Type::Dynamic);
    let printed = body(&module)
        .blocks
        .iter()
        .flat_map(|block| &block.instrs)
        .find(|instruction| matches!(instruction.op, Op::Print { .. }))
        .expect("the print");
    assert_eq!(
        match &printed.op {
            Op::Print { operand } => operand.as_str().to_owned(),
            _ => unreachable!("a print"),
        },
        merge.params[0].name.as_str(),
        "the print takes the parameter of the merge"
    );
}
