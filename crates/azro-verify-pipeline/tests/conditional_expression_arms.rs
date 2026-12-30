//! The arms of a conditional expression beside a built string (AZ-0140; F3
//! of VERIFY-51): a built string in one arm and a value of another kind in
//! the other (`s if 1 else 5`) merges into a `dynamic` parameter, and the
//! arm of the other kind crosses its edge as the box its own block builds.
//! Before the repair the box went into a block the merge drops: the edge
//! passed a value nothing defined, and the verifier refused the program with
//! V1 ("argument ... of jump is not defined") where the translation decides.
//! The union of two scalars (`1.5 if 1 else 5`) boxes each arm the same way,
//! and a box beside a scalar stays refused by name.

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

/// The one block of the module body whose single parameter has the type
/// `ty`: the merge of the arms of a conditional expression.
fn merge(module: &Module, ty: Type) -> &Block {
    let merges: Vec<&Block> = module.functions[0]
        .blocks
        .iter()
        .filter(|block| block.params.len() == 1 && block.params[0].ty == ty)
        .collect();
    assert_eq!(merges.len(), 1, "one merge of the arms: {module:?}");
    merges[0]
}

/// For each edge into the block `label` of the module body, the argument it
/// passes and the block the edge leaves.
fn edges_into<'m>(module: &'m Module, label: &str) -> Vec<(String, &'m Block)> {
    let mut edges = Vec::new();
    for block in &module.functions[0].blocks {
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

/// Whether a block of the module body defines `name` by a concatenation.
fn concatenated(module: &Module, name: &str) -> bool {
    module.functions[0]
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
        let merge = merge(&module, Type::Dynamic);
        let edges = edges_into(&module, merge.label.as_str());
        assert_eq!(edges.len(), 2, "{source:?}: two edges into the merge");
        let strings = edges
            .iter()
            .filter(|(arg, _)| concatenated(&module, arg))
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
    let merge = merge(&module, Type::Union(vec![Type::Int, Type::Float]));
    let edges = edges_into(&module, merge.label.as_str());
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

/// A box beside a scalar has no union: refused by name, as before.
#[test]
fn a_box_beside_a_scalar_stays_refused_by_name() {
    for source in [
        "d = [1] if 1 else 5\n? d\n",
        "fn f(n) -> list:\n    return [n]\nd = f(1) if 1 else 5\n? d\n",
    ] {
        let ast = azro_parser::parse(source).expect("the source parses");
        let diagnostics =
            azro_verify_pipeline::translate_module(&ast, "program", source).expect_err("refused");
        assert!(
            diagnostics[0]
                .message
                .contains("a logical operator on a boxed value"),
            "{source:?}: {:?}",
            diagnostics[0].message
        );
    }
}

/// The merge holds a box on every edge, so the print takes it as it is: the
/// value of the merge is recorded as a built string (F8 of VERIFY-51 keeps
/// the comparison and the concatenation on it refused where they matter).
#[test]
fn the_merge_of_a_string_and_a_scalar_prints() {
    let module = translated("s = \"a\" + \"b\"\nd = s if 1 else 5\n? d\n");
    let merge = merge(&module, Type::Dynamic);
    let printed = module.functions[0]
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
