//! An arm of an `if` that returns ends with its `ret`: the translation
//! opens a fresh block after it (`terminate`) and, before, closed that empty
//! tail with a jump to the merge, so the Typed IR held a block that no edge
//! reached and that held nothing (AZ-0145; VERIFY-63, R1). The tail of an arm
//! that returned is left out, as the block after the last `return` of a
//! function is: the IR of the function holds the blocks its edges reach.
//!
//! The first shape is the one of `explicit_managed_callee.rs` whose call
//! stands in a branch, without the modifier: its blocks are `entry`, the two
//! arms, the merge and the `err` block of the call. The second holds an
//! `elif` chain and a nested `if`, with three arms that return, and is
//! translated under the modifier as well.

use azro_ir::verify::verify_module;
use azro_ir::{Function, Module, Terminator};
use azro_verify_pipeline::TranslatedModule;

fn parsed(source: &str) -> azro_ast::Module {
    azro_parser::parse(source).expect("the source parses")
}

fn translated(source: &str) -> TranslatedModule {
    azro_verify_pipeline::translate_module_with_ownership(&parsed(source), "program", source)
        .unwrap_or_else(|error| panic!("the translation refuses the program: {error:?}"))
}

/// `source` without the modifier of its `mem explicit` function: the module
/// an emitter that does not check the call path would build.
fn unchecked(source: &str) -> TranslatedModule {
    let automatic = source.replacen(" mem explicit -> int:", " -> int:", 1);
    assert_ne!(automatic, source, "the header of `h` carries the modifier");
    translated(&automatic)
}

fn function<'a>(module: &'a Module, name: &str) -> &'a Function {
    module
        .functions
        .iter()
        .find(|function| function.name.as_str() == name)
        .unwrap_or_else(|| panic!("no function `{name}`"))
}

/// The labels of the blocks of `function`, in their order.
fn labels(function: &Function) -> Vec<&str> {
    function
        .blocks
        .iter()
        .map(|block| block.label.as_str())
        .collect()
}

/// The labels of the blocks the edges of the terminators of `function`
/// reach.
fn targets(function: &Function) -> Vec<&str> {
    function
        .blocks
        .iter()
        .flat_map(|block| match &block.term {
            Terminator::Jump { target, .. } => vec![target.as_str()],
            Terminator::Br {
                then_edge,
                else_edge,
                ..
            } => vec![then_edge.target.as_str(), else_edge.target.as_str()],
            _ => Vec::new(),
        })
        .collect()
}

/// The blocks of `function` no terminator reaches, its entry and its `err`
/// block excepted: the entry is where the function starts, and a raising
/// instruction reaches `err` by its error edge, which no terminator writes.
fn unreached(function: &Function) -> Vec<&str> {
    let targets = targets(function);
    labels(function)
        .into_iter()
        .filter(|label| *label != "entry" && *label != "err" && !targets.contains(label))
        .collect()
}

/// Whether the block `label` of `function` ends with a `ret`.
fn returns(function: &Function, label: &str) -> bool {
    function
        .blocks
        .iter()
        .find(|block| block.label.as_str() == label)
        .is_some_and(|block| matches!(block.term, Terminator::Ret { .. }))
}

/// The shape of `explicit_managed_callee.rs` whose call stands in the then
/// arm of an `if` that returns.
const ARM_THAT_RETURNS: &str = concat!(
    "fn alloc(n: int) -> int:\n    let xs = [n]\n    return len(xs)\n\n",
    "fn h(n: int) mem explicit -> int:\n    if n > 0:\n        return alloc(n)\n",
    "    return 0\n",
);

/// Three arms return: the first arm of the chain, the arm of the `if`
/// nested in its `elif`, and that `elif` itself.
const ELIFS_AND_A_NESTED_IF: &str = concat!(
    "fn h(n: int) mem explicit -> int:\n    if n > 0:\n        return 1\n    elif n < 0:\n",
    "        if n == -1:\n            return 2\n        return 3\n",
    "    return 0\n",
);

/// The function whose then arm returns holds five blocks and no sixth: its
/// entry, the arm that returns, the edge without a body of the `if`, the
/// merge and the `err` block of the call. Before, a sixth block stood
/// between the arm and the merge, empty and reached by no edge.
#[test]
fn the_block_after_an_arm_that_returns_is_left_out() {
    let module = unchecked(ARM_THAT_RETURNS);
    let h = function(&module.module, "h");
    assert_eq!(
        labels(h),
        ["entry", "b1", "b2", "b3", "err"],
        "{}",
        azro_ir::printer::print_function(h)
    );
    // The premise of the shape: the arm that returns holds the call.
    assert!(returns(h, "b1"), "{}", azro_ir::printer::print_function(h));
    assert!(
        h.blocks[1]
            .instrs
            .iter()
            .any(
                |instruction| azro_ir::printer::print_instruction(instruction)
                    .contains("call @alloc")
            ),
        "{}",
        azro_ir::printer::print_function(h)
    );
    assert!(unreached(h).is_empty(), "{:?}", unreached(h));
    verify_module(&module.module).unwrap_or_else(|report| panic!("the verifier refuses: {report}"));
}

/// An `elif` chain and a nested `if` leave one block out per arm that
/// returns: the chain, its `elif` and the nested `if` each ended with such a
/// block. The function is translated without the modifier and under it.
#[test]
fn an_elif_chain_and_a_nested_if_leave_no_block_behind_an_arm_that_returns() {
    let expected = [
        "entry", "b1", "b2", "b7", "b11", "b12", "b13", "b8", "b9", "b3",
    ];
    let automatic = unchecked(ELIFS_AND_A_NESTED_IF);
    let explicit = translated(ELIFS_AND_A_NESTED_IF);
    for (name, module) in [("unchecked", &automatic), ("explicit", &explicit)] {
        let h = function(&module.module, "h");
        assert_eq!(
            labels(h),
            expected,
            "{name}: {}",
            azro_ir::printer::print_function(h)
        );
        for arm in ["b1", "b11", "b13"] {
            assert!(
                returns(h, arm),
                "{name}: the arm `{arm}` returns: {}",
                azro_ir::printer::print_function(h)
            );
        }
        assert!(unreached(h).is_empty(), "{name}: {:?}", unreached(h));
        verify_module(&module.module)
            .unwrap_or_else(|report| panic!("{name}: the verifier refuses: {report}"));
    }
    assert!(
        explicit.explicit.contains_key("h"),
        "`h` is published as explicit"
    );
}
