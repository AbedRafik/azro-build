//! The Typed IR of the `if` chain — `if`, `elif`, `else`, `unless`, nested
//! and inside a loop — bound block by block: the split of `if_chain` into
//! its head and the join `branch_join`, read by an `if`, an `unless` and a
//! `match` alike (AZ-0169), left these shapes untouched. The blocks are
//! named as the translation numbers them, in the order it closes them.

use azro_ir::printer::print_module;
use azro_ir::verify::verify_module;
use azro_ir::{Function, Terminator, Type};
use azro_verify_pipeline::translate_module;

fn translated(source: &str) -> azro_ir::Module {
    let ast = azro_parser::parse(source).expect("the source parses");
    let module = translate_module(&ast, "program", source)
        .unwrap_or_else(|diagnostics| panic!("refused: {diagnostics:?}"));
    verify_module(&module).expect("the module passes the verifier");
    module
}

fn function(source: &str, name: &str) -> Function {
    translated(source)
        .functions
        .iter()
        .find(|function| function.name.as_str() == name)
        .cloned()
        .unwrap_or_else(|| panic!("{name} is not a function of the module"))
}

/// One row per block but `err`: `label: br then, else`, `label: jump
/// target`, `label: ret`.
fn shape(function: &Function) -> Vec<String> {
    function
        .blocks
        .iter()
        .filter(|block| block.label.as_str() != "err")
        .map(|block| {
            let label = block.label.as_str();
            match &block.term {
                Terminator::Br {
                    then_edge,
                    else_edge,
                    ..
                } => format!(
                    "{label}: br {}, {}",
                    then_edge.target.as_str(),
                    else_edge.target.as_str()
                ),
                Terminator::Jump { target, .. } => {
                    format!("{label}: jump {}", target.as_str())
                }
                Terminator::Ret { .. } => format!("{label}: ret"),
                other => format!("{label}: {other:?}"),
            }
        })
        .collect()
}

/// The blocks that take parameters, with the number of their parameters.
fn parameters_of(function: &Function) -> Vec<(String, usize)> {
    function
        .blocks
        .iter()
        .filter(|block| !block.params.is_empty())
        .map(|block| (block.label.as_str().to_owned(), block.params.len()))
        .collect()
}

const IF_ELIF_ELSE_RETURNS: &str = "fn name(n)\n    if n == 1\n        return \"one\"\n    \
                                    elif n == 2\n        return \"two\"\n    else:\n        \
                                    return \"many\"\n? name(1)\n? name(2)\n? name(9)\n";

/// Every arm returns: no merge block, three blocks end with `ret`, the true
/// edge of the first comparison opens the first body.
#[test]
fn an_if_elif_else_whose_arms_return_has_no_merge() {
    let name = function(IF_ELIF_ELSE_RETURNS, "name");
    assert_eq!(name.result, Type::Str);
    assert_eq!(
        shape(&name),
        [
            "entry: br b1, b2",
            "b1: ret",
            "b2: br b7, b8",
            "b7: ret",
            "b8: ret"
        ],
        "{}",
        print_module(&translated(IF_ELIF_ELSE_RETURNS))
    );
}

/// The statement form with a `let` rebound in each path: the inner merge
/// of the `elif` with the `else` and the outer merge of the `if` with the
/// rest, each taking the name as a block parameter.
#[test]
fn an_if_elif_else_joins_through_two_nested_merges() {
    let source = "fn f(n)\n    let m = 0\n    if n == 1\n        m = 1\n        ? m\n    \
                  elif n == 2\n        m = 2\n        ? m\n    else:\n        m = 3\n        \
                  ? m\n    ? m\n?f(1)\n?f(2)\n?f(9)\n";
    let f = function(source, "f");
    assert_eq!(
        shape(&f),
        [
            "entry: br b1, b2",
            "b2: br b6, b7",
            "b6: jump b8",
            "b7: jump b8",
            "b1: jump b3",
            "b8: jump b3",
            "b3: ret",
        ],
        "{}",
        print_module(&translated(source))
    );
    assert_eq!(
        parameters_of(&f),
        [("b8".to_owned(), 1), ("b3".to_owned(), 1)]
    );
}

/// `unless cond: body else: other` runs its body when the condition is
/// false: the two edges are swapped, the body stays in the first block.
#[test]
fn unless_swaps_the_two_edges() {
    let source = "fn f(n)\n    unless n == 1\n        ? \"not one\"\n    else:\n        \
                  ? \"one\"\n    ? \"after\"\n?f(1)\n?f(9)\n";
    let f = function(source, "f");
    assert_eq!(
        shape(&f),
        ["entry: br b2, b1", "b1: jump b3", "b2: jump b3", "b3: ret"],
        "{}",
        print_module(&translated(source))
    );

    let alone = "fn f(n)\n    unless n == 1\n        ? \"not one\"\n    ? \"after\"\n?f(1)\n\
                 ?f(9)\n";
    let f = function(alone, "f");
    assert_eq!(
        shape(&f),
        ["entry: br b2, b1", "b1: jump b3", "b2: jump b3", "b3: ret"],
        "{}",
        print_module(&translated(alone))
    );
    // Without an `else` the false edge of the swap (the `else` label) is the
    // empty path: the block `b2` holds the jump alone.
    let empty = f
        .blocks
        .iter()
        .find(|block| block.label.as_str() == "b2")
        .expect("the empty path");
    assert!(empty.instrs.is_empty(), "{empty:?}");
}

/// An `if` inside an arm of an `unless`, and an `if` whose body leaves a
/// loop: the edges keep their targets; a path that ends with `continue`
/// leaves no block to the merge.
#[test]
fn nested_and_in_a_loop() {
    let nested = "fn f(n, k)\n    unless n == 1\n        if k == 2\n            ? \"k 2\"\n    \
                  else:\n        ? \"n 1\"\n    ? \"after\"\n?f(1, 2)\n?f(9, 2)\n?f(9, 9)\n";
    let f = function(nested, "f");
    assert_eq!(
        shape(&f),
        [
            "entry: br b2, b1",
            "b1: br b5, b6",
            "b5: jump b7",
            "b6: jump b7",
            "b7: jump b3",
            "b2: jump b3",
            "b3: ret",
        ],
        "{}",
        print_module(&translated(nested))
    );

    let source = "fn f(n)\n    let i = 0\n    while i < n\n        if i == 1\n            \
                  continue\n        i += 1\n    ? \"done\"\n?f(3)\n";
    let f = function(source, "f");
    assert_eq!(
        shape(&f),
        [
            "entry: jump b1",
            "b1: br b2, b3",
            "b2: br b6, b7",
            "b6: jump b1",
            "b7: jump b8",
            "b8: jump b1",
            "b3: ret",
        ],
        "{}",
        print_module(&translated(source))
    );
    assert_eq!(
        parameters_of(&f),
        [("b1".to_owned(), 1), ("b3".to_owned(), 1)]
    );
}
