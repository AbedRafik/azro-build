//! A callee of the file annotated `-> list` (AZ-0320): the result of a call of one of them is a
//! list the translation knows, as the result of a callee annotated `-> dict` is a dict it knows
//! (AZ-0099, slice 4d) and as the result of an imported function annotated `-> list` is in its
//! importer (AZ-0314). Before, a caller of the file alone ignored the annotation: `make().append(1)`
//! was refused. The annotation decides and not the body: a `-> list` function may return a box of
//! another kind on a path, and the services then refuse it at run time.

use azro_ir::verify::verify_module;
use azro_ir::{Function, Module, Op, Type, ValueId};
use azro_verify_pipeline::{MODULE_BODY, TranslationDiagnostic, translate_module};

fn translated(source: &str) -> Result<Module, Vec<TranslationDiagnostic>> {
    translate_module(
        &azro_parser::parse(source).expect("the source parses"),
        "program",
        source,
    )
}

/// The module `source` translates to, which must pass the verifier of the
/// Typed IR.
fn accepted(source: &str) -> Module {
    let module = translated(source).unwrap_or_else(|diagnostics| {
        panic!("{source:?}: refused: {diagnostics:?}");
    });
    verify_module(&module).unwrap_or_else(|report| panic!("{source:?}: {report}"));
    module
}

fn function<'a>(module: &'a Module, name: &str) -> &'a Function {
    module
        .functions
        .iter()
        .find(|function| function.name.as_str() == name)
        .unwrap_or_else(|| panic!("no function `{name}`"))
}

/// The operations of `function`, in order.
fn ops(function: &Function) -> Vec<&Op> {
    function
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .map(|instruction| &instruction.op)
        .collect()
}

/// The value each call of `callee` computes in `function`, in order.
fn call_results(function: &Function, callee: &str) -> Vec<ValueId> {
    function
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .filter_map(|instruction| match &instruction.op {
            Op::Call { callee: called, .. } if called.as_str() == callee => {
                instruction.result.clone()
            }
            _ => None,
        })
        .collect()
}

const MAKE: &str = "fn make() -> list:\n    return [1, 2]\n\n";

/// The file that defines `make` beside the statements `body`.
fn with_make(body: &str) -> String {
    format!("{MAKE}{body}")
}

/// In a function of the file: `make().append(3)` translates, a name bound to
/// the result of a call is a list the translation knows (its append, its
/// index), and `len` of the result of a call is the length of a list.
#[test]
fn a_callee_annotated_list_gives_a_list_the_translation_knows() {
    let module = accepted(&with_make(
        "fn show():\n    make().append(3)\n    xs = make()\n    xs.append(4)\n    ? xs[0]\n    \
         ? len(xs)\n    ? len(make())\n",
    ));
    let make = function(&module, "make");
    assert_eq!(
        make.result,
        Type::Dynamic,
        "the result of a list callee is a box"
    );
    let show = function(&module, "show");
    let results = call_results(show, "make");
    assert_eq!(results.len(), 3, "three calls of `make`");
    let appends: Vec<&ValueId> = ops(show)
        .iter()
        .filter_map(|op| match op {
            Op::ListAppend { list, .. } => Some(list),
            _ => None,
        })
        .collect();
    assert_eq!(
        appends,
        [&results[0], &results[1]],
        "the append on the result of the call, and the append through the name"
    );
    let lengths: Vec<&ValueId> = ops(show)
        .iter()
        .filter_map(|op| match op {
            Op::ListLen { list } => Some(list),
            _ => None,
        })
        .collect();
    assert_eq!(
        lengths,
        [&results[1], &results[2]],
        "the length through the name, and the length of the result of the call"
    );
    assert!(
        ops(show)
            .iter()
            .any(|op| matches!(op, Op::ListGet { list, .. } if *list == results[1])),
        "the index through the name is the index of a list"
    );
}

/// At the top level of the file: the body of the module calls `make` as a
/// function of the file does.
#[test]
fn the_module_body_knows_the_list_a_callee_of_the_file_returns() {
    let module = accepted(&with_make(
        "make().append(3)\nxs = make()\nxs.append(4)\n? len(xs)\n",
    ));
    let body = function(&module, MODULE_BODY);
    let results = call_results(body, "make");
    assert_eq!(results.len(), 2, "two calls of `make`");
    let ops = ops(body);
    let appends: Vec<&ValueId> = ops
        .iter()
        .filter_map(|op| match op {
            Op::ListAppend { list, .. } => Some(list),
            _ => None,
        })
        .collect();
    assert_eq!(appends, [&results[0], &results[1]]);
    assert!(
        ops.iter()
            .any(|op| matches!(op, Op::ListLen { list } if *list == results[1])),
        "{ops:?}"
    );
}

/// A module-level binding a `-> list` callee fills holds a list for every
/// function of the file: a function that appends to it names the service of
/// a list.
#[test]
fn a_module_level_binding_a_list_callee_fills_is_a_list_inside_a_function() {
    let module = accepted(&with_make("xs = make()\n\nfn grow():\n    xs.append(3)\n"));
    let grow = function(&module, "grow");
    let instructions: Vec<&azro_ir::Instruction> = grow
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .collect();
    let [append] = instructions
        .iter()
        .filter_map(|instruction| match &instruction.op {
            Op::ListAppend { list, .. } => Some(list),
            _ => None,
        })
        .collect::<Vec<_>>()[..]
    else {
        panic!("one append in `grow`: {instructions:?}");
    };
    let read = instructions
        .iter()
        .find(|instruction| instruction.result.as_ref() == Some(append));
    assert!(
        matches!(
            read.map(|instruction| &instruction.op),
            Some(Op::LoadGlobal { slot }) if slot.as_str() == "global.xs"
        ),
        "the list is the binding read through its slot: {instructions:?}"
    );
}

/// `len(make())` is the length of a list, `list.len`: the service R24,
/// which refuses at run time a box that is no list. The instruction is the
/// one a box of an unknown kind takes too, so this held before the
/// annotation was read; it is kept so that it stays.
#[test]
fn the_length_of_the_result_of_a_list_callee_is_the_length_of_a_list() {
    let module = accepted(&with_make("? len(make())\n"));
    let body = function(&module, MODULE_BODY);
    let results = call_results(body, "make");
    assert_eq!(results.len(), 1, "one call of `make`");
    let lengths: Vec<&ValueId> = ops(body)
        .iter()
        .filter_map(|op| match op {
            Op::ListLen { list } | Op::DictLen { dict: list } | Op::StrLen { string: list } => {
                Some(list)
            }
            _ => None,
        })
        .collect();
    assert_eq!(
        lengths,
        [&results[0]],
        "one length, of the result of the call"
    );
}

/// The annotation decides and not the body of the callee: a function
/// annotated `-> list` that returns a dict on a path is not refused by the
/// translation, here or in its own definition, since it returns a list on
/// another path (VERIFY-49, F2) and a box of another kind stays a box. The
/// call is the call of a list callee, and the service of the list refuses
/// the dict at run time.
#[test]
fn a_callee_annotated_list_that_returns_a_dict_on_a_path_is_not_refused() {
    let source = concat!(
        "fn make(n: int) -> list:\n    if n > 0:\n        return {}\n    return [n]\n\n",
        "fn show():\n    make(1).append(2)\n    ? len(make(0))\n",
    );
    let module = accepted(source);
    let show = function(&module, "show");
    let results = call_results(show, "make");
    assert_eq!(results.len(), 2);
    let ops = ops(show);
    assert!(
        ops.iter()
            .any(|op| matches!(op, Op::ListAppend { list, .. } if *list == results[0])),
        "{ops:?}"
    );
    assert!(
        ops.iter()
            .any(|op| matches!(op, Op::ListLen { list } if *list == results[1])),
        "{ops:?}"
    );
}

/// An unannotated callee gives a box the translation does not know: its
/// append stays refused by name.
#[test]
fn the_result_of_an_unannotated_callee_is_no_list_the_translation_knows() {
    let diagnostics =
        translated("fn make():\n    return [1, 2]\n\nfn show():\n    make().append(3)\n")
            .expect_err("the append on a box of an unknown kind is refused");
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert_eq!(
        diagnostics[0].function, "show",
        "the append, in the function that writes it: {diagnostics:?}"
    );
    assert!(
        diagnostics[0]
            .message
            .contains("a value the translation does not know to be a list"),
        "{diagnostics:?}"
    );
}
