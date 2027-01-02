//! The translation of the native entry on the corpus, without LLVM (the
//! native entry, slice R1): every accepted case translates to a module the
//! verifier of the Typed IR accepts, and every refused case is refused with
//! its construct and its position.

mod common;

use std::collections::HashSet;

use azro_ir::verify::verify_module;
use azro_ir::{BinaryOp, Block, Function, Label, Op, Terminator, ValueId};

use common::source::{self, ACCEPTED, REFUSED};

#[test]
fn every_accepted_case_translates_to_a_module_the_verifier_accepts() {
    for case in ACCEPTED {
        let module = translated(case).unwrap_or_else(|diagnostics| {
            panic!("{case}: refused: {diagnostics:?}");
        });
        let verified = verify_module(&module);
        assert!(verified.is_ok(), "{case}: {verified:?}");
        assert!(
            module
                .functions
                .iter()
                .any(|function| function.name.as_str() == "module"),
            "{case}: no module body"
        );
    }
}

fn translated(
    case: &str,
) -> Result<azro_ir::Module, Vec<azro_verify_pipeline::TranslationDiagnostic>> {
    source::translated(case)
}

#[test]
fn every_refused_case_is_refused_with_its_construct_and_its_position() {
    for (case, construct) in REFUSED {
        source::refusal(case, construct);
    }
}

/// AZ-0157: the three cases of the error text translate to a module the
/// verifier accepts; the module body holds a guarded call whose target
/// starts with the two reads of the pending error, and the lifted body is a
/// function of the module.
#[test]
fn the_cases_of_the_error_text_translate_to_a_module_the_verifier_accepts() {
    for case in [
        "syntax_raise_try_finally",
        "try_catch_runtime_error",
        "try_catch_uncaught_error",
    ] {
        let module =
            translated(case).unwrap_or_else(|diagnostics| panic!("{case}: {diagnostics:?}"));
        assert!(verify_module(&module).is_ok(), "{case}");
        let body = module
            .functions
            .iter()
            .find(|function| function.name.as_str() == "module")
            .expect("the module body");
        let (call, target) = body
            .blocks
            .iter()
            .flat_map(|block| block.instrs.iter())
            .find_map(|instruction| match &instruction.op {
                Op::Call {
                    callee,
                    catch: Some(target),
                    ..
                } if callee.as_str().starts_with("<try ") => {
                    Some((callee.as_str(), target.clone()))
                }
                _ => None,
            })
            .unwrap_or_else(|| panic!("{case}: no guarded call"));
        assert!(
            module
                .functions
                .iter()
                .any(|function| function.name.as_str() == call),
            "{case}: the lifted body is a function of the module"
        );
        let block = body
            .blocks
            .iter()
            .find(|block| block.label == target)
            .unwrap_or_else(|| panic!("{case}: the catch target is a block"));
        assert!(
            matches!(block.instrs.first().map(|i| &i.op), Some(Op::ErrCode))
                && matches!(block.instrs.get(1).map(|i| &i.op), Some(Op::ErrTake)),
            "{case}: the catch target starts with err.code and err.take"
        );
    }
}

#[test]
fn a_for_loop_is_refused_with_its_construct_and_its_position() {
    source::for_loop_is_refused();
}

#[test]
fn a_syntax_error_is_refused_by_the_parser_before_the_translation() {
    source::syntax_error_is_refused_by_the_parser();
}

#[test]
fn a_while_loop_carries_the_locals_its_body_assigns() {
    // The shape of the fixture `while_loop`: `head` receives `i` and
    // `total`, and `exit` gives them back.
    let module = translated("while_loop").expect("translates");
    let body = module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "module")
        .expect("the module body");
    let head = body
        .blocks
        .iter()
        .find(|block| block.params.len() == 2)
        .expect("the head of the loop");
    assert_eq!(head.params.len(), 2, "{:?}", head.params);
    assert_eq!(module.functions.len(), 1);
}

/// The `while` loop of the module body of `case`, on the Typed IR: the
/// module body, the index of the header (the block with parameters whose
/// terminator is a `br`) and the index of the body (the block of the `then`
/// edge of the header).
struct WhileLoop {
    function: Function,
    header: usize,
    inner: usize,
}

fn while_loop_of(case: &str) -> WhileLoop {
    let module = translated(case).unwrap_or_else(|diagnostics| panic!("{case}: {diagnostics:?}"));
    let function = module
        .functions
        .into_iter()
        .find(|function| function.name.as_str() == "module")
        .expect("the module body");
    let header = function
        .blocks
        .iter()
        .position(|block| !block.params.is_empty() && matches!(block.term, Terminator::Br { .. }))
        .unwrap_or_else(|| panic!("{case}: no header of a `while` loop"));
    let Terminator::Br { then_edge, .. } = &function.blocks[header].term else {
        unreachable!("the header ends with a `br`");
    };
    let inner = function
        .blocks
        .iter()
        .position(|block| block.label == then_edge.target)
        .unwrap_or_else(|| panic!("{case}: no body of the `while` loop"));
    WhileLoop {
        function,
        header,
        inner,
    }
}

impl WhileLoop {
    fn header(&self) -> &Block {
        &self.function.blocks[self.header]
    }

    fn inner(&self) -> &Block {
        &self.function.blocks[self.inner]
    }

    /// The parameters of the header, which carry the locals the body assigns.
    fn header_parameters(&self) -> HashSet<&ValueId> {
        self.header()
            .params
            .iter()
            .map(|param| &param.name)
            .collect()
    }

    /// The values the entry block defines with a `const.int`: the ones the
    /// locals held before the loop.
    fn entry_constants(&self) -> HashSet<&ValueId> {
        self.function.blocks[0]
            .instrs
            .iter()
            .filter(|instruction| matches!(instruction.op, Op::ConstInt(_)))
            .filter_map(|instruction| instruction.result.as_ref())
            .collect()
    }
}

/// The operands of the binary operation that defines `value` in `block`.
fn operands<'i>(block: &'i Block, value: &ValueId) -> (&'i ValueId, &'i ValueId) {
    let instruction = block
        .instrs
        .iter()
        .find(|instruction| instruction.result.as_ref() == Some(value))
        .unwrap_or_else(|| panic!("nothing in {} defines {value}", block.label));
    let Op::Binary { lhs, rhs, .. } = &instruction.op else {
        panic!(
            "{value} is not defined by a binary operation: {:?}",
            instruction.op
        );
    };
    (lhs, rhs)
}

/// The edges of the terminator of `block`: the label of each target and the
/// arguments given to it.
fn edges(block: &Block) -> Vec<(&Label, &[ValueId])> {
    match &block.term {
        Terminator::Jump { target, args, .. } => vec![(target, args)],
        Terminator::Br {
            then_edge,
            else_edge,
            ..
        } => vec![
            (&then_edge.target, &then_edge.args),
            (&else_edge.target, &else_edge.args),
        ],
        _ => Vec::new(),
    }
}

#[test]
fn the_condition_of_a_while_loop_reads_a_parameter_of_its_header() {
    // `while i < 5`: the header receives `i` as a parameter, and the
    // comparison reads it. On the `0` the entry block defined, the condition
    // would stay true forever and the program would never end.
    let loopy = while_loop_of("while_loop");
    let Terminator::Br { cond, .. } = &loopy.header().term else {
        unreachable!("the header ends with a `br`");
    };
    let (lhs, _) = operands(loopy.header(), cond);
    let parameters = loopy.header_parameters();
    assert!(
        parameters.contains(lhs),
        "the condition reads {lhs}, not one of the parameters of the header {parameters:?}"
    );
    assert!(
        !loopy.entry_constants().contains(lhs),
        "the condition reads {lhs}, a constant of the entry block"
    );
}

#[test]
fn the_additions_of_the_body_of_a_while_loop_read_a_parameter_of_the_header() {
    // `total = total + i` and `i = i + 1` (`i += 1` in `while_break_continue`)
    // read the values of the current iteration. On the constants of the
    // entry block they would give `0 + 0` and `0 + 1` at every iteration.
    for case in ["while_loop", "while_break_continue"] {
        let loopy = while_loop_of(case);
        let parameters = loopy.header_parameters();
        let constants = loopy.entry_constants();
        let additions: Vec<&ValueId> = loopy
            .inner()
            .instrs
            .iter()
            .filter(|instruction| {
                matches!(
                    instruction.op,
                    Op::Binary {
                        op: BinaryOp::IAdd,
                        ..
                    }
                )
            })
            .filter_map(|instruction| instruction.result.as_ref())
            .collect();
        assert!(!additions.is_empty(), "{case}: the body adds");
        for addition in additions {
            let (lhs, rhs) = operands(loopy.inner(), addition);
            assert!(
                parameters.contains(lhs) || parameters.contains(rhs),
                "{case}: {addition} adds {lhs} and {rhs}, not a parameter of the header {parameters:?}"
            );
            for operand in [lhs, rhs] {
                assert!(
                    !constants.contains(operand),
                    "{case}: {addition} adds {operand}, a constant of the entry block"
                );
            }
        }
    }
}

#[test]
fn the_edges_of_a_while_loop_pass_the_values_of_the_current_iteration() {
    // The end of the body and `continue` edge to the header, `break` to the
    // exit, which is the `else` edge of the header. Only the edge that
    // enters the loop, from the entry block, gives the constants the locals
    // held before it: every other edge to the header or to the exit gives a
    // parameter of the header or a value computed after it.
    for case in ["while_loop", "while_break_continue"] {
        let loopy = while_loop_of(case);
        let header = loopy.header().label.clone();
        let exit = match &loopy.header().term {
            Terminator::Br { else_edge, .. } => else_edge.target.clone(),
            _ => unreachable!("the header ends with a `br`"),
        };
        let constants = loopy.entry_constants();
        let mut back_edges = 0;
        for (index, block) in loopy.function.blocks.iter().enumerate() {
            for (target, args) in edges(block) {
                if *target != header && *target != exit {
                    continue;
                }
                if index == 0 && *target == header {
                    continue;
                }
                for arg in args {
                    assert!(
                        !constants.contains(arg),
                        "{case}: the edge of {} to {target} gives {arg}, a constant of the entry block",
                        block.label
                    );
                }
                back_edges += usize::from(*target == header);
            }
        }
        assert!(back_edges >= 1, "{case}: no edge returns to the header");
    }
}

#[test]
fn a_function_outside_the_subset_is_a_diagnostic_not_a_stub() {
    // `split` of a string without its argument: outside the subset (its five
    // methods translate since AZ-0171 and a method a string does not have is
    // a call through R50 since AZ-0353; a loop over a list or over a range is
    // translated, AZ-0099 slice 4c and AZ-0066).
    let source = "fn f(n)\n    ? \"ab\".split()\n\n? f(1)\n";
    let module = azro_parser::parse(source).expect("parses");
    let diagnostics =
        azro_verify_pipeline::translate_module(&module, "stub", source).expect_err("refused");
    let first = diagnostics
        .iter()
        .find(|diagnostic| diagnostic.function == "f")
        .expect("the diagnostic of `f`");
    assert_eq!(first.line, 2);
    assert!(
        first
            .message
            .contains("`split` of a string without an argument"),
        "{first:?}"
    );
}

#[test]
fn a_call_is_written_with_the_result_of_its_callee() {
    let module = translated("fn_recursion_depth_200").expect("translates");
    for (name, result) in [
        ("count_down", azro_ir::Type::Int),
        ("is_even", azro_ir::Type::Bool),
    ] {
        let function = module
            .functions
            .iter()
            .find(|function| function.name.as_str().trim_start_matches('@') == name)
            .expect("the function");
        assert_eq!(function.result, result, "{name}");
    }
}

/// The rules of slice R1b, each read on a case of the corpus the native entry
/// refused before: the translation admits the construct, the verifier admits
/// the module, and the Typed IR holds the instruction the rule emits.
#[test]
fn the_rules_of_slice_r1b_translate_and_verify() {
    for (case, instruction) in [
        ("logic_and_or_not", "beq"),
        ("logic_values", "truthy"),
        ("syntax_bitwise_operators", "ishl"),
        ("syntax_unless", "br"),
        ("syntax_match_literal", "ieq"),
        ("syntax_match_guard", "igt"),
        ("syntax_match_or_pattern", "ieq"),
        ("syntax_match_wildcard", "br"),
        ("syntax_match_wildcard_guard", "ilt"),
        ("syntax_until", "br"),
        ("syntax_repeat", "ilt"),
        ("syntax_conditional_expression", "const.str"),
        ("if_elif_else", "const.str"),
        ("fn_return", "call @early"),
    ] {
        let module = common::source::translated(case)
            .unwrap_or_else(|diagnostics| panic!("{case}: {diagnostics:?}"));
        azro_ir::verify::verify_module(&module).unwrap_or_else(|report| panic!("{case}: {report}"));
        let text = azro_ir::printer::print_module(&module);
        assert!(
            text.contains(instruction),
            "{case} has no `{instruction}`:\n{text}"
        );
    }
}

/// `not x` is the negation of the truthiness of `x`: a comparison of the
/// condition with `false` (`beq`), never `bne`, which gives the condition
/// back. The first native run of `logic_and_or_not` printed `not true` as
/// `true` for that reason; the row is read here, where LLVM is not needed.
#[test]
fn not_is_a_comparison_of_the_condition_with_false() {
    for case in ["logic_and_or_not", "logic_values"] {
        let module = common::source::translated(case)
            .unwrap_or_else(|diagnostics| panic!("{case}: {diagnostics:?}"));
        let text = azro_ir::printer::print_module(&module);
        let rows: Vec<&str> = text.lines().map(str::trim).collect();
        let mut negations = 0;
        for pair in rows.windows(2) {
            let Some((_, operands)) = pair[1].split_once(" = beq ") else {
                continue;
            };
            negations += 1;
            let (_, rhs) = operands
                .split_once(", ")
                .expect("the two operands of the comparison");
            let rhs = rhs.split(' ').next().expect("the right operand");
            assert!(
                pair[0].starts_with(&format!("{rhs} = const.bool false")),
                "the comparison of `not` is with `false`, written before it:\n{text}"
            );
        }
        assert!(negations > 0, "{case} has no `beq`:\n{text}");
        assert!(!text.contains(" = bne "), "`not` is not `bne`:\n{text}");
    }
}

/// A program written for a rule, translated through the native entry.
fn program(
    source: &str,
) -> Result<azro_ir::Module, Vec<azro_verify_pipeline::TranslationDiagnostic>> {
    let ast = azro_parser::parse(source).expect("the program parses");
    azro_verify_pipeline::translate_module(&ast, "program", source)
}

/// The text of a program the native entry admits, verified by the Typed IR.
fn admitted(source: &str) -> String {
    let module = program(source).unwrap_or_else(|diagnostics| panic!("refused: {diagnostics:?}"));
    azro_ir::verify::verify_module(&module).unwrap_or_else(|report| panic!("{report}"));
    azro_ir::printer::print_module(&module)
}

/// The rules of slice R1c on the corpus: the true division of two ints is
/// `itrue_div`, and the smallest int divided by -1 is admitted.
#[test]
fn the_rules_of_slice_r1c_translate_and_verify() {
    for (case, instruction) in [
        ("int_true_division", "itrue_div"),
        ("int_min_true_div_by_minus_one", "itrue_div"),
        ("int_true_div_by_zero", "itrue_div"),
    ] {
        let module = common::source::translated(case)
            .unwrap_or_else(|diagnostics| panic!("{case}: {diagnostics:?}"));
        azro_ir::verify::verify_module(&module).unwrap_or_else(|report| panic!("{case}: {report}"));
        let text = azro_ir::printer::print_module(&module);
        assert!(
            text.contains(instruction),
            "{case} has no `{instruction}`:\n{text}"
        );
    }
}

/// `/` between two ints gives a `float`: five `itrue_div`, one per line, no
/// integer division and no float constant; the function has its `err` block.
#[test]
fn the_true_division_of_two_ints_is_one_itrue_div_per_line_and_a_float_result() {
    let text = admitted(&common::source::source_of("int_true_division"));
    assert_eq!(text.matches(" = itrue_div ").count(), 5, "{text}");
    assert!(
        !text.contains("ifloor_div") && !text.contains("const.float"),
        "{text}"
    );
    assert!(
        text.trim_end().ends_with("ret_err") || text.contains("ret_err"),
        "{text}"
    );
}

/// The augmented numeric operators of the case `syntax_augmented_assignment`,
/// on its first ten lines: `+=`, `-=` and `*=` on an `int`, `/=` whose new
/// value is a `float` and `%=` on that `float` (an `i2f` and an `fmod`).
#[test]
fn the_augmented_numeric_assignments_are_the_operations_of_their_operands() {
    let text = admitted("x = 1\nx += 2\n? x\nx -= 1\n? x\nx *= 6\n? x\nx /= 4\n? x\nx %= 2\n? x\n");
    for (row, count) in [
        (" = iadd ", 1),
        (" = isub ", 1),
        (" = imul ", 1),
        (" = itrue_div ", 1),
        (" = i2f ", 1),
        (" = fmod ", 1),
    ] {
        assert_eq!(text.matches(row).count(), count, "`{row}` in:\n{text}");
    }
}

/// `/` and `%` on a float and an int are `fdiv` and `fmod` on the `i2f` of
/// the int operand; `%` on two ints stays `imod`.
#[test]
fn the_division_and_the_modulo_on_floats_are_fdiv_and_fmod() {
    // A float literal is a value only after `?` in the native entry, so the
    // float here comes from the true division.
    let text = admitted("a = 10 / 4\n? a / 2\n? a % 2\n? 7 % 2\n");
    for (row, count) in [
        (" = fdiv ", 1),
        (" = fmod ", 1),
        (" = i2f ", 2),
        (" = imod ", 1),
    ] {
        assert_eq!(text.matches(row).count(), count, "`{row}` in:\n{text}");
    }
}

/// The concatenation of strings with `+=` translates (slice 3): each
/// operand is boxed to `dynamic`, then `dyn.binop AZOP_ADD` builds the two
/// boxes into a string on the managed heap; the result is a box the print
/// takes as it is; the module passes the verifier.
#[test]
fn the_concatenation_of_strings_with_an_augmented_assignment_translates() {
    let module = program("s = \"ab\"\ns += \"cd\"\n? s\n").expect("the concatenation translates");
    azro_ir::verify::verify_module(&module).expect("the module passes the verifier");
    let ops: Vec<&str> = module.functions[0].blocks[0]
        .instrs
        .iter()
        .map(|instruction| match &instruction.op {
            Op::DynBinop { .. } => "dyn.binop",
            Op::Box { .. } => "box",
            Op::Print { .. } => "print",
            Op::ConstStr(_) => "const.str",
            _ => "other",
        })
        .collect();
    assert_eq!(
        ops,
        ["const.str", "const.str", "box", "box", "dyn.binop", "print"]
    );
}

/// A string built at run time otherwise than by `+` translates since
/// AZ-0164: the repetition with `*`, an index and a slice (the interpolation
/// translates since AZ-0161; `interpolation.rs` of `azro-verify-pipeline`
/// binds it); each module passes the verifier.
#[test]
fn a_string_built_at_run_time_by_a_repetition_an_index_or_a_slice_translates() {
    for source in [
        "? \"ab\" * 3\n",
        "s = \"abc\"\n? s[0]\n",
        "s = \"abc\"\n? s[1:3]\n",
    ] {
        let module = program(source).unwrap_or_else(|diagnostics| {
            panic!("{source:?} is refused: {diagnostics:?}");
        });
        assert!(
            azro_ir::verify::verify_module(&module).is_ok(),
            "{source:?}: {:?}",
            azro_ir::verify::verify_module(&module)
        );
    }
}

/// The comparison of a built string translates (AZ-0140): the six operators
/// on two strings of which one is the result of a concatenation are the rows
/// `seq` to `sge` on the two boxes, the `str` operand boxed first, as the
/// concatenation boxes its operands; the result is a `bool` that a `print`
/// and a condition take as they take a comparison of two `str` values; the
/// module passes the verifier, whose row admits a box of a string on either
/// operand. Two static strings keep the rows on the two `str` values.
#[test]
fn the_comparison_of_a_built_string_translates_to_the_rows_on_two_boxes() {
    use std::collections::HashMap;

    let string_rows = [
        BinaryOp::SEq,
        BinaryOp::SNe,
        BinaryOp::SLt,
        BinaryOp::SLe,
        BinaryOp::SGt,
        BinaryOp::SGe,
    ];
    let source = "s = \"a\" + \"b\"\nt = \"a\" + \"bc\"\n\
                  ? s == \"ab\"\nif s != \"x\"\n    ? \"abc\" < s\n\
                  ? \"ab\" <= \"abc\"\n? s == t\n? s == s\n";
    let module = program(source).expect("the comparison translates");
    azro_ir::verify::verify_module(&module).expect("the module passes the verifier");
    let defs: HashMap<&str, &Op> = module.functions[0]
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .filter_map(|instruction| {
            instruction
                .result
                .as_ref()
                .map(|id| (id.as_str(), &instruction.op))
        })
        .collect();
    let mut comparisons: Vec<(&BinaryOp, &str, &str)> = Vec::new();
    let mut results: Vec<&str> = Vec::new();
    for instruction in module.functions[0]
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
    {
        if let Op::Binary { op, lhs, rhs } = &instruction.op
            && string_rows.contains(op)
        {
            comparisons.push((op, lhs.as_str(), rhs.as_str()));
            if let Some(id) = &instruction.result {
                results.push(id.as_str());
            }
        }
    }
    assert_eq!(
        comparisons.iter().map(|(op, _, _)| *op).collect::<Vec<_>>(),
        [
            &BinaryOp::SEq,
            &BinaryOp::SNe,
            &BinaryOp::SLt,
            &BinaryOp::SLe,
            &BinaryOp::SEq,
            &BinaryOp::SEq
        ]
    );
    // The box of a literal: `box` of a `const.str`, as the concatenation
    // boxes its operands.
    let is_boxed_literal = |id: &str| {
        matches!(
            defs.get(id),
            Some(Op::Box { operand }) if matches!(defs.get(operand.as_str()), Some(Op::ConstStr(_)))
        )
    };
    let is_built = |id: &str| {
        matches!(
            defs.get(id),
            Some(Op::DynBinop {
                op: azro_ir::OperatorCode::Add,
                ..
            })
        )
    };
    // The first three compare the built string with a literal, in both positions.
    for (op, lhs, rhs) in &comparisons[..3] {
        let (built, literal) = if is_built(lhs) {
            (lhs, rhs)
        } else {
            (rhs, lhs)
        };
        assert!(is_built(built), "{op} on {built}: not the built string");
        assert!(
            is_boxed_literal(literal),
            "{op} on {literal}: not a boxed literal"
        );
    }
    // Two built strings: two boxes, no literal between them.
    assert!(is_built(comparisons[4].1) && is_built(comparisons[4].2));
    assert!(is_built(comparisons[5].1) && comparisons[5].2 == comparisons[5].1);
    // Two static strings: the two `str` values, no box between them.
    let (_, lhs, rhs) = comparisons[3];
    assert!(matches!(defs.get(lhs), Some(Op::ConstStr(_))));
    assert!(matches!(defs.get(rhs), Some(Op::ConstStr(_))));
    // The row fixes the result type (`bool`; the instruction writes none):
    // the condition of the `if` is a result itself, and a `print` takes one
    // through its box.
    let condition_of_the_if = module.functions[0]
        .blocks
        .iter()
        .filter_map(|block| match &block.term {
            Terminator::Br { cond, .. } => Some(cond.as_str()),
            _ => None,
        })
        .any(|cond| results.contains(&cond));
    assert!(
        condition_of_the_if,
        "the `if` takes the result of a comparison"
    );
    let printed = module.functions[0]
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .any(|instruction| {
            matches!(&instruction.op, Op::Box { operand } if results.contains(&operand.as_str()))
        });
    assert!(
        printed,
        "a `print` takes the result of a comparison, through its box"
    );
}

/// The cases of the slice 4c (AZ-0099): the loop over a list and a list
/// across a function boundary translate from source and pass the verifier
/// of the Typed IR, without LLVM.
#[test]
fn the_cases_of_the_loop_over_a_list_and_of_the_boundary_translate_and_verify() {
    for case in [
        "for_list",
        "list_argument",
        "list_return",
        "list_return_chain",
        "list_return_owned",
        "list_return_received",
        "list_return_branch",
        "list_return_element",
        "list_return_loop",
        "list_return_error",
    ] {
        let module = source::translated(case)
            .unwrap_or_else(|diagnostics| panic!("{case}: {diagnostics:?}"));
        verify_module(&module).unwrap_or_else(|error| panic!("{case}: {error}"));
    }
    // The loop reads its count once and its element once.
    let module = source::translated("for_list").expect("for_list translates");
    let text = format!("{module:?}");
    assert!(text.contains("ListLen"), "for_list:\n{module:?}");
    assert_eq!(text.matches("ListGet").count(), 1, "for_list:\n{module:?}");
    assert_eq!(text.matches("Unbox").count(), 1, "for_list:\n{module:?}");
}
