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
    let source = "fn f(n)\n    for x in [1]\n        ? x\n\n? f(1)\n";
    let module = azro_parser::parse(source).expect("parses");
    let diagnostics =
        azro_verify_pipeline::translate_module(&module, "stub", source).expect_err("refused");
    let first = diagnostics
        .iter()
        .find(|diagnostic| diagnostic.function == "f")
        .expect("the diagnostic of `f`");
    assert_eq!(first.line, 2);
    assert!(first.message.contains("`for` loop"), "{first:?}");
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

/// The concatenation of strings with `+=` is refused by name: the reason the
/// case `syntax_augmented_assignment` stays out of the accepted cases.
#[test]
fn the_concatenation_of_strings_is_refused_by_name() {
    let diagnostics =
        program("s = \"ab\"\ns += \"cd\"\n? s\n").expect_err("the concatenation is refused");
    assert!(
        diagnostics[0].message.contains("concatenation of strings"),
        "{diagnostics:?}"
    );
    assert_eq!(diagnostics[0].line, 2, "{diagnostics:?}");
}

/// The rules of slice R1d on the corpus: the seven cases refused for their
/// floats translate, the verifier admits each module, and the Typed IR holds
/// an instruction of the rule (`const.float` for a literal value, `fadd`,
/// `fdiv`, `fmul`, `feq`, `fne`, and `fpow` for the negative exponent of
/// `syntax_power`).
#[test]
fn the_rules_of_slice_r1d_translate_and_verify() {
    for (case, instruction) in [
        ("float_literals", " = const.float "),
        ("float_arithmetic", " = fadd "),
        ("float_div_by_zero", " = fdiv "),
        ("float_infinity", " = fmul "),
        ("float_int_comparisons", " = feq "),
        ("float_nan_comparisons", " = fne "),
        ("syntax_power", " = fpow "),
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

/// A float literal is a value: bound, it is one `const.float` that the print
/// of the name reuses; the unary `-` of a float literal folds to its
/// constant, as the one of an int literal does, and the unary `-` of a
/// float value is `fneg`.
#[test]
fn a_float_literal_is_a_value_and_the_unary_minus_of_a_float_is_fneg() {
    let text = admitted("x = 2.5\n? -2.5\n? x\n");
    assert_eq!(text.matches(" = const.float 2.5").count(), 1, "{text}");
    assert_eq!(text.matches(" = const.float -2.5").count(), 1, "{text}");
    assert!(!text.contains("fneg") && !text.contains("ineg"), "{text}");
    let text = admitted("x = 10 / 4\n? -x\n");
    assert_eq!(text.matches(" = fneg ").count(), 1, "{text}");
    assert!(!text.contains("ineg"), "{text}");
}

/// `+`, `-`, `*` and `//` on a float and an int are `fadd`, `fsub`, `fmul`
/// and `ffloor_div` on the `i2f` of the int operand; no integer operation
/// and no float constant is emitted for them.
#[test]
fn the_float_arithmetic_converts_an_int_operand() {
    let text = admitted("a = 10 / 4\n? a + 1\n? 2 - a\n? a * 2\n? a // 2\n? 3 // a\n? 7 // 2\n");
    for (row, count) in [
        (" = fadd ", 1),
        (" = fsub ", 1),
        (" = fmul ", 1),
        (" = ffloor_div ", 2),
        (" = i2f ", 5),
        (" = ifloor_div ", 1),
    ] {
        assert_eq!(text.matches(row).count(), count, "`{row}` in:\n{text}");
    }
    assert!(
        !text.contains(" = iadd ") && !text.contains(" = isub ") && !text.contains(" = imul "),
        "{text}"
    );
}

/// The six comparisons on a float and an int are `feq`, `fne`, `flt`, `fle`,
/// `fgt` and `fge` on the `i2f` of the int operand; on two ints they stay
/// the integer comparisons.
#[test]
fn the_comparisons_with_a_float_convert_the_int_operand() {
    let text = admitted(
        "a = 10 / 4\n? a == 2.5\n? a != 1\n? a < 3\n? 3 <= a\n? a > 1\n? 1 >= a\n? 1 == 1\n",
    );
    for (row, count) in [
        (" = feq ", 1),
        (" = fne ", 1),
        (" = flt ", 1),
        (" = fle ", 1),
        (" = fgt ", 1),
        (" = fge ", 1),
        (" = i2f ", 5),
        (" = ieq ", 1),
    ] {
        assert_eq!(text.matches(row).count(), count, "`{row}` in:\n{text}");
    }
}

/// `a ** 10` on an int that is not a constant (a parameter) is `ipow -> int`
/// on the `const.int` exponent; `2 ** -1` is an `fpow` on the converted
/// operands; `2 ** 10`, `2 ** 3 ** 2` and the `2 ** 2` of `-2 ** 2` fold to
/// their `const.int`, the wrapping power of the interpreter.
#[test]
fn the_power_of_two_ints_is_an_int_or_a_float_by_its_exponent() {
    let text = admitted("fn f(a)\n    return a ** 10\n? f(2)\n");
    assert_eq!(text.matches(" = ipow ").count(), 1, "{text}");
    let power = text
        .lines()
        .find(|line| line.contains(" = ipow "))
        .expect("the power");
    assert!(power.contains("-> int"), "{power}");
    let exponent = power
        .rsplit_once(" = ipow ")
        .and_then(|(_, operands)| operands.split_once(','))
        .and_then(|(_, exponent)| exponent.trim().split(' ').next())
        .expect("the exponent operand")
        .to_owned();
    assert!(
        text.contains(&format!("  {exponent} = const.int 10 ")),
        "the exponent is the constant 10: {power}\n{text}"
    );
    let text = admitted("? 2 ** -1\n");
    assert_eq!(text.matches(" = fpow ").count(), 1, "{text}");
    assert_eq!(text.matches(" = i2f ").count(), 2, "{text}");
    let text = admitted("? 2 ** 10\n? 2 ** 3 ** 2\n? -2 ** 2\n");
    assert!(text.contains(" = const.int 1024 "), "{text}");
    assert!(text.contains(" = const.int 512 "), "{text}");
    assert!(text.contains(" = const.int 4 "), "{text}");
    assert!(!text.contains(" = ipow "), "{text}");
}

/// Two ints whose exponent is not a constant have a result that is an `int`
/// or a `float` at run time: refused by name.
#[test]
fn the_power_of_two_ints_whose_exponent_is_not_a_constant_is_refused_by_name() {
    // Two parameters are not constants; two names bound to int literals
    // are, and fold.
    let diagnostics = program("fn f(a, b)\n    return a ** b\n? f(2, 3)\n").expect_err("refused");
    assert!(
        diagnostics[0]
            .message
            .contains("whose exponent is not a constant"),
        "{diagnostics:?}"
    );
    assert_eq!(diagnostics[0].line, 2, "{diagnostics:?}");
    assert_eq!(diagnostics[0].function, "f", "{diagnostics:?}");
    let text = admitted("a = 2\nb = 3\n? a ** b\n");
    assert!(text.contains(" = const.int 8 "), "{text}");
}

/// `float(x)` is the `i2f` of an int value, the value itself for a float, and
/// the `const.float` of the number a string literal names.
#[test]
fn the_conversion_float_is_i2f_or_the_constant_of_a_string_literal() {
    let text = admitted("? float(3)\n? float(\"nan\")\n? float(\"1.5\")\n? float(1 / 2)\n");
    assert_eq!(text.matches(" = i2f ").count(), 1, "{text}");
    assert!(text.contains(" = const.float nan "), "{text}");
    assert!(text.contains(" = const.float 1.5 "), "{text}");
    assert_eq!(text.matches(" = const.float ").count(), 2, "{text}");
    assert_eq!(text.matches(" = itrue_div ").count(), 1, "{text}");
}

/// The conversions the native entry does not translate are refused by name:
/// a string literal that names no number, a call without an argument or with
/// several, `int(x)`, the truthiness of a float and a bitwise operator on a
/// float.
#[test]
fn the_conversions_and_the_float_operations_outside_the_slice_are_refused_by_name() {
    for (source, construct) in [
        ("? float(\"abc\")\n", "which names no number"),
        ("? float()\n", "with 0 arguments"),
        ("? float(1, 2)\n", "with 2 arguments"),
        ("a = 10 / 4\n? int(a)\n", "a call of `int`"),
        ("a = 10 / 4\n? not a\n", "a condition that is a `float`"),
        ("a = 10 / 4\n? a & 1\n", "on a `float`"),
        ("a = 10 / 4\n? float(true)\n", "of a `bool`"),
    ] {
        let diagnostics = program(source).expect_err("refused");
        assert!(
            diagnostics[0].message.contains(construct),
            "{source:?}: {:?} does not name {construct:?}",
            diagnostics[0].message
        );
    }
}

/// The augmented assignments on a float are the operations of their
/// operands: `+=`, `-=` and `*=` on a float are `fadd`, `fsub` and `fmul`.
#[test]
fn the_augmented_assignments_on_a_float_are_the_operations_of_their_operands() {
    let text = admitted("x = 10 / 4\nx += 1\n? x\nx -= 0.5\n? x\nx *= 2\n? x\n");
    for (row, count) in [(" = fadd ", 1), (" = fsub ", 1), (" = fmul ", 1)] {
        assert_eq!(text.matches(row).count(), count, "`{row}` in:\n{text}");
    }
}

/// The rules of slice R1e on the corpus: `string_comparisons` translates,
/// the verifier admits the module, and the Typed IR holds the six rows.
#[test]
fn the_rules_of_slice_r1e_translate_and_verify() {
    let module = common::source::translated("string_comparisons")
        .unwrap_or_else(|diagnostics| panic!("string_comparisons: {diagnostics:?}"));
    azro_ir::verify::verify_module(&module)
        .unwrap_or_else(|report| panic!("string_comparisons: {report}"));
    let text = azro_ir::printer::print_module(&module);
    for (row, count) in [
        (" = seq ", 2),
        (" = sne ", 1),
        (" = slt ", 3),
        (" = sle ", 1),
        (" = sgt ", 1),
        (" = sge ", 1),
    ] {
        assert_eq!(text.matches(row).count(), count, "`{row}` in:\n{text}");
    }
}

/// `== != < <= > >=` on two `str` operands are `seq sne slt sle sgt sge`:
/// two literals, two bindings, a literal and a binding; the result is a
/// `bool` the print boxes. Nothing is converted: a comparison of a `str`
/// with an `int` is refused by name, on either side, and so are `in`, `is`.
#[test]
fn the_comparisons_of_two_str_values_are_the_six_rows() {
    let text = admitted(
        "? \"ab\" == \"cd\"\n? \"ab\" != \"cd\"\n? \"ab\" < \"cd\"\n? \"ab\" <= \"cd\"\n\
         ? \"ab\" > \"cd\"\n? \"ab\" >= \"cd\"\n",
    );
    for (row, count) in [
        (" = seq ", 1),
        (" = sne ", 1),
        (" = slt ", 1),
        (" = sle ", 1),
        (" = sgt ", 1),
        (" = sge ", 1),
    ] {
        assert_eq!(text.matches(row).count(), count, "`{row}` in:\n{text}");
    }
    assert!(
        !text.contains("ieq") && !text.contains("feq") && !text.contains("i2f"),
        "{text}"
    );
    let text = admitted("a = \"ab\"\nb = \"cd\"\n? a == b\n? a == \"ab\"\n");
    assert_eq!(text.matches(" = seq ").count(), 2, "{text}");
    assert_eq!(text.matches(" = const.str ").count(), 3, "{text}");
    for (source, construct) in [
        ("? \"a\" == 1\n", "the operator `==` on a `str`"),
        ("? 1 == \"a\"\n", "the operator `==` on a `str`"),
        ("? 1 <= \"a\"\n", "the operator `<=` on a `str`"),
        ("? \"a\" != 2.5\n", "the operator `!=` on a `str`"),
        ("? \"a\" < true\n", "the operator `<` on a `str`"),
        ("? \"a\" in \"abc\"\n", "the operator `in`"),
    ] {
        let diagnostics = program(source).expect_err("refused");
        assert!(
            diagnostics[0].message.contains(construct),
            "{source:?}: {:?} does not name {construct:?}",
            diagnostics[0].message
        );
    }
}

/// The bound value, the block parameter a branch chooses and the returned
/// value are compared as `str` operands: `b3(%v: str)` and `call -> str`
/// feed `seq`; the three literals of the conditional are one block parameter.
#[test]
fn the_bound_the_chosen_and_the_returned_str_compare() {
    let text = admitted("a = \"ab\"\nd = \"ab\" if 1 == 1 else \"x\"\n? d == a\n");
    assert!(text.contains(": str)"), "{text}");
    assert_eq!(text.matches(" = seq ").count(), 1, "{text}");
    let text = admitted(
        "fn pick(n)\n    if n\n        return \"zed\"\n    return \"abc\"\n? pick(0) < pick(1)\n",
    );
    assert!(text.contains("call @pick(%k1) -> str"), "{text}");
    assert_eq!(text.matches(" = slt ").count(), 1, "{text}");
    assert!(text.contains("fn @pick(%n.p: int) -> str {"), "{text}");
}

/// A string built at run time is refused by name, with the heap as the
/// reason: the concatenation with `+` and with `+=`, the repetition with
/// `*`, the interpolation, an index and a slice; the cases that build one
/// are refused with the construct of the first one.
#[test]
fn a_string_built_at_run_time_is_refused_by_name() {
    let diagnostics = program("s = \"ab\"\n? s + \"cd\"\n").expect_err("refused");
    assert!(
        diagnostics[0].message.contains("concatenation of strings")
            && diagnostics[0].message.contains("no heap"),
        "{diagnostics:?}"
    );
    for (source, construct) in [
        ("s = \"ab\"\ns += \"cd\"\n", "concatenation of strings"),
        ("? \"ab\" * 3\n", "the operator `*` on a `str`"),
        ("name = \"x\"\n? $\"a $name\"\n", "an interpolated string"),
        ("s = \"abc\"\n? s[0]\n", "an index"),
        ("s = \"abc\"\n? s[1:3]\n", "a slice"),
    ] {
        let diagnostics = program(source).expect_err("refused");
        assert!(
            diagnostics[0].message.contains(construct),
            "{source:?}: {:?} does not name {construct:?}",
            diagnostics[0].message
        );
    }
}
