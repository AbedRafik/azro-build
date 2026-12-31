//! The fold of a slice of a `str` literal with literal bounds by the
//! frontend: one `const.str` of the Typed IR holding the bytes of the
//! result, with the semantics of the interpreter (the unit is the Unicode
//! scalar value; no bound raises; a step of 0 raises, and is not folded).
//! A bound or a step that is not a literal, and a slice of anything else,
//! stay outside the fragment and are refused as before.

use azro_analysis::edition::Edition;
use azro_analysis::vocabulary::{Outcome, Property};
use azro_ast::{Expr, ExprKind, StmtKind};
use azro_ir::{Function, Instruction, Module, Op, Terminator};
use azro_verify_pipeline::lines::Lines;
use azro_verify_pipeline::translate::{check_signature, translate_function};
use azro_verify_pipeline::{FileReport, Outside, verify_module};

/// The Typed IR of the one function of `source`, as the frontend translates
/// it. A function in the fragment is returned only when the module which
/// holds it passes the verifier of the Typed IR (`azro-ir`, section 7).
fn translated(source: &str) -> Result<Function, Outside> {
    let module = azro_parser::parse(source).expect("the source parses");
    let function = &module.functions()[0];
    let lines = Lines::new(source);
    let params =
        check_signature(function.def, function.span).expect("the signature is in the fragment");
    let translated = translate_function(function.def, function.span, params, &[], &lines)
        .map(|translated| translated.function);
    if let Ok(function) = &translated {
        let module = Module {
            classes: Vec::new(),
            name: "fold_str_slice".to_owned(),
            slots: Vec::new(),
            functions: vec![function.clone()],
        };
        azro_ir::verify::verify_module(&module)
            .expect("the module passes the verifier of the Typed IR");
    }
    translated
}

/// The instructions of `function`, in the order of its blocks.
fn instructions(function: &Function) -> Vec<&Instruction> {
    function
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .collect()
}

/// The Typed IR of `fn show():\n    return <expr>\n`: it must hold exactly
/// one instruction, the `const.str` of the folded slice, whose text is
/// returned.
fn folded(expr: &str) -> String {
    let function =
        translated(&format!("fn show():\n    return {expr}\n")).expect("the slice is folded");
    let instrs = instructions(&function);
    assert_eq!(
        instrs.len(),
        1,
        "one instruction and nothing else: {instrs:#?}"
    );
    let Op::ConstStr(text) = &instrs[0].op else {
        panic!("the instruction is a `const.str`, not {:?}", instrs[0].op);
    };
    text.clone()
}

/// `fn f(x: int) -> int:\n    return <expr>\n`: `x` is a name a bound can
/// name.
fn with_parameter(expr: &str) -> String {
    format!("fn f(x: int) -> int:\n    return {expr}\n")
}

/// The refusal of the slice of `source`, whose one function returns a slice:
/// the name of the construct and the span of the slice expression itself.
fn refusal(source: &str) -> Outside {
    let module = azro_parser::parse(source).expect("the source parses");
    let function = &module.functions()[0];
    let lines = Lines::new(source);
    let params =
        check_signature(function.def, function.span).expect("the signature is in the fragment");
    let outside = match translate_function(function.def, function.span, params, &[], &lines) {
        Ok(_) => panic!("the slice is outside the fragment: {source}"),
        Err(outside) => outside,
    };
    let Some(stmt) = function.def.body.first() else {
        panic!("the body of the function is one `return`: {source}");
    };
    let StmtKind::Return(Some(Expr {
        node: ExprKind::Slice { .. },
        span,
    })) = &stmt.node
    else {
        panic!("the function returns a slice: {source}");
    };
    assert_eq!(
        outside.span, *span,
        "the refusal names the slice itself: {source}"
    );
    outside
}

fn pipe_report(source: &str) -> FileReport {
    let module = azro_parser::parse(source).expect("the source parses");
    verify_module(&module, &Edition::default(), source)
}

fn pipe_lines(report: &FileReport) -> String {
    report.describe().join("\n")
}

#[test]
fn a_slice_of_a_str_literal_is_one_const_str() {
    // The principal outcome: `"héllo"[1:3]` costs one `const.str`, which is
    // the value the function returns.
    let function =
        translated("fn show():\n    return \"héllo\"[1:3]\n").expect("the slice is folded");
    let instrs = instructions(&function);
    assert_eq!(
        instrs.len(),
        1,
        "one instruction and nothing else: {instrs:#?}"
    );
    assert_eq!(instrs[0].op, Op::ConstStr("él".to_owned()));
    let returned: Vec<_> = function
        .blocks
        .iter()
        .filter_map(|block| match &block.term {
            Terminator::Ret { value, .. } => value.as_ref(),
            _ => None,
        })
        .collect();
    assert_eq!(returned.len(), 1, "one block returns a value");
    assert_eq!(
        returned[0],
        instrs[0]
            .result
            .as_ref()
            .expect("the `const.str` has a result")
    );
}

#[test]
fn the_bounds_leave_no_instruction_behind() {
    // A `let` of the slice: the bounds cost no instruction.
    let function = translated("fn f() -> int:\n    let s = \"héllo\"[1:3]\n    1\n")
        .expect("the slice is folded");
    let ops: Vec<Op> = instructions(&function)
        .into_iter()
        .map(|instr| instr.op.clone())
        .collect();
    assert_eq!(ops, vec![Op::ConstStr("él".to_owned()), Op::ConstInt(1)]);
}

#[test]
fn the_forms_of_the_syntax_are_folded() {
    // `[a:b]`, `[a:]`, `[:b]`, `[:]`, then `[a:b:c]`, `[::c]` and `[::-1]`.
    let cases = [
        ("\"héllo\"[1:3]", "él"),
        ("\"héllo\"[1:]", "éllo"),
        ("\"héllo\"[:3]", "hél"),
        ("\"héllo\"[:]", "héllo"),
        ("\"héllo\"[0:5:3]", "hl"),
        ("\"héllo\"[::2]", "hlo"),
        ("\"héllo\"[::-2]", "olh"),
        ("\"héllo\"[::-1]", "olléh"),
    ];
    for (expr, expected) in cases {
        assert_eq!(folded(expr), expected, "{expr}");
    }
}

#[test]
fn the_bounds_at_the_ends_and_past_them_follow_the_interpreter() {
    let cases = [
        // The whole string, by a bound at either end.
        ("\"héllo\"[0:5]", "héllo"),
        ("\"héllo\"[-5:]", "héllo"),
        ("\"héllo\"[:5]", "héllo"),
        // One scalar value, by either end.
        ("\"héllo\"[4:]", "o"),
        ("\"héllo\"[:-1]", "héll"),
        // A bound at or past the end.
        ("\"héllo\"[5:]", ""),
        ("\"héllo\"[10:20]", ""),
        ("\"héllo\"[-100:100]", "héllo"),
        ("\"héllo\"[-100:-90]", ""),
        ("\"héllo\"[:-100]", ""),
        // A negative step.
        ("\"héllo\"[4:1:-1]", "oll"),
        ("\"héllo\"[5:0:-1]", "ollé"),
        ("\"héllo\"[100::-1]", "olléh"),
        ("\"héllo\"[-100::-1]", ""),
        ("\"héllo\"[-1:-2:-1]", "o"),
    ];
    for (expr, expected) in cases {
        assert_eq!(folded(expr), expected, "{expr}");
    }
}

#[test]
fn an_empty_result_is_folded_to_the_empty_str() {
    // An empty run raises nothing: it is the answer of the interpreter.
    let cases = [
        "\"héllo\"[3:1]",
        "\"héllo\"[1:3:-1]",
        "\"\"[1:]",
        "\"\"[::-1]",
        "\"\"[:]",
        "\"\"[0:0]",
    ];
    for expr in cases {
        assert_eq!(folded(expr), "", "{expr}");
    }
}

#[test]
fn the_unit_is_the_unicode_scalar_value() {
    let cases = [
        // A scalar value of two bytes is one index.
        ("\"héllo\"[1:3]", "él"),
        ("\"héllo\"[::-1]", "olléh"),
        // A scalar value of four bytes is one index.
        ("\"a😀b\"[1:2]", "😀"),
        ("\"a😀b\"[0:2]", "a😀"),
        ("\"😀😀\"[1:]", "😀"),
        ("\"a😀b\"[::-1]", "b😀a"),
        // Two scalar values (an `e` and a combining accent) are two indices:
        // the result keeps them as they are, never recomposed.
        ("\"e\u{301}x\"[0:2]", "e\u{301}"),
        ("\"e\u{301}x\"[1:]", "\u{301}x"),
    ];
    for (expr, expected) in cases {
        assert_eq!(folded(expr), expected, "{expr}");
    }
}

#[test]
fn the_walk_stops_when_the_next_index_overflows() {
    // `1 + step` does not fit in the 64-bit signed integer: the walk gives
    // the index 1 and stops, as `do_slice` does.
    assert_eq!(folded("\"héllo\"[1:3:9223372036854775807]"), "é");
    // `-2 + 5 = 3`: one index, then `3 + step` does not fit.
    assert_eq!(folded("\"héllo\"[-2::9223372036854775807]"), "l");
}

#[test]
fn a_non_literal_bound_or_step_is_refused_as_before() {
    for expr in [
        "\"héllo\"[x:3]",
        "\"héllo\"[1:x]",
        "\"héllo\"[x:y]",
        "\"héllo\"[::x]",
        "\"héllo\"[1 + 1:3]",
        "\"héllo\"[x * 2:]",
    ] {
        assert_eq!(
            refusal(&with_parameter(expr)).construct,
            "a slice",
            "{expr}"
        );
    }
    // A boolean or a float is not an integer literal.
    for expr in ["\"héllo\"[true:2]", "\"héllo\"[1.0:2]"] {
        assert_eq!(
            refusal(&with_parameter(expr)).construct,
            "a slice",
            "{expr}"
        );
    }

    // Through the pipeline: one translation diagnostic names the construct
    // at the slice, and the file permits no artifact.
    let report = pipe_report(&format!(
        "@verify all\n\n{}",
        with_parameter("\"héllo\"[x:3]")
    ));
    assert!(report.is_verified());
    assert_eq!(report.diagnostics.len(), 1, "{}", pipe_lines(&report));
    assert_eq!(report.diagnostics[0].function, "f");
    assert_eq!(report.diagnostics[0].message, "a slice");
    assert_eq!(report.diagnostics[0].line, 4);
    assert_eq!(report.diagnostics[0].column, 12);
    assert!(!report.artifact_permitted);
    assert!(
        report
            .describe()
            .iter()
            .any(|line| line.contains("UNKNOWN (a slice)")),
        "{}",
        pipe_lines(&report)
    );
}

#[test]
fn a_step_of_zero_is_not_folded_and_keeps_the_refusal() {
    // The interpreter raises `value error: slice step cannot be zero`: the
    // slice cannot be replaced by a constant.
    for expr in [
        "\"héllo\"[::0]",
        "\"héllo\"[1:3:0]",
        "\"héllo\"[::-0]",
        "\"\"[::0]",
    ] {
        assert_eq!(
            refusal(&with_parameter(expr)).construct,
            "a slice",
            "{expr}"
        );
    }
}

#[test]
fn a_slice_of_anything_else_than_a_str_literal_is_refused_as_before() {
    for expr in ["x[1:2]", "[1, 2][0:1]", "5[0:1]", "(\"a\" + \"b\")[0:1]"] {
        assert_eq!(
            refusal(&with_parameter(expr)).construct,
            "a slice",
            "{expr}"
        );
    }
}

#[test]
fn a_folded_slice_leaves_the_file_in_the_fragment() {
    let report = pipe_report("@verify all\n\nfn show():\n    return \"héllo\"[1:3]\n");
    assert!(report.is_verified());
    assert!(report.diagnostics.is_empty(), "{}", pipe_lines(&report));
    assert!(report.artifact_permitted, "{}", pipe_lines(&report));
}

/// No finding of the `contracts` property of `@function` at `line` is
/// PROVEN, and the clause has a finding.
fn assert_never_proven(report: &FileReport, function: &str, line: u32) {
    let findings: Vec<_> = report
        .findings()
        .iter()
        .filter(|finding| {
            finding.function == format!("@{function}")
                && finding.property == Property::Contracts
                && finding.position.is_some_and(|loc| loc.line == line)
        })
        .collect();
    assert!(
        !findings.is_empty(),
        "the clause has a finding: {}",
        pipe_lines(report)
    );
    assert!(
        findings
            .iter()
            .all(|finding| !matches!(finding.outcome, Outcome::Proven { .. })),
        "{}",
        pipe_lines(report)
    );
}

#[test]
fn an_obligation_that_reads_the_str_value_is_never_proved() {
    // The value the function returns is the `const.str` "lo": `result == 1`
    // is false at run time, and the clause is never proved.
    let tail = pipe_report(
        "@verify contracts\n\nfn tail() -> int:\n    ensures result == 1\n    \"héllo\"[-2:]\n",
    );
    assert!(tail.diagnostics.is_empty(), "{}", pipe_lines(&tail));
    assert!(!tail.artifact_permitted, "{}", pipe_lines(&tail));
    assert_never_proven(&tail, "tail", 4);

    // A parameter assigned the `const.str` names it at the exit (D0024).
    let assigned = pipe_report(
        "@verify contracts\n\nfn f(x: int) -> int:\n    ensures x == 1\n    x = \"héllo\"[-2:]\n    1\n",
    );
    assert!(assigned.diagnostics.is_empty(), "{}", pipe_lines(&assigned));
    assert!(!assigned.artifact_permitted, "{}", pipe_lines(&assigned));
    assert_never_proven(&assigned, "f", 4);
}
