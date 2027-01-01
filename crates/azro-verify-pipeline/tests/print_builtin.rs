//! The built-in `print` in the translation: `? expr` and a call of `print`
//! whose name no parameter, no local and no function of the file binds are
//! the print service of the ABI (`TYPE_MODEL.md`, T27 step 6), an instruction
//! of the Typed IR (`TYPED_IR.md`, 4.10). The value is boxed unless it is a
//! box already, `print` is emitted at the `?` (or `print`) token, and the
//! function receives the `err` block a raising instruction requires. The
//! verifier of the Typed IR accepts the module and keeps refusing `call
//! @print` as it refuses `call @undefined`: no function of the module has
//! that name.

use azro_ir::verify::VerifierError;
use azro_ir::{Function, Instruction, Module, Op, SourceLoc, Terminator, Type, ValueId};
use azro_verify_pipeline::lines::Lines;
use azro_verify_pipeline::translate::{Translated, check_signature, translate_function};
use azro_verify_pipeline::{Outside, verify_module};

/// Translates every function of `source`, as the pipeline does; the first
/// construct outside the fragment stops it.
fn translated(source: &str) -> Result<Vec<Translated>, Outside> {
    let module = azro_parser::parse(source).expect("the source parses");
    let lines = Lines::new(source);
    let defs = module.functions();
    let callees: Vec<(String, usize)> = defs
        .iter()
        .map(|function| (function.def.name.clone(), function.def.params.len()))
        .collect();
    let mut functions = Vec::new();
    for function in &defs {
        let params =
            check_signature(function.def, function.span).expect("the signature is in the fragment");
        functions.push(translate_function(
            function.def,
            function.span,
            params,
            &callees,
            &lines,
        )?);
    }
    Ok(functions)
}

/// The Typed IR of `source`, verified.
fn verified(source: &str) -> Result<(), VerifierError> {
    verified_without(source, &[])
}

/// The Typed IR of `source` without the functions whose name is in
/// `without`, verified: the module then declares no function of that name.
fn verified_without(source: &str, without: &[&str]) -> Result<(), VerifierError> {
    let functions = translated(source).expect("the source is in the fragment");
    let module = Module {
        classes: Vec::new(),
        name: "print_builtin".to_owned(),
        slots: Vec::new(),
        functions: functions
            .iter()
            .filter(|translated| !without.contains(&translated.function.name.as_str()))
            .map(|translated| translated.function.clone())
            .collect(),
    };
    azro_ir::verify::verify_module(&module)
}

/// The instructions of `function`, in the order of its blocks.
fn instructions(function: &Function) -> Vec<&Instruction> {
    function
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .collect()
}

/// `fn show() -> int:\n    <body>\n    return 1\n`.
fn show(body: &str) -> String {
    format!("fn show() -> int:\n    {body}\n    return 1\n")
}

/// The one function of `source`, in the fragment.
fn one(source: &str) -> Function {
    let functions = translated(source).expect("the source is in the fragment");
    assert_eq!(functions.len(), 1);
    functions.into_iter().next().expect("one function").function
}

/// The refusal of the translation of `source`.
fn outside(source: &str) -> Outside {
    let Err(outside) = translated(source) else {
        panic!("the source is in the fragment: {source}");
    };
    outside
}

#[test]
fn a_print_of_each_value_kind_of_the_slice_is_the_instruction_print() {
    for (statement, constant) in [
        ("? 1", Op::ConstInt(1)),
        ("? 2.5", Op::ConstFloat(2.5)),
        ("? true", Op::ConstBool(true)),
        ("? \"héllo\"", Op::ConstStr("héllo".to_owned())),
        ("? null", Op::ConstNone),
    ] {
        let function = one(&show(statement));
        let instrs = instructions(&function);
        assert_eq!(instrs.len(), 4, "{statement}: {instrs:#?}");
        // The constant, its box, the print, then the returned literal.
        assert_eq!(instrs[0].op, constant, "{statement}");
        let value = instrs[0]
            .result
            .clone()
            .expect("the constant defines a value");
        assert_eq!(
            instrs[1].op,
            Op::Box {
                operand: value.clone()
            },
            "{statement}"
        );
        assert_eq!(instrs[1].ty, Some(Type::Dynamic), "{statement}");
        let boxed = instrs[1].result.clone().expect("the box defines a value");
        assert_eq!(instrs[2].op, Op::Print { operand: boxed }, "{statement}");
        assert!(
            instrs[2].result.is_none(),
            "{statement}: print defines no value"
        );
        assert!(instrs[2].ty.is_none(), "{statement}: print writes no type");
        assert_eq!(instrs[3].op, Op::ConstInt(1), "{statement}");
        // The function has the `err` block its raising instruction requires.
        let err = function.blocks.last().expect("the err block");
        assert_eq!(err.label.as_str(), "err", "{statement}");
        assert_eq!(err.term, Terminator::RetErr, "{statement}");
        assert_eq!(verified(&show(statement)), Ok(()), "{statement}");
    }
}

#[test]
fn the_print_is_at_the_question_mark_and_the_box_at_the_expression() {
    // TYPED_IR.md, 4.13: the location of `print` is the `?` token, the one
    // of a `box` the expression whose value is boxed.
    let source = "fn show() -> int:\n    let x = 1\n    ? x + 1\n    return x\n";
    let function = one(source);
    let instrs = instructions(&function);
    let printed = instrs
        .iter()
        .find(|instr| matches!(instr.op, Op::Print { .. }))
        .expect("a print");
    assert_eq!(printed.loc, SourceLoc::new(3, 5));
    let Op::Print { operand } = &printed.op else {
        panic!("a print");
    };
    let box_ = instrs
        .iter()
        .find(|instr| instr.result.as_ref() == Some(operand))
        .expect("the box of the printed value");
    assert!(matches!(box_.op, Op::Box { .. }));
    assert_eq!(box_.loc, SourceLoc::new(3, 7));
    assert_eq!(verified(source), Ok(()));
}

#[test]
fn a_written_call_of_print_is_the_print_service_at_the_name() {
    // `print(expr)` and `? expr` give the same instructions.
    let question = one("fn show() -> int:\n    let x = 1\n    ? x + 1\n    return 1\n");
    let written = one("fn show() -> int:\n    let x = 1\n    print(x + 1)\n    return 1\n");
    let ops = |function: &Function| -> Vec<Op> {
        instructions(function)
            .into_iter()
            .map(|instr| instr.op.clone())
            .collect()
    };
    assert_eq!(ops(&written), ops(&question));
    let instrs = instructions(&written);
    let printed = instrs
        .iter()
        .find(|instr| matches!(instr.op, Op::Print { .. }))
        .expect("a print");
    // The call starts at the name `print`.
    assert_eq!(printed.loc, SourceLoc::new(3, 5));
    assert!(
        instrs
            .iter()
            .all(|instr| !matches!(instr.op, Op::Call { .. }))
    );
    assert_eq!(
        verified("fn show() -> int:\n    let x = 1\n    print(x + 1)\n    return 1\n"),
        Ok(())
    );
}

#[test]
fn a_value_which_is_a_box_already_is_printed_unboxed() {
    // The two arms of the `if` pass a `str` and an `int`: the merged value is
    // `dynamic`, a box (TYPE_MODEL section 12, step 8).
    let source = "fn show(a: int, b: int) -> int:\n    let s = \"héllo\"[1:3]\n    if a > b:\n        s = 1\n    ? s\n    return a\n";
    let function = one(source);
    let merged = function
        .blocks
        .iter()
        .find(|block| block.params.len() == 1)
        .expect("the block which merges the two arms");
    let param = &merged.params[0];
    assert_eq!(param.ty, Type::Dynamic);
    let instrs = instructions(&function);
    let printed = instrs
        .iter()
        .find(|instr| matches!(instr.op, Op::Print { .. }))
        .expect("a print");
    assert_eq!(
        printed.op,
        Op::Print {
            operand: param.name.clone()
        }
    );
    assert!(
        !instrs
            .iter()
            .any(|instr| matches!(&instr.op, Op::Box { operand } if operand == &param.name)),
        "the box is not boxed again"
    );
    assert_eq!(verified(source), Ok(()));
}

#[test]
fn the_value_of_a_call_of_print_is_none() {
    // PRN-1: `print(...)` returns the null value.
    let source = "fn show() -> int:\n    let x = print(1)\n    ? x\n    return 1\n";
    let functions = translated(source).expect("the source is in the fragment");
    assert_eq!(functions[0].locals.get("x"), Some(&Type::None));
    let instrs = instructions(&functions[0].function);
    let printed = instrs
        .iter()
        .position(|instr| matches!(instr.op, Op::Print { .. }))
        .expect("the print of the call");
    // The value of the call follows the print.
    assert!(
        matches!(instrs[printed + 1].op, Op::ConstNone),
        "{instrs:#?}"
    );
    assert!(
        instrs
            .iter()
            .all(|instr| !matches!(instr.op, Op::Call { .. })),
        "the print service is not a call"
    );
    assert_eq!(verified(source), Ok(()));
}

#[test]
fn a_print_whose_value_is_dropped_is_the_instruction_alone() {
    let function = one(&show("? 1"));
    assert_eq!(instructions(&function).len(), 4);
}

#[test]
fn a_call_of_print_the_instruction_cannot_hold_is_outside_the_fragment() {
    for (source, construct) in [
        (
            show("print()").as_str(),
            "a call of `print` with 0 arguments, where the Typed IR prints one value per instruction",
        ),
        (
            show("print(1, 2)").as_str(),
            "a call of `print` with 2 arguments, where the Typed IR prints one value per instruction",
        ),
        (
            show("print(1, end = \"\")").as_str(),
            "a call with keyword arguments",
        ),
        (
            "fn show(print: int) -> int:\n    print(1)\n    return 1\n",
            "a call of `print`, which is a local of the function",
        ),
        (
            "fn show() -> int:\n    let print = 1\n    print(1)\n    return 1\n",
            "a call of `print`, which is a local of the function",
        ),
    ] {
        assert_eq!(outside(source).construct, construct, "{source}");
    }
}

#[test]
fn a_literal_of_a_kind_the_fragment_lacks_stays_outside_it() {
    // Only the print service prints a float, a bool, a `str` literal or the
    // null value: elsewhere the fragment is the one it was.
    for (body, construct) in [
        ("let x = 2.5", "a float literal"),
        ("? 2.5 + 1", "a float literal"),
        ("let x = true", "a boolean literal"),
        ("let x = \"héllo\"", "a string"),
        ("let x = null", "the value `null`"),
    ] {
        assert_eq!(outside(&show(body)).construct, construct, "{body}");
    }
}

#[test]
fn a_function_of_the_file_named_print_is_called_as_a_function() {
    // A call that an `fn print` definition precedes is a call of that
    // function (T27 step 6): the arity is checked, and the instruction is
    // never the print service.
    let source = "fn print(x: int) -> int:\n    return x\n\nfn show(a: int) -> int:\n    let y = print(a)\n    return y\n";
    let functions = translated(source).expect("the source is in the fragment");
    assert_eq!(functions.len(), 2);
    let calls: Vec<&Instruction> = instructions(&functions[1].function)
        .into_iter()
        .filter(|instr| matches!(instr.op, Op::Call { .. }))
        .collect();
    assert_eq!(calls.len(), 1, "one call");
    assert!(matches!(&calls[0].op, Op::Call { callee, .. } if callee.as_str() == "print"));
    assert!(
        !instructions(&functions[1].function)
            .iter()
            .any(|instr| matches!(instr.op, Op::Print { .. }))
    );
    assert_eq!(
        outside("fn print(x: int) -> int:\n    return x\n\nfn show(a: int) -> int:\n    return print(a, a)\n")
            .construct,
        "a call of `print` with 2 arguments, which takes 1"
    );
    // The verifier checks the call against the signature of `@print`.
    assert_eq!(
        verified_without(
            "fn print(x: int) -> int:\n    return x\n\nfn show(a: int) -> int:\n    let y = print(\"héllo\"[1:3])\n    return 1\n",
            &[]
        ),
        Err(VerifierError {
            id: "V2",
            name: "operand types",
            message: "call needs int for argument 1 and got str".to_owned(),
            position: "@show/entry/1".to_owned(),
        })
    );
}

#[test]
fn call_at_print_and_call_at_undefined_are_refused_as_unresolved() {
    // The frontend emits `call @print` only for a function of the file named
    // `print`. A module which does not declare it refuses the call like the
    // call of any name which is not a function of the module.
    let call = "fn print(x: int) -> int:\n    return x\n\nfn show(a: int) -> int:\n    let y = print(a)\n    return 1\n";
    assert_eq!(
        verified_without(call, &["print"]),
        Err(VerifierError {
            id: "V2",
            name: "operand types",
            message: "call names @print, which is not a function of the module".to_owned(),
            position: "@show/entry/0".to_owned(),
        })
    );
    assert_eq!(
        verified("fn show(a: int) -> int:\n    let y = undefined(a)\n    return 1\n"),
        Err(VerifierError {
            id: "V2",
            name: "operand types",
            message: "call names @undefined, which is not a function of the module".to_owned(),
            position: "@show/entry/0".to_owned(),
        })
    );
}

#[test]
fn a_return_of_the_null_value_follows_the_result_of_the_function() {
    // Only the null value is returned: the function is `none`, and a block
    // which returns it ends with `ret` alone (V7).
    let source = "fn show(a: int):\n    if a > 0:\n        return print(a)\n    return\n";
    let functions = translated(source).expect("the source is in the fragment");
    assert_eq!(functions[0].function.result, Type::None);
    let returns: Vec<Option<&ValueId>> = functions[0]
        .function
        .blocks
        .iter()
        .filter_map(|block| match &block.term {
            Terminator::Ret { value, .. } => Some(value.as_ref()),
            _ => None,
        })
        .collect();
    assert_eq!(returns.len(), 2, "the two arms of the `if` return");
    assert!(
        returns.iter().all(Option::is_none),
        "each `ret` stands alone"
    );
    assert_eq!(verified(source), Ok(()));

    // The null value on one path and an integer on the other: `dynamic`, and
    // the null value is the one the block returns.
    let mixed = "fn show(a: int):\n    if a > 0:\n        return print(a)\n    return 1\n";
    let functions = translated(mixed).expect("the source is in the fragment");
    assert_eq!(functions[0].function.result, Type::Dynamic);
    assert_eq!(verified(mixed), Ok(()));
}

#[test]
fn a_verified_file_which_prints_is_permitted() {
    let source = "@verify all\n\nfn inc(x: int) -> int:\n    requires x < 1000\n    ensures result == x + 1\n    ? x\n    x + 1\n";
    let module = azro_parser::parse(source).expect("the source parses");
    let report = verify_module(&module, &azro_analysis::edition::Edition::default(), source);
    assert!(report.is_verified());
    assert!(report.diagnostics.is_empty(), "{:?}", report.diagnostics);
    assert!(
        report
            .verdict
            .as_ref()
            .is_some_and(|verdict| verdict.is_pass())
    );
    assert!(
        report.artifact_permitted,
        "{}",
        report.describe().join("\n")
    );
}
