//! The types the Typed IR of the frontend carries where a value of `str`
//! goes, and the verdict of the verifier of the Typed IR (`azro-ir`,
//! section 7) on the modules the frontend builds. The result of a function
//! is `str` when every one of its returns is a folded slice of a `str`
//! literal, `dynamic` when a `str` and an `int` (or a call) are returned;
//! a local which holds a `const.str` is `str`; the parameter of the block
//! where an `if` merges its arms has the type of its two values. A function
//! whose result is a value returns `none` on a path that ends without a
//! value, as the interpreter does (`call_function`, interp:2335).
//!
//! `? s` and a call of `print` are the print service of the ABI, an
//! instruction of the Typed IR: the `str` is boxed, then printed, and the
//! module passes the verifier (`print_builtin.rs` holds the instruction).
//! As the last statement of a body, `? s` is the implicit return of
//! `print(s)`, whose value is `none`.

use azro_ir::verify::VerifierError;
use azro_ir::{Function, Instruction, Module, Op, Terminator, Type, ValueId};
use azro_verify_pipeline::lines::Lines;
use azro_verify_pipeline::translate::{Translated, check_signature, translate_function};

/// Translates every function of `source`, as the pipeline does.
fn translated(source: &str) -> Vec<Translated> {
    let module = azro_parser::parse(source).expect("the source parses");
    let lines = Lines::new(source);
    let defs = module.functions();
    let callees: Vec<(String, usize)> = defs
        .iter()
        .map(|function| (function.def.name.clone(), function.def.params.len()))
        .collect();
    defs.iter()
        .map(|function| {
            let params = check_signature(function.def, function.span)
                .expect("the signature is in the fragment");
            translate_function(function.def, function.span, params, &callees, &lines)
                .expect("the function is in the fragment")
        })
        .collect()
}

/// The module of the Typed IR which holds the functions of `source`.
fn verified(source: &str) -> Result<(), VerifierError> {
    let functions = translated(source);
    let module = Module {
        classes: Vec::new(),
        name: "str_values".to_owned(),
        slots: Vec::new(),
        functions: functions
            .iter()
            .map(|translated| translated.function.clone())
            .collect(),
    };
    azro_ir::verify::verify_module(&module)
}

/// The value of every `ret` of `function`, in the order of the blocks, and
/// the text of the function when a `ret` is not as expected.
fn ret_values(function: &Function) -> Vec<Option<ValueId>> {
    let values: Vec<Option<ValueId>> = function
        .blocks
        .iter()
        .filter_map(|block| match &block.term {
            Terminator::Ret { value, .. } => Some(value.clone()),
            _ => None,
        })
        .collect();
    assert!(
        !values.is_empty(),
        "the function returns:\n{}",
        azro_ir::printer::print_function(function)
    );
    values
}

/// The instruction which defines `value`.
fn defining<'a>(function: &'a Function, value: &ValueId) -> &'a Instruction {
    function
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .find(|instr| instr.result.as_ref() == Some(value))
        .unwrap_or_else(|| panic!("no instruction defines {value}"))
}

/// The type of every parameter of every block of `function`, in the order
/// of the blocks.
fn block_params(function: &Function) -> Vec<Type> {
    function
        .blocks
        .iter()
        .flat_map(|block| block.params.iter().map(|param| param.ty.clone()))
        .collect()
}

/// The instructions of `function`, in the order of the blocks.
fn instructions(function: &Function) -> Vec<&Instruction> {
    function
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .collect()
}

#[test]
fn a_function_which_returns_one_folded_slice_is_str() {
    let functions = translated("fn show():\n    return \"héllo\"[1:3]\n");
    let function = &functions[0].function;
    assert_eq!(function.result, Type::Str);
    // The one `ret` returns the `const.str` itself.
    let values = ret_values(function);
    assert_eq!(values.len(), 1, "one block returns");
    let value = values[0].clone().expect("the block returns a value");
    assert_eq!(defining(function, &value).op, Op::ConstStr("él".to_owned()));
    assert_eq!(verified("fn show():\n    return \"héllo\"[1:3]\n"), Ok(()));
}

#[test]
fn a_slice_in_one_branch_and_an_integer_in_the_other_is_dynamic() {
    let source =
        "fn pick(a: int, b: int):\n    if a > b:\n        return \"héllo\"[1:3]\n    return 1\n";
    let functions = translated(source);
    assert_eq!(functions[0].function.result, Type::Dynamic);
    assert_eq!(ret_values(&functions[0].function).len(), 2);
    assert_eq!(verified(source), Ok(()));

    // A slice and the result of a call, in either order.
    for source in [
        "fn pick(a: int, b: int):\n    if a > b:\n        return \"héllo\"[1:3]\n    return pick(a, b)\n",
        "fn pick(a: int, b: int):\n    if a > b:\n        return pick(a, b)\n    return \"héllo\"[1:3]\n",
    ] {
        let functions = translated(source);
        assert_eq!(functions[0].function.result, Type::Dynamic, "{source}");
    }

    // Two slices are `str`: the one type of the values the function returns.
    let both = "fn pick(a: int, b: int):\n    if a > b:\n        return \"héllo\"[1:3]\n    return \"héllo\"[-2:]\n";
    let functions = translated(both);
    assert_eq!(functions[0].function.result, Type::Str);
    assert_eq!(verified(both), Ok(()));
}

#[test]
fn a_local_which_holds_a_slice_is_str() {
    let source = "fn show():\n    let s = \"héllo\"[1:3]\n    ? s\n";
    let functions = translated(source);
    assert_eq!(functions[0].locals.get("s"), Some(&Type::Str));
    // `? s` is the print service: the `str` is boxed, then printed. As the
    // last statement of the body it is the implicit return of `print(s)`,
    // whose value is `none` (PRN-1).
    assert_eq!(functions[0].function.result, Type::None);
    let function = &functions[0].function;
    let instrs = instructions(function);
    // The `const.str`, its box and the print: the implicit return returns
    // the null value, which a function of result `none` returns with `ret`.
    assert_eq!(instrs.len(), 3, "{instrs:#?}");
    assert_eq!(instrs[0].op, Op::ConstStr("él".to_owned()));
    let text = instrs[0].result.clone().expect("the `const.str`");
    assert_eq!(instrs[1].op, Op::Box { operand: text });
    assert_eq!(instrs[1].ty, Some(Type::Dynamic));
    let boxed = instrs[1].result.clone().expect("the box");
    assert_eq!(instrs[2].op, Op::Print { operand: boxed });
    assert_eq!(ret_values(function), vec![None]);
    // The verifier accepts the module: no call of a name which is not a
    // function of the module is left.
    assert_eq!(verified(source), Ok(()));
}

#[test]
fn a_slice_passed_as_an_argument_of_print_is_str() {
    let source = "fn show():\n    ? \"héllo\"[1:3]\n";
    let functions = translated(source);
    let function = &functions[0].function;
    let instrs = instructions(function);
    assert_eq!(instrs.len(), 3, "the `const.str`, its box, the print");
    assert_eq!(instrs[0].op, Op::ConstStr("él".to_owned()));
    let text = instrs[0].result.clone().expect("the `const.str`");
    assert_eq!(instrs[1].op, Op::Box { operand: text });
    let boxed = instrs[1].result.clone().expect("the box");
    assert_eq!(instrs[2].op, Op::Print { operand: boxed });
    assert_eq!(function.result, Type::None);
    assert_eq!(ret_values(function), vec![None]);
    assert_eq!(verified(source), Ok(()));
}

#[test]
fn a_function_typed_int_whose_body_ends_without_return_is_dynamic() {
    let source = "fn f(x: int) -> int:\n    let y = x + 1\n";
    let functions = translated(source);
    let function = &functions[0].function;
    // The signature declares a result and no path returns one: the function
    // returns `none`, as the interpreter does, and its result is `dynamic`.
    assert_eq!(function.result, Type::Dynamic);
    assert_eq!(functions[0].locals.get("y"), Some(&Type::Int));
    let values = ret_values(function);
    assert_eq!(values.len(), 1, "one block returns");
    let value = values[0]
        .clone()
        .expect("the last block returns the value the interpreter gives");
    assert_eq!(defining(function, &value).op, Op::ConstNone);
    assert_eq!(verified(source), Ok(()));

    // Without a declared result and without a value on any path, the
    // function is `none` and its `ret` stands alone.
    let quiet = "fn quiet(x: int):\n    let y = x + 1\n";
    let functions = translated(quiet);
    assert_eq!(functions[0].function.result, Type::None);
    assert_eq!(ret_values(&functions[0].function), vec![None]);
    assert_eq!(verified(quiet), Ok(()));

    // A value on one path and the end of the body on the other: `dynamic`.
    let sign = "fn sign(x: int):\n    if x < 0:\n        return 1\n    let y = 2\n";
    let functions = translated(sign);
    assert_eq!(functions[0].function.result, Type::Dynamic);
    assert_eq!(ret_values(&functions[0].function).len(), 2);
    assert_eq!(verified(sign), Ok(()));

    // A `return` without a value in a function that returns one elsewhere.
    let bare = "fn sign(x: int):\n    if x < 0:\n        return\n    return 1\n";
    let functions = translated(bare);
    assert_eq!(functions[0].function.result, Type::Dynamic);
    assert_eq!(verified(bare), Ok(()));
}

#[test]
fn the_parameter_of_a_merge_has_the_type_of_its_two_values() {
    // Both arms pass a `str`.
    let both = "fn pick(a: int, b: int):\n    let s = \"héllo\"[1:3]\n    if a > b:\n        s = \"héllo\"[-2:]\n    else:\n        s = \"héllo\"[:1]\n    return s\n";
    let functions = translated(both);
    assert_eq!(block_params(&functions[0].function), vec![Type::Str]);
    assert_eq!(functions[0].locals.get("s"), Some(&Type::Str));
    assert_eq!(functions[0].function.result, Type::Str);
    assert_eq!(verified(both), Ok(()));

    // One arm passes a `str` and the other an `int`.
    let mixed = "fn pick(a: int, b: int):\n    let s = \"héllo\"[1:3]\n    if a > b:\n        s = \"héllo\"[-2:]\n    else:\n        s = 1\n    return s\n";
    let functions = translated(mixed);
    assert_eq!(block_params(&functions[0].function), vec![Type::Dynamic]);
    assert_eq!(functions[0].locals.get("s"), Some(&Type::Dynamic));
    assert_eq!(functions[0].function.result, Type::Dynamic);
    assert_eq!(verified(mixed), Ok(()));

    // Both arms pass an `int`: the parameter stays `int`.
    let ints = "fn pick(a: int, b: int) -> int:\n    let d = 0\n    if a > b:\n        d = 1\n    else:\n        d = 2\n    return d\n";
    let functions = translated(ints);
    assert_eq!(block_params(&functions[0].function), vec![Type::Int]);
    assert_eq!(functions[0].function.result, Type::Int);
    assert_eq!(verified(ints), Ok(()));
}

#[test]
fn a_plain_file_of_integers_passes_the_verifier() {
    let source = "fn add(a: int, b: int) -> int:\n    a + b\n\nfn inc(x: int) -> int:\n    requires x < 1000\n    ensures result == x + 1\n    x + 1\n\nfn pick(a: int, b: int) -> int:\n    let d = 0\n    if a > b:\n        d = 1\n    else:\n        d = 2\n    return d\n";
    let functions = translated(source);
    assert_eq!(functions.len(), 3);
    for translated in &functions {
        assert_eq!(
            translated.function.result,
            Type::Int,
            "{}",
            translated.function.name
        );
        // The block a `return` closes is the last one: no block follows it.
        let last = translated.function.blocks.last().expect("a block");
        assert!(
            matches!(last.term, Terminator::Ret { value: Some(_), .. }),
            "{}",
            azro_ir::printer::print_function(&translated.function)
        );
    }
    assert_eq!(functions[2].locals.get("d"), Some(&Type::Int));
    assert_eq!(verified(source), Ok(()));
}

#[test]
fn an_operation_of_the_fragment_that_reads_a_str_is_refused_by_the_verifier() {
    // The frontend types the value `str` and does not refuse the operation:
    // to refuse it is a construct outside the fragment whose text of error
    // is not decided. The verifier of the Typed IR refuses the module.
    let source = "fn f(x: int) -> int:\n    let s = \"héllo\"[1:3]\n    return s + 1\n";
    let error = verified(source).expect_err("an integer operation does not read a `str`");
    assert_eq!(error.id, "V2");
    assert_eq!(error.message, "iadd needs int for operand 1 and got str");
}
