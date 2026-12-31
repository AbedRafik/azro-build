//! The default value of a parameter and the keyword argument at a call
//! (AZ-0167; the decision (527)), in the Typed IR the native entry gives.
//! Every module the tests admit passes the verifier of the Typed IR; every
//! refusal names the construct and its position. The texts of the refusals
//! of a call are those of the retired interpreter (`call_function`), in its
//! order of checks. Runs without LLVM; `source_to_native.rs` runs the two
//! cases of the corpus against their recordings.

use azro_analysis::Edition;
use azro_ir::printer::print_module;
use azro_ir::{Op, Type};
use azro_verify_pipeline::{TranslationDiagnostic, translate_module, verify_module};

/// The module `source` translates to, which must pass the verifier of the
/// Typed IR.
fn translated(source: &str) -> azro_ir::Module {
    let ast = azro_parser::parse(source).expect("the source parses");
    let module = translate_module(&ast, "program", source)
        .unwrap_or_else(|diagnostics| panic!("refused: {diagnostics:?}"));
    azro_ir::verify::verify_module(&module).expect("the module passes the verifier");
    module
}

fn text(source: &str) -> String {
    print_module(&translated(source))
}

/// The first diagnostic of the refusal of `source`, which must be refused.
fn refused(source: &str) -> TranslationDiagnostic {
    translate_module(
        &azro_parser::parse(source).expect("the source parses"),
        "program",
        source,
    )
    .expect_err("the program is refused")
    .remove(0)
}

/// The function `name` of the module.
fn function<'m>(module: &'m azro_ir::Module, name: &str) -> &'m azro_ir::Function {
    module
        .functions
        .iter()
        .find(|function| function.name.as_str() == name)
        .unwrap_or_else(|| panic!("no function {name}"))
}

/// The module body `@module`.
fn body(module: &azro_ir::Module) -> &azro_ir::Function {
    function(module, "module")
}

/// The operations of `function`, in order.
fn ops(function: &azro_ir::Function) -> Vec<&Op> {
    function
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .map(|instruction| &instruction.op)
        .collect()
}

/// The direct calls of `function`, in order: the callee and the number of
/// its arguments.
fn calls(function: &azro_ir::Function) -> Vec<(String, usize)> {
    ops(function)
        .iter()
        .filter_map(|op| match op {
            Op::Call { callee, args, .. } => Some((callee.as_str().to_owned(), args.len())),
            _ => None,
        })
        .collect()
}

/// The calls through a value of `function`, in order: the number of their
/// positional arguments and of their keyword arguments.
fn dyn_calls(function: &azro_ir::Function) -> Vec<(usize, usize)> {
    ops(function)
        .iter()
        .filter_map(|op| match op {
            Op::DynCall { args, kwargs, .. } => Some((args.len(), kwargs.len())),
            _ => None,
        })
        .collect()
}

/// The integer constants of `function`, in order.
fn constants(function: &azro_ir::Function) -> Vec<i64> {
    ops(function)
        .iter()
        .filter_map(|op| match op {
            Op::ConstInt(value) => Some(*value),
            _ => None,
        })
        .collect()
}

/// `fn f(a, b = 2)`, the principal shape: `f(1)` gives `b` its default and
/// `f(b = 3, a = 1)` binds each parameter by its name.
const OPEN: &str = "fn f(a, b = 2)\n    return a + b\n";

#[test]
fn a_missing_argument_takes_its_default_evaluated_at_the_call() {
    // The default is a function of the module, `<default of b in f>`, which
    // returns the default expression; the call site calls it, then `f` with
    // one value per parameter.
    let module = translated(&format!("{OPEN}? f(1)\n"));
    let helper = function(&module, "<default of b in f>");
    assert!(helper.params.is_empty());
    assert_eq!(helper.result, Type::Int);
    assert!(matches!(ops(helper)[..], [Op::ConstInt(2)]));
    assert_eq!(
        calls(body(&module)),
        [("<default of b in f>".to_owned(), 0), ("f".to_owned(), 2)]
    );
    assert!(
        text(&format!("{OPEN}? f(1)\n")).contains("call @f(%k1, %t2)"),
        "the default is the second argument"
    );
}

#[test]
fn keyword_arguments_bind_by_name_and_are_evaluated_in_source_order() {
    // The interpreter evaluated each argument expression where it stands:
    // `3` is evaluated before `1`, and the parameters receive them by name.
    let module = translated(&format!("{OPEN}? f(b = 3, a = 1)\n"));
    assert_eq!(calls(body(&module)), [("f".to_owned(), 2)]);
    assert_eq!(constants(body(&module)), [3, 1]);
    assert!(text(&format!("{OPEN}? f(b = 3, a = 1)\n")).contains("call @f(%k2, %k1)"));
}

#[test]
fn a_default_is_evaluated_at_each_call_that_needs_it_after_the_arguments() {
    // Three calls: the default is evaluated before the first and the third,
    // which need it, and not before the second, which gives `b` a value.
    let module = translated(
        "fn tick()\n    return 1\nfn f(a, b = tick())\n    return a + b\n? f(1)\n? f(1, 5)\n? f(2)\n",
    );
    assert_eq!(
        calls(body(&module)),
        [
            ("<default of b in f>".to_owned(), 0),
            ("f".to_owned(), 2),
            ("f".to_owned(), 2),
            ("<default of b in f>".to_owned(), 0),
            ("f".to_owned(), 2),
        ]
    );
    // The helper reads the default where the parameter is written.
    assert_eq!(
        calls(function(&module, "<default of b in f>")),
        [("tick".to_owned(), 0)]
    );
}

#[test]
fn a_keyword_argument_for_a_defaulted_parameter_skips_its_default() {
    let module = translated(&format!("{OPEN}? f(1, b = 9)\n"));
    assert_eq!(calls(body(&module)), [("f".to_owned(), 2)]);
    assert!(function(&module, "<default of b in f>").params.is_empty());
}

#[test]
fn a_default_reads_the_parameters_bound_before_it() {
    // The default of `b` reads `a` and the default of `c` reads `b`: each
    // helper takes the parameters before its own, and a default sees the
    // defaults evaluated before it.
    let module = translated("fn f(a, b = a + 1, c = b * 2)\n    return c\n? f(1)\n");
    let of_b = function(&module, "<default of b in f>");
    assert_eq!(of_b.params.len(), 1);
    assert_eq!(of_b.params[0].ty, Type::Int);
    let of_c = function(&module, "<default of c in f>");
    assert_eq!(of_c.params.len(), 1);
    let into_c = match ops(body(&module))[2] {
        Op::Call { args, .. } => args[0].clone(),
        other => panic!("the third operation is the call of the default of c: {other:?}"),
    };
    // The argument is evaluated first; the default of `b` follows.
    let of_b_result = match &body(&module).blocks[0].instrs[1] {
        azro_ir::Instruction {
            result: Some(result),
            op: Op::Call { .. },
            ..
        } => result.clone(),
        _ => panic!("the second instruction is the default of b"),
    };
    // The default of `c` receives the value the default of `b` just gave.
    assert_eq!(into_c, of_b_result);
    assert_eq!(
        calls(body(&module)),
        [
            ("<default of b in f>".to_owned(), 1),
            ("<default of c in f>".to_owned(), 1),
            ("f".to_owned(), 3),
        ]
    );
}

#[test]
fn a_default_of_another_type_than_its_parameter_is_refused_by_name_at_the_call() {
    // A parameter without annotation is an integer (D0025): a `str` default
    // reaches it no more than a `str` argument does. The default no call
    // needs stops nothing: the refusal stands where the call needs it.
    let source = "fn f(a, b = \"x\")\n    return a + b\n? f(1)\n";
    let diagnostic = refused(source);
    assert_eq!(diagnostic.function, "module");
    assert_eq!((diagnostic.line, diagnostic.column), (3, 3));
    assert_eq!(
        diagnostic.message,
        "the default value of the parameter `b` of `f`, a str for a parameter of type int: \
         expected int, got str"
    );
    translated("fn f(a, b = \"x\")\n    return a + b\n? f(1, 2)\n");
}

#[test]
fn an_argument_of_another_type_than_its_parameter_is_refused_by_name() {
    // What the verifier of the Typed IR would refuse is refused by the
    // translation, at the argument.
    let diagnostic = refused("fn greet(n)\n    return n\n? greet(\"Ann\")\n");
    assert_eq!(diagnostic.function, "module");
    assert_eq!((diagnostic.line, diagnostic.column), (3, 9));
    assert_eq!(
        diagnostic.message,
        "argument 1 of `greet`, a str for a parameter of type int: expected int, got str"
    );
    let diagnostic = refused("fn greet(n)\n    return n\n? greet(n = \"Ann\")\n");
    assert_eq!((diagnostic.line, diagnostic.column), (3, 13));
    assert!(
        diagnostic
            .message
            .starts_with("argument 1 of `greet`, a str"),
        "{diagnostic:?}"
    );
}

#[test]
fn a_default_of_another_type_than_a_parameter_of_a_lambda_is_refused_by_name() {
    // The entry of a lambda unboxes a parameter with an annotation through
    // R16, without a check of the box: the types must agree.
    let source = "let f = (a: int, b: int = \"x\") => a + b\n? f(1)\n";
    let diagnostic = refused(source);
    assert_eq!((diagnostic.line, diagnostic.column), (2, 3));
    assert!(
        diagnostic.message.starts_with(
            "the default value of the parameter `b` of `f`, a str for a parameter of type int"
        ),
        "{diagnostic:?}"
    );
}

#[test]
fn more_positional_arguments_than_parameters_are_refused_by_name() {
    let source = "fn f(a, b)\n    return a\n? f(1, 2, 3)\n";
    let diagnostic = refused(source);
    assert_eq!((diagnostic.line, diagnostic.column), (3, 3));
    assert_eq!(
        diagnostic.message,
        "a call of `f` with 3 arguments, which takes 2"
    );
}

#[test]
fn a_keyword_argument_that_names_no_parameter_is_refused_by_name() {
    let source = "fn f(a, b)\n    return a\n? f(1, c = 2)\n";
    let diagnostic = refused(source);
    assert_eq!((diagnostic.line, diagnostic.column), (3, 12));
    assert_eq!(
        diagnostic.message,
        "a call of `f` whose keyword argument `c` names no parameter: f() got an unexpected \
         keyword argument 'c'"
    );
}

#[test]
fn a_parameter_given_by_position_and_by_name_is_refused_by_name() {
    let source = "fn f(a, b)\n    return a\n? f(1, a = 2)\n";
    let diagnostic = refused(source);
    assert_eq!((diagnostic.line, diagnostic.column), (3, 12));
    assert_eq!(
        diagnostic.message,
        "a call of `f` that gives `a` twice, by position and by name: f() got multiple values \
         for argument 'a'"
    );
}

#[test]
fn a_parameter_without_argument_and_without_default_is_a_wrong_count() {
    // The count the interpreter gave counts the positional and the keyword
    // arguments: `f(1, c = 3)` gives two for three parameters.
    let source = "fn f(a, b, c)\n    return a\n? f(1, c = 3)\n";
    let diagnostic = refused(source);
    assert_eq!(
        diagnostic.message,
        "a call of `f` with 2 arguments, which takes 3"
    );
    translated("fn f(a, b, c)\n    return a + b + c\n? f(1, 2, c = 3)\n");
}

#[test]
fn the_checks_run_in_the_order_of_the_interpreter() {
    // More positional arguments than parameters (the positional ones alone
    // are counted) comes first, before a keyword argument that names no
    // parameter and before a wrong count; then a keyword that names no
    // parameter, then a parameter given twice.
    for (call, message) in [
        (
            "? f(1, 2, 3, 4, d = 4)\n",
            "a call of `f` with 4 arguments, which takes 3",
        ),
        (
            "? f(1, d = 4)\n",
            "a call of `f` whose keyword argument `d` names no parameter: f() got an unexpected \
             keyword argument 'd'",
        ),
        (
            "? f(1, 2, a = 4)\n",
            "a call of `f` that gives `a` twice, by position and by name: f() got multiple values \
             for argument 'a'",
        ),
        (
            "? f(1, 2, a = 4, d = 5)\n",
            "a call of `f` whose keyword argument `d` names no parameter: f() got an unexpected \
             keyword argument 'd'",
        ),
    ] {
        let diagnostic = refused(&format!("fn f(a, b, c)\n    return a\n{call}"));
        assert_eq!(diagnostic.message, message, "{call}");
    }
}

#[test]
fn a_lambda_with_a_default_binds_its_calls_like_a_function() {
    let module = translated("let f = (a, b = 10) => a + b\n? f(1)\n? f(1, 2)\n? f(b = 3, a = 1)\n");
    let helper = function(&module, "<default of b in <lambda 1:9>>");
    assert!(matches!(ops(helper)[..], [Op::ConstInt(10)]));
    // Three calls through the value, each with the full positional list.
    assert_eq!(dyn_calls(body(&module)), [(2, 0), (2, 0), (2, 0)]);
    assert_eq!(
        calls(body(&module)),
        [("<default of b in <lambda 1:9>>".to_owned(), 0)]
    );
    assert_eq!(constants(body(&module)), [1, 1, 2, 3, 1]);
    // The default is boxed for the service, as every argument is.
    assert!(text("let f = (a, b = 10) => a + b\n? f(1)\n").contains("dyn.call %f1, [%t3, %t5]"));
}

#[test]
fn a_lambda_called_where_it_is_written_binds_its_arguments() {
    let module = translated("? ((a, b = 1) => a + b)(5)\n");
    assert_eq!(
        calls(body(&module)),
        [("<default of b in <lambda 1:4>>".to_owned(), 0)]
    );
    assert_eq!(dyn_calls(body(&module)), [(2, 0)]);
    // A keyword argument no parameter carries is refused by name, where a
    // value was dropped silently before AZ-0167.
    let source = "? (() => 42)(x = 1)\n";
    let diagnostic = refused(source);
    assert_eq!((diagnostic.line, diagnostic.column), (1, 18));
    assert_eq!(
        diagnostic.message,
        "a call of the lambda whose keyword argument `x` names no parameter: <lambda>() got an \
         unexpected keyword argument 'x'"
    );
}

#[test]
fn a_default_of_a_lambda_reads_a_name_its_enclosing_function_binds() {
    // The default is evaluated where the call stands, in the scope of the
    // lambda: `n` is a capture, which the helper takes as a parameter.
    let module =
        translated("fn h(n)\n    let f = (a, b = n + 1) => a + b\n    return f(1)\n? h(10)\n");
    let helper = function(&module, "<default of b in <lambda 2:13>>");
    assert_eq!(helper.params.len(), 1);
    assert_eq!(helper.params[0].name.as_str(), "n.p");
    let h = function(&module, "h");
    assert_eq!(
        calls(h),
        [("<default of b in <lambda 2:13>>".to_owned(), 1)]
    );
    assert_eq!(dyn_calls(h), [(2, 0)]);
    // The helper receives the parameter `n` of `h`: the closure carries it.
    assert!(
        text("fn h(n)\n    let f = (a, b = n + 1) => a + b\n    return f(1)\n? h(10)\n")
            .contains("call @<default of b in <lambda 2:13>>(%n.p)")
    );
}

#[test]
fn a_lambda_with_a_default_reached_through_a_module_level_binding() {
    // The module body publishes the function a binding holds; the function
    // that reads the binding binds its call by the signature of the lambda.
    let module = translated("f = (a, b = 10) => a + b\nfn g()\n    return f(1)\n? g()\n");
    let g = function(&module, "g");
    assert_eq!(calls(g), [("<default of b in <lambda 1:5>>".to_owned(), 0)]);
    assert_eq!(dyn_calls(g), [(2, 0)]);
}

#[test]
fn a_function_of_the_file_through_a_value_binds_its_arguments() {
    let module =
        translated("fn double(x, y = 1)\n    return x * y\nlet f = double\n? f(3)\n? f(3, 2)\n");
    assert_eq!(
        calls(body(&module)),
        [("<default of y in double>".to_owned(), 0)]
    );
    assert_eq!(dyn_calls(body(&module)), [(2, 0), (2, 0)]);
}

#[test]
fn a_callee_the_translation_does_not_know_hands_its_arguments_to_r13() {
    // `g` is a parameter: the callee is a value the translation cannot
    // name, so R13 checks the arguments at run time, with the texts of the
    // interpreter. The default of a function reached through a value the
    // translation does not name waits for the dynamic entry to bind it.
    let module = translated(
        "fn f(a, b = 2)\n    return a + b\nfn apply(g, x)\n    return g(x)\n? apply(f, 1)\n",
    );
    let apply = function(&module, "apply");
    assert_eq!(calls(apply), []);
    assert_eq!(dyn_calls(apply), [(1, 0)]);
}

#[test]
fn a_method_binds_its_arguments_on_an_instance_and_through_its_class() {
    let module = translated(
        "class K\n    fn m(self, a, b = 2)\n        return a + b\nlet k = K()\n? k.m(1)\n\
         ? k.m(b = 3, a = 1)\n? K.m(k, 5)\n",
    );
    assert!(
        function(&module, "<default of b in <class K>.m>")
            .params
            .is_empty()
    );
    let ops = ops(body(&module));
    let on_instance: Vec<usize> = ops
        .iter()
        .filter_map(|op| match op {
            Op::InstanceCall { name, args, .. } if name == "m" => Some(args.len()),
            _ => None,
        })
        .collect();
    assert_eq!(on_instance, [2, 2]);
    // `k.m(1)` and `K.m(k, 5)` need the default; `k.m(b = 3, a = 1)` does not.
    assert_eq!(dyn_calls(body(&module)), [(3, 0)]);
    assert_eq!(
        calls(body(&module)),
        [
            ("<default of b in <class K>.m>".to_owned(), 0),
            ("<default of b in <class K>.m>".to_owned(), 0)
        ]
    );
}

#[test]
fn a_call_on_self_waits_for_the_run_time() {
    // `self` may be an instance of a subclass whose method binds otherwise:
    // no method of `self` is resolved statically (AZ-0158), and R50 and
    // R13 receive the arguments as written.
    let module = translated(
        "class K\n    fn m(self, a, b = 2)\n        return a + b\n    fn n(self)\n        \
         return self.m(1)\nlet k = K()\n? k.n()\n",
    );
    let n = function(&module, "<class K>.n");
    assert!(calls(n).is_empty());
    assert!(
        ops(n).iter().any(|op| matches!(
            op,
            Op::InstanceCall { name, args, .. } if name == "m" && args.len() == 1
        )),
        "{:?}",
        ops(n)
    );
}

#[test]
fn a_constructor_binds_its_arguments() {
    let module = translated(
        "class Point\n    fn __init__(self, x, y = 1)\n        self.x = x\n        self.y = y\n\
         let p = Point(1)\n? Point(y = 5, x = 2).y\n",
    );
    assert!(
        function(&module, "<default of y in <class Point>.__init__>")
            .params
            .is_empty()
    );
    let constructions: Vec<usize> = ops(body(&module))
        .iter()
        .filter_map(|op| match op {
            Op::InstanceNew { args, .. } => Some(args.len()),
            _ => None,
        })
        .collect();
    assert_eq!(constructions, [2, 2]);
    assert_eq!(
        calls(body(&module)),
        [("<default of y in <class Point>.__init__>".to_owned(), 0)]
    );
    assert_eq!(constants(body(&module)), [1, 5, 2]);
}

#[test]
fn a_class_without_a_constructor_takes_no_keyword_argument() {
    let diagnostic = refused("class Point\n    pass\nlet p = Point(x = 1)\n");
    assert_eq!(diagnostic.message, "a call with keyword arguments");
    assert_eq!((diagnostic.line, diagnostic.column), (3, 9));
}

#[test]
fn a_default_of_a_constructor_that_reads_self_is_refused_by_name() {
    let source = format!(
        "class K{}    fn __init__(self, n = self.m()){}        pass{}    fn m(self){}        \
         return 1{}let k = K(){}",
        "\n", "\n", "\n", "\n", "\n", "\n"
    );
    let diagnostic = refused(&source);
    assert_eq!((diagnostic.line, diagnostic.column), (6, 9));
    assert!(
        diagnostic.message.starts_with(
            "the default value of the parameter `n` of `K`, which reads `self`, the instance \
                 the construction builds"
        ),
        "{diagnostic:?}"
    );
}

#[test]
fn a_default_of_a_parameter_annotated_list_gives_a_new_list_at_each_call() {
    let module = translated("fn f(a, xs: list = [a])\n    return len(xs)\n? f(1)\n? f(2)\n");
    let helper = function(&module, "<default of xs in f>");
    assert_eq!(helper.params.len(), 1);
    assert_eq!(helper.result, Type::Dynamic);
    assert_eq!(
        calls(body(&module)),
        [
            ("<default of xs in f>".to_owned(), 1),
            ("f".to_owned(), 2),
            ("<default of xs in f>".to_owned(), 1),
            ("f".to_owned(), 2),
        ]
    );
}

#[test]
fn a_default_reached_from_a_mem_explicit_function_is_admitted_for_an_int() {
    let module = translated(
        "fn f(a, b = 2) mem explicit\n    return a + b\nfn g(x) mem explicit\n    return f(x)\n? g(1)\n",
    );
    assert_eq!(
        calls(function(&module, "g")),
        [("<default of b in f>".to_owned(), 0), ("f".to_owned(), 2)]
    );
}

#[test]
fn the_verification_keeps_a_defaulted_parameter_outside_its_fragment() {
    // D0025, condition 3: a parameter without annotation enters the verified
    // fragment without a default value; the gate refuses it by name, at the
    // definition, as it did before the native entry admitted it.
    let source = "@verify contracts\nfn f(a, b = 1) -> int:\n    a + b\n";
    let module = azro_parser::parse(source).expect("the source parses");
    let report = verify_module(&module, &Edition::open_default(), source);
    assert_eq!(report.diagnostics.len(), 1, "{:?}", report.diagnostics);
    assert_eq!(
        report.diagnostics[0].message,
        "the parameter `b`, which has a default value"
    );
    assert_eq!(
        (report.diagnostics[0].line, report.diagnostics[0].column),
        (2, 1)
    );
    assert!(!report.artifact_permitted);
}

/// A lambda with a default written in a `finally` is lifted once (AZ-0182):
/// one function and one function of its default in the module, and each
/// path of the `try` binds the call through its value by the signature.
#[test]
fn a_lambda_with_a_default_written_in_a_finally_is_lifted_once_and_binds() {
    let source = "fn f(n)\n    try\n        ? n\n    finally\n        let g = (a, b = n + 1) => a \
                   + b\n        ? g(1)\n? f(1)\n";
    let module = translated(source);
    let lifted = module
        .functions
        .iter()
        .filter(|function| function.name.as_str().starts_with("<lambda 5:"))
        .count();
    assert_eq!(lifted, 1);
    let helper = function(&module, "<default of b in <lambda 5:17>>");
    assert_eq!(helper.params.len(), 1);
    assert_eq!(helper.params[0].name.as_str(), "n.p");
    let f = function(&module, "f");
    // The body of the `finally` stands on both paths of the `try`: the
    // default is evaluated once per path, before the call of that path.
    assert_eq!(
        calls(f),
        [
            ("<try 2:5>".to_owned(), 1),
            ("<default of b in <lambda 5:17>>".to_owned(), 1),
            ("<default of b in <lambda 5:17>>".to_owned(), 1),
        ]
    );
    assert_eq!(dyn_calls(f), [(2, 0), (2, 0)]);
}

/// A nested function with a default value binds its calls as a function of
/// the file does (AZ-0167 with AZ-0168): the call through its value takes
/// the default, evaluated at the call with the capture the default reads,
/// and a keyword argument binds by name.
#[test]
fn a_nested_function_with_a_default_value_binds_its_calls() {
    let source = "fn outer(n)\n    fn inner(y = n + 1)\n        return y\n    return inner() + \
                  inner(y = 2)\n? outer(1)\n";
    let module = translated(source);
    // The default is one function of the module; it reads the capture of
    // the nested function, which the call site hands it as a parameter.
    let helper = function(&module, "<default of y in <fn inner 2:5>>");
    assert_eq!(helper.params.len(), 1);
    assert_eq!(helper.params[0].name.as_str(), "n.p");
    let outer = function(&module, "outer");
    assert_eq!(
        calls(outer),
        [("<default of y in <fn inner 2:5>>".to_owned(), 1)]
    );
    // Each call through the value carries the complete positional list.
    assert_eq!(dyn_calls(outer), [(1, 0), (1, 0)]);
    let diagnostic = refused(
        "fn outer()\n    fn inner(y = 1)\n        return y\n    return inner(z = 2)\nouter()\n",
    );
    // The refusal stands at the value of the keyword argument.
    assert_eq!((diagnostic.line, diagnostic.column), (4, 22));
    assert_eq!(
        diagnostic.message,
        "a call of `inner` whose keyword argument `z` names no parameter: inner() got an \
         unexpected keyword argument 'z'"
    );
}
