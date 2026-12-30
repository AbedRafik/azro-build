//! The translation of a function value (AZ-0066, slice 1): a function of
//! the file used as a value is `fn.ref` of it; a lambda without captures is
//! lifted into a function of the module named by the position of its arrow,
//! and its value is `fn.ref` of that function; a call through a value is
//! `dyn.call` with the argument boxes, and a parameter the body calls is of
//! type `function`; `xs.map(f)` and `xs.filter(f)` are `list.map` and
//! `list.filter` on the list with the callback. A lambda that captures a
//! parameter or a local of its enclosing function, a lambda with a default
//! value or an annotation other than `int`, `map` with a callback that is not
//! a function, `map` on a value that is not a known list, and every form
//! inside a `mem explicit` function stay refused by name.

use azro_ir::Type;
use azro_ir::printer::{print_function, print_module};
use azro_verify_pipeline::{TranslationDiagnostic, translate_module};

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

fn refused(source: &str) -> TranslationDiagnostic {
    translate_module(
        &azro_parser::parse(source).expect("the source parses"),
        "program",
        source,
    )
    .expect_err("the program is refused")
    .remove(0)
}

/// The lines of the module body, without their locations.
fn body(module: &azro_ir::Module) -> Vec<String> {
    module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "module")
        .expect("the module body")
        .blocks[0]
        .instrs
        .iter()
        .map(|instruction| {
            azro_ir::printer::print_instruction(instruction)
                .trim_end()
                .rsplit_once(' ')
                .map_or_else(String::new, |(line, _)| line.trim().to_owned())
        })
        .collect()
}

#[test]
fn a_function_of_the_file_as_a_value_is_a_fn_ref() {
    let module = translated("fn double(x)\n    return x * 2\nlet f = double\n");
    assert_eq!(
        body(&module),
        vec!["%f1 = fn.ref @double -> function"],
        "{module:?}"
    );
    // The value crosses as a box: the parameter of the function it is given
    // to is of type `function` when the body calls it.
    let module = translated(
        "fn double(x)\n    return x * 2\nfn apply(g, x)\n    return g(x)\n? apply(double, 3)\n",
    );
    let apply = module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "apply")
        .expect("apply is a function of the module");
    assert_eq!(apply.params[0].ty, Type::Function);
    assert_eq!(apply.params[1].ty, Type::Int);
    assert_eq!(apply.result, Type::Dynamic);
    let ops = body(&module);
    assert_eq!(ops[0], "%f1 = fn.ref @double -> function");
    assert_eq!(ops[2], "%t3 = call @apply(%f1, %k2) -> dynamic");
    let apply_text = print_function(apply);
    assert!(
        apply_text.contains(" = dyn.call %g.p, [%t1] -> dynamic"),
        "{apply_text}"
    );
}

#[test]
fn a_call_through_a_local_holding_a_function_is_a_dyn_call() {
    let module = translated("fn double(x)\n    return x * 2\nlet f = double\n? f(2)\n");
    let ops = body(&module);
    assert_eq!(
        ops,
        vec![
            "%f1 = fn.ref @double -> function",
            "%k2 = const.int 2",
            "%t3 = box %k2 -> dynamic",
            "%t4 = dyn.call %f1, [%t3] -> dynamic",
            "print %t4",
        ]
    );
}

#[test]
fn a_lambda_without_captures_is_lifted_into_a_function_of_the_module() {
    let module = translated("let f = x => x * 2\n? f(21)\n");
    let names: Vec<&str> = module
        .functions
        .iter()
        .map(|function| function.name.as_str())
        .collect();
    assert_eq!(names, vec!["module", "<lambda 1:9>"], "{names:?}");
    let lambda = module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "<lambda 1:9>")
        .expect("the lifted lambda");
    assert_eq!(lambda.params[0].name.as_str(), "x.p");
    assert_eq!(lambda.params[0].ty, Type::Int);
    assert_eq!(lambda.result, Type::Int);
    let ops = body(&module);
    assert_eq!(ops[0], "%f1 = fn.ref @<lambda 1:9> -> function");
    assert!(
        matches!(ops[3].as_str(), "%t4 = dyn.call %f1, [%t3] -> dynamic"),
        "{ops:?}"
    );
    // The body of the lambda: `x * 2` returned.
    let text = print_function(lambda);
    assert!(text.contains(" = imul %x.p, %k"), "{text}");
}

#[test]
fn a_lambda_called_where_it_is_written_is_a_call_through_its_value() {
    let module = translated("? (() => 42)()\n");
    let ops = body(&module);
    assert_eq!(
        ops,
        vec![
            "%f1 = fn.ref @<lambda 1:4> -> function",
            "%t2 = dyn.call %f1, [] -> dynamic",
            "print %t2",
        ]
    );
}

#[test]
fn a_lambda_with_two_parameters_receives_two_boxes() {
    let module = translated("let add = (a, b) => a + b\n? add(1, 2)\n");
    let ops = body(&module);
    assert!(
        ops.iter()
            .any(|line| line == "%t6 = dyn.call %f1, [%t3, %t5] -> dynamic"),
        "{ops:?}"
    );
    assert!(text("let add = (a, b) => a + b\n? add(1, 2)\n").contains(" = iadd %a.p, %b.p"));
}

#[test]
fn map_and_filter_with_a_named_function_or_a_lambda_are_the_two_forms() {
    let module = translated(
        "fn double(x)\n    return x * 2\nnums = [1, 2, 3]\n? nums.map(double)\n? nums.filter(x => x % 2 == 1)\n",
    );
    let ops = body(&module);
    assert!(ops[6].contains(" = list.new ["), "{ops:?}");
    assert_eq!(
        ops[7..],
        [
            "%f8 = fn.ref @double -> function",
            "%t9 = list.map %t7, %f8 -> dynamic",
            "print %t9",
            "%f10 = fn.ref @<lambda 5:15> -> function",
            "%t11 = list.filter %t7, %f10 -> dynamic",
            "print %t11",
        ]
    );
    let names: Vec<&str> = module
        .functions
        .iter()
        .map(|function| function.name.as_str())
        .collect();
    assert_eq!(names, vec!["double", "module", "<lambda 5:15>"]);
    // The result of each form is a list the translation knows: it maps again.
    let text = text("nums = [1]\n? nums.map(x => x).map(x => x)\n");
    assert_eq!(text.matches(" = list.map ").count(), 2, "{text}");
}

/// A lambda that captures a parameter or a local of its enclosing function
/// (AZ-0066, slice 2): the lambda lifts into a function whose first
/// parameter is its environment, the captured names read the environment at
/// the entry, and the value of the lambda is `fn.closure` of the captured
/// values, read where the arrow stands.
#[test]
fn a_lambda_that_captures_lifts_with_its_environment() {
    let text =
        text("fn make_adder(n)\n    return x => x + n\nlet add3 = make_adder(3)\n? add3(4)\n");
    assert!(
        text.contains("fn @<lambda 2:12>(%<lambda 2:12>.env: function, %x.p: int)"),
        "{text}"
    );
    assert!(
        text.contains(" = closure.get %<lambda 2:12>.env, 0 -> dynamic"),
        "{text}"
    );
    assert!(text.contains(" = fn.closure @<lambda 2:12>, ["), "{text}");
    assert!(!text.contains("fn.ref @<lambda"), "{text}");
}

/// Two names are captured in the order of their names, each as a box; a
/// `function` value is captured as the box it is.
#[test]
fn two_names_are_captured_in_the_order_of_their_names() {
    let text = text(
        "fn pair(a, b)\n    let c = a + b\n    return x => x + a + c\nlet f = pair(1, 2)\n? f(3)\n",
    );
    let creation = text
        .lines()
        .find(|line| line.contains(" = fn.closure "))
        .expect("the creation");
    // `a` is a scalar boxed for the environment; `c` too: two boxes.
    assert!(creation.contains(", [%t2, %t3] -> function"), "{creation}");
    assert!(
        text.contains(" = closure.get %<lambda 3:12>.env, 0 -> dynamic @3:12"),
        "{text}"
    );
    assert!(
        text.contains(" = closure.get %<lambda 3:12>.env, 1 -> dynamic @3:12"),
        "{text}"
    );
    // Each captured scalar comes back through an `unbox` typed as it was.
    assert_eq!(text.matches(" = unbox ").count(), 2, "{text}");
}

/// The corpus case `syntax_closure`: a lambda capturing a parameter,
/// returned by its function, bound at the top level and called after the
/// frame that created it ended.
#[test]
fn the_closure_case_translates() {
    let text = text(
        "fn make_adder(n)\n    return x => x + n\nlet add3 = make_adder(3)\nlet add10 = make_adder(10)\n? add3(4)\n? add10(4)\n",
    );
    assert_eq!(text.matches(" = fn.closure ").count(), 1, "{text}");
    assert_eq!(text.matches(" = dyn.call ").count(), 2, "{text}");
}

/// A lambda at the top level captures a module-level binding: refused by
/// name, since the module-level bindings wait for a later slice.
#[test]
fn a_lambda_that_captures_a_module_level_binding_is_refused_by_name() {
    let diagnostic = refused("n = 3\nlet f = x => x + n\n");
    assert!(
        diagnostic.message.contains(
            "a lambda that captures `n`, a module-level binding: a lambda may capture a parameter or a \
             local of its enclosing function alone"
        ),
        "{diagnostic:?}"
    );
    assert_eq!((diagnostic.line, diagnostic.column), (2, 9));
}

#[test]
fn a_lambda_with_a_default_value_or_an_annotation_is_refused_by_name() {
    let diagnostic = refused("let f = (a, b = 10) => a + b\n");
    assert!(
        diagnostic
            .message
            .contains("a lambda whose parameter `b` has a default value"),
        "{diagnostic:?}"
    );
    let diagnostic = refused("let f = (a: list) => a\n");
    assert!(
        diagnostic
            .message
            .contains("a lambda whose parameter `a` is annotated with a type other than `int`"),
        "{diagnostic:?}"
    );
}

#[test]
fn a_callback_that_is_not_a_function_is_refused_by_name() {
    let diagnostic = refused("nums = [1]\n? nums.map(5)\n");
    assert!(
        diagnostic.message.contains(
            "a call of `map` with a callback that is not a function: a value of type an `int`"
        ),
        "{diagnostic:?}"
    );
    let diagnostic = refused("n = 1\n? n.map(x => x)\n");
    assert!(
        diagnostic
            .message
            .contains("a call of `map` on a value the translation does not know to be a list"),
        "{diagnostic:?}"
    );
}

#[test]
fn the_forms_are_refused_inside_a_mem_explicit_function() {
    let diagnostic = refused("fn f(x) mem explicit\n    let g = f\n    return x\n");
    assert!(
        diagnostic
            .message
            .contains("the function `f` as a value inside a `mem explicit` function"),
        "{diagnostic:?}"
    );
    let diagnostic = refused("fn f(x) mem explicit\n    let g = x => x\n    return x\n");
    assert!(
        diagnostic
            .message
            .contains("a lambda inside a `mem explicit` function"),
        "{diagnostic:?}"
    );
    // A parameter an explicit function calls is no function value: the call
    // of the local stays refused as before.
    let diagnostic = refused("fn f(g, x) mem explicit\n    return g(x)\n");
    assert!(
        diagnostic
            .message
            .contains("a call of `g`, which is a local of the function"),
        "{diagnostic:?}"
    );
}

/// The corpus case `syntax_first_class_functions`: every line translates.
#[test]
fn the_first_class_functions_case_translates() {
    let text = text(
        "fn double(x)\n    return x * 2\nfn apply(f, x)\n    return f(x)\nlet f = double\n? f(2)\n? apply(double, 3)\n? apply(x => x + 1, 1)\n",
    );
    assert_eq!(text.matches(" = fn.ref ").count(), 3, "{text}");
    assert_eq!(text.matches(" = dyn.call ").count(), 2, "{text}");
    assert!(text.contains("fn @<lambda 8:9>("), "{text}");
}

/// The lambda reads a function of the file: no capture.
#[test]
fn a_lambda_may_call_a_function_of_the_file() {
    let module = translated("fn double(x)\n    return x * 2\n? [1, 2].map(x => double(x) + 1)\n");
    assert!(
        module
            .functions
            .iter()
            .any(|function| function.name.as_str() == "<lambda 3:14>")
    );
}

/// F4 of VERIFY-69: a function value is a box: the print and the list
/// literal take it as one, and the module verifies.
#[test]
fn a_function_value_is_printed_and_put_in_a_list_as_a_box() {
    let module = translated("fn f(x)\n    return x * 2\n? f\n");
    let text = print_module(&module);
    assert!(text.contains("print %f1"), "{text}");
    assert!(!text.contains("box %f1"), "{text}");
    let module = translated("fn double(x)\n    return x * 2\nxs = [double]\n");
    let text = print_module(&module);
    assert!(text.contains("list.new [%f1]"), "{text}");
    assert!(!text.contains("box %f1"), "{text}");
}

/// The programs of the native closure tests of `azro-codegen`
/// (`source_to_native.rs`, AZ-0066 slice 2) translate and pass the verifier
/// of the Typed IR: a lowered program is admitted only once its Typed IR is
/// verified, and a call through a value is written on a name in each.
#[test]
fn the_programs_of_the_native_closure_tests_translate_and_verify() {
    for source in [
        "fn local()\n    let k = 10\n    return x => x + k\nlet f = local()\n? f(5)\n",
        "fn param(n)\n    return x => x * n\nlet f = param(3)\n? f(4)\n",
        "fn two(a, b)\n    let c = a * b\n    return x => x + a + c\nlet f = two(2, 5)\n? f(1)\n",
        "fn make()\n    let n = 1\n    let f = x => x + n\n    n = 100\n    return f\nlet g = make()\n? g(5)\n",
        "fn make(n)\n    return x => x + n\nlet total = 0\nlet i = 0\nwhile i < 3\n    let f = make(i)\n    let r = f(10)\n    total = total + r\n    i = i + 1\n? total\n",
        "fn make_adder(n)\n    return x => x + n\nlet add3 = make_adder(3)\nlet add10 = make_adder(10)\n? add3(4)\n? add10(4)\n",
    ] {
        translated(source);
    }
}

// VERIFY-72 probes (scratch only): the Typed IR of programs that move a
// closure across a function boundary, a list and a module-level binding.
#[test]
fn probe_print_ir() {
    let programs: &[(&str, &str)] = &[
        (
            "Q1 annotated list param captured and returned",
            "fn make(xs: list)\n    return x => xs\nlet ys = [1, 2]\nlet f = make(ys)\n? f(0)\n",
        ),
        (
            "Q2 annotated list param captured, mutated after the arrow",
            "fn make(xs: list)\n    return x => xs\nlet ys = [1, 2]\nlet f = make(ys)\nys.append(3)\n? f(0)\n",
        ),
        (
            "Q3 two closures compared",
            "fn make(n)\n    return x => x + n\nlet f = make(1)\nlet g = make(2)\n? f == g\n? f == f\n",
        ),
        (
            "Q4 closure in a list membership",
            "fn make(n)\n    return x => x + n\nlet f = make(1)\nlet g = make(2)\nlet fs = [g]\n? f in fs\n? g in fs\n",
        ),
        (
            "Q5 print a list of closures",
            "fn make(n)\n    return x => x + n\nlet f = make(1)\nlet fs = [f]\n? fs\n",
        ),
        (
            "Q6 capture an annotated dict param",
            "fn make(d: dict)\n    return x => d\nlet d = {1: 2}\nlet f = make(d)\n? f(0)\n",
        ),
        (
            "Q7 lambda inside a mem explicit function",
            "fn make() mem explicit\n    return x => x + 1\nlet f = make()\n? f(1)\n",
        ),
        (
            "Q8 capture an owner",
            "fn make() mem explicit\n    let p = alloc[int](3)\n    let q = x => x + p.read()\n    return 1\n? make()\n",
        ),
        (
            "Q9 loop of closures by a direct call in a function",
            "fn make(n)\n    return x => x + n\nfn run(k)\n    let t = 0\n    let i = 0\n    while i < k\n        let f = make(i)\n        t = t + f(1)\n        i = i + 1\n    return t\n? run(3)\n",
        ),
    ];
    for (name, source) in programs {
        println!("===== {name} =====");
        match translate_module(
            &azro_parser::parse(source).expect("parses"),
            "program",
            source,
        ) {
            Ok(module) => {
                println!("{}", print_module(&module));
            }
            Err(diagnostics) => println!("REFUSED: {diagnostics:?}"),
        }
    }
}
