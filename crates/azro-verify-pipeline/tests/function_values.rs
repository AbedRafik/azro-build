//! The translation of a function value (AZ-0066, slice 1): a function of
//! the file used as a value is `fn.ref` of it; a lambda without captures is
//! lifted into a function of the module named by the position of its arrow,
//! and its value is `fn.ref` of that function; a call through a value is
//! `dyn.call` with the argument boxes (an argument that is a box already
//! crosses as it is), and a parameter the body calls is of
//! type `function`; `xs.map(f)` and `xs.filter(f)` are `list.map` and
//! `list.filter` on the list with the callback. A lambda that captures a
//! parameter or a local of its enclosing function, a lambda with a default
//! value or an annotation other than `int`, `float`, `bool`, `str`, `list`, `dict` and `function`, `map` on a value that is not a known list, and every form
//! inside a `mem explicit` function stay refused by name; a callback that is not a function value is boxed for R38,
//! which refuses it at run time with the error 11 (AZ-0121, slice 2).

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
    // The parameter has no annotation: a box of any kind (AZ-0066, TYPES-23);
    // the multiplication on the box is a dynamic operation through R12
    // since AZ-0354, so the result is a box too.
    assert_eq!(lambda.params[0].ty, Type::Dynamic);
    assert_eq!(lambda.result, Type::Dynamic);
    let ops = body(&module);
    assert_eq!(ops[0], "%f1 = fn.ref @<lambda 1:9> -> function");
    assert!(
        matches!(ops[3].as_str(), "%t4 = dyn.call %f1, [%t3] -> dynamic"),
        "{ops:?}"
    );
    // The body of the lambda: `x * 2` returned, a dynamic operation on the
    // box and the boxed `2` through R12 (AZ-0354), with no unboxing.
    let text = print_function(lambda);
    assert!(text.contains(" = dyn.binop AZOP_MUL %x.p, "), "{text}");
    assert!(!text.contains("unbox"), "{text}");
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
    // Each parameter is a box: the addition is a dynamic operation on the
    // two boxes through R12 (AZ-0354), with no unboxing.
    let printed = text("let add = (a, b) => a + b\n? add(1, 2)\n");
    assert!(
        printed.contains(" = dyn.binop AZOP_ADD %a.p, %b.p -> dynamic"),
        "{printed}"
    );
    assert!(!printed.contains("unbox"), "{printed}");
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
        text.contains("fn @<lambda 2:12>(%<lambda 2:12>.env: function, %x.p: dynamic)"),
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
    // Each captured scalar comes back through an `unbox` typed as it was
    // (the reads of the environment are `%n`); the parameter of the lambda is
    // unboxed for the addition on its own (AZ-0066, TYPES-23).
    assert_eq!(text.matches(" = unbox %n").count(), 2, "{text}");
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

/// A lambda of the module body that reads a module-level binding of that
/// body (AZ-0344): the binding is not captured by value — the value of the
/// lambda is `fn.ref` of its lifted function, which reads the slot of the
/// binding through `load.global` at its call, as a lambda inside a function
/// does; the slot is declared at the level of the module and the module
/// body stores the binding into it. A scalar binding is unboxed to its
/// kind; a list binding is read as its box.
#[test]
fn a_lambda_of_the_module_body_reads_a_module_level_binding_through_its_slot() {
    for (source, name, unboxed) in [
        ("n = 3\nlet f = x => x + n\n? f(1)\n", "n", true),
        ("xs = [1, 2]\nlet g = () => xs\n? g()\n", "xs", false),
    ] {
        let module = translated(source);
        let slots: Vec<String> = module
            .slots
            .iter()
            .map(|slot| slot.name.to_string())
            .collect();
        assert_eq!(slots, [format!("$global.{name}")], "{source}");
        let lambda = module
            .functions
            .iter()
            .find(|function| function.name.as_str() == "<lambda 2:9>")
            .expect("the lifted lambda");
        let text = print_function(lambda);
        assert!(text.contains("fn @<lambda 2:9>("), "{source}\n{text}");
        assert!(
            text.contains(&format!(" = load.global $global.{name}")),
            "{source}\n{text}"
        );
        assert!(!text.contains("closure.get"), "{source}\n{text}");
        assert_eq!(text.contains(" = unbox "), unboxed, "{source}\n{text}");
        // The value of the lambda is the reference of its function: nothing
        // is captured into an environment where the arrow stands.
        let ops = body(&module);
        assert!(
            ops.iter()
                .any(|line| line.ends_with(" = fn.ref @<lambda 2:9> -> function")),
            "{source}\n{ops:?}"
        );
        assert!(
            !ops.iter().any(|line| line.contains("fn.closure")),
            "{source}\n{ops:?}"
        );
        assert!(
            ops.iter()
                .any(|line| line.starts_with(&format!("store.box $global.{name}"))),
            "{source}\n{ops:?}"
        );
    }
}

/// The binding is read at the call of the lambda, not where the arrow
/// stands (T23): each rebinding of the module body is stored into the slot,
/// and the lifted function reads the slot once, at its call — so a call
/// after a rebinding sees the new value.
#[test]
fn a_lambda_of_the_module_body_reads_the_binding_at_its_call() {
    let module = translated("n = 1\nlet f = () => n\nn = 2\n? f()\n");
    let stores = body(&module)
        .iter()
        .filter(|line| line.starts_with("store.box $global.n"))
        .count();
    assert_eq!(stores, 2, "each binding of the module body is stored");
    let lambda = module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "<lambda 2:9>")
        .expect("the lifted lambda");
    let text = print_function(lambda);
    assert_eq!(
        text.matches(" = load.global $global.n").count(),
        1,
        "{text}"
    );
    assert!(!text.contains("closure.get"), "{text}");
}

/// The discovery of the slots (AZ-0344): a binding that a lambda of the
/// body alone reads gets a slot — declared at the level of the module,
/// stored by the module body and loaded by the lifted function at its call —
/// although no function of the file reads it; a binding a named function
/// reads keeps its slot beside it; a binding nothing reads gets none. The
/// type of each binding is the one the module body states: the read inside
/// the named function and the read inside the lambda are unboxed to `int`.
#[test]
fn a_binding_a_lambda_of_the_body_alone_reads_gets_a_slot_and_one_nothing_reads_none() {
    let module = translated(
        "quiet = 5\nn = 1\nlet f = () => n\nm = 2\nfn g()\n    return m\n? f()\n? g()\n",
    );
    let slots: Vec<String> = module
        .slots
        .iter()
        .map(|slot| slot.name.to_string())
        .collect();
    assert_eq!(slots, ["$global.m", "$global.n"], "no slot for `quiet`");
    let ops = body(&module);
    for stored in ["store.box $global.m", "store.box $global.n"] {
        assert!(ops.iter().any(|line| line.starts_with(stored)), "{ops:?}");
    }
    assert!(!ops.iter().any(|line| line.contains("quiet")), "{ops:?}");
    let lambda = module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "<lambda 3:9>")
        .expect("the lifted lambda");
    let text = print_function(lambda);
    assert!(
        text.contains(" = load.global $global.n -> dynamic @3:15")
            && text.contains(" = unbox %global.1 -> int"),
        "{text}"
    );
    let g = module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "g")
        .expect("the named function");
    let text = print_function(g);
    assert!(
        text.contains(" = load.global $global.m -> dynamic @6:12")
            && text.contains(" = unbox %global.1 -> int"),
        "{text}"
    );
}

/// A binding the module body defines after the lambda (B-52; T23): the
/// lifted function resolves it through the bindings of the file, its slot
/// is declared, and the module body stores it where it binds it — a call
/// before that store raises the undefined-name error through R41 at run
/// time, as a lambda inside a function does.
#[test]
fn a_lambda_of_the_module_body_reads_a_binding_defined_later_in_the_file() {
    let module = translated("let f = () => y\ny = 2\n? f()\n");
    let slots: Vec<String> = module
        .slots
        .iter()
        .map(|slot| slot.name.to_string())
        .collect();
    assert_eq!(slots, ["$global.y"]);
    assert!(
        body(&module)
            .iter()
            .any(|line| line.starts_with("store.box $global.y")),
        "the module body stores the binding where it binds it"
    );
    let lambda = module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "<lambda 1:9>")
        .expect("the lifted lambda");
    let text = print_function(lambda);
    assert!(
        text.contains(" = load.global $global.y -> dynamic @1:15")
            && text.contains(" = unbox %global.1 -> int")
            && !text.contains("closure.get"),
        "{text}"
    );
}
/// parameter of the lambda, nor a module-level binding of the body, nor a
/// function of the file — stays refused by name, with the text of a name a
/// function does not bind, at the read.
#[test]
fn a_lambda_of_the_module_body_that_reads_an_unknown_name_is_refused_by_name() {
    let diagnostic = refused("let f = () => q\n");
    assert_eq!(diagnostic.function, "module", "{diagnostic:?}");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (1, 15),
        "{diagnostic:?}"
    );
    assert_eq!(
        diagnostic.message, "`q`, which is neither a parameter nor a local of the function",
        "{diagnostic:?}"
    );
}

#[test]
fn a_lambda_with_a_default_value_is_admitted_and_another_annotation_is_refused_by_name() {
    // A default value is admitted (AZ-0167): the lambda has its helper of
    // default, which the call that omits the argument evaluates, and R13
    // receives the full positional list. `default_arguments.rs` binds it.
    let text = text("let f = (a, b = 10) => a + b\n? f(1)\n");
    assert!(
        text.contains("fn @<default of b in <lambda 1:9>>() -> int {"),
        "{text}"
    );
    assert!(
        text.contains(" = call @<default of b in <lambda 1:9>>() -> int"),
        "{text}"
    );
    assert!(text.contains(" = dyn.call %f1, ["), "{text}");
    let diagnostic = refused("let f = (a: foo) => a\n");
    assert!(
        diagnostic
            .message
            .contains(
                "a lambda whose parameter `a` is annotated with a type other than `int`, `float`, `bool`, `str`, `list`, `dict` and `function`"
            ),
        "{diagnostic:?}"
    );
}

#[test]
fn a_callback_that_is_not_a_function_is_boxed_and_a_value_that_is_no_list_is_refused_by_name() {
    // A callback that is not a function value is boxed for R38, which
    // refuses it before any element is read with the error 11: the rule of
    // the decision on F1, the same for `nums.map(5)` and `list.map(xs, 5)`,
    // as the recordings show (AZ-0121, slice 2).
    let module = translated("nums = [1]\n? nums.map(5)\n");
    assert!(print_module(&module).contains("list.map"), "{module:?}");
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

/// The lambda reads a function of the file: no capture. Its parameter is a
/// box of any kind (AZ-0066, TYPES-23): given to the `int` parameter of a
/// direct call, the verifier admits the box and the lowering unboxes it
/// through R16 at the call site (the decision on F7).
#[test]
fn a_lambda_may_call_a_function_of_the_file() {
    let module = translated("fn double(x)\n    return x * 2\n? [1, 2].map(x => double(x) + 1)\n");
    let lambda = module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "<lambda 3:14>")
        .expect("the lifted lambda");
    let text = print_function(lambda);
    assert!(text.contains(" = call @double(%x.p) -> int"), "{text}");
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

/// AZ-0149 (F-4 of the review of BACKEND-77): an argument of a call through
/// a function value that is a box already crosses as it is, a list, a dict
/// or a function value, the way `store.box` stores one. Before, the
/// translation boxed it a second time and the verifier refused the module:
/// `box takes int, float, bool, str or none for operand 1 and got dynamic`
/// (R5). A scalar argument is boxed as before.
#[test]
fn an_argument_that_is_a_box_already_crosses_a_call_through_a_value_as_it_is() {
    let printed = text("fn f(ys: list)\n    return len(ys)\ng = f\n? g([3, 4])\n");
    assert!(
        printed.contains(" = list.new [%t3, %t5] -> dynamic"),
        "{printed}"
    );
    assert!(
        printed.contains(" = dyn.call %f1, [%t6] -> dynamic"),
        "{printed}"
    );
    assert!(!printed.contains("box %t6"), "{printed}");
    // The two elements of the literal are scalars: boxed for the list alone.
    assert_eq!(printed.matches(" = box ").count(), 2, "{printed}");

    let printed = text("fn f(d: dict)\n    return len(d)\nlet g = f\n? g({1: 2})\n");
    assert!(
        printed.contains(" = dict.new [%t3], [%t5] -> dynamic"),
        "{printed}"
    );
    assert!(
        printed.contains(" = dyn.call %f1, [%t6] -> dynamic"),
        "{printed}"
    );
    assert!(!printed.contains("box %t6"), "{printed}");

    let printed =
        text("fn f(h)\n    return h(1)\nfn double(x)\n    return x * 2\nlet g = f\n? g(double)\n");
    assert!(
        printed.contains(" = fn.ref @double -> function"),
        "{printed}"
    );
    assert!(
        printed.contains(" = dyn.call %f1, [%f2] -> dynamic"),
        "{printed}"
    );
    assert!(!printed.contains("box %f2"), "{printed}");

    // A scalar argument is boxed for the call, as before.
    let printed = text("fn f(x)\n    return x\nlet g = f\n? g(1)\n");
    assert!(printed.contains(" = box %k2 -> dynamic"), "{printed}");
    assert!(
        printed.contains(" = dyn.call %f1, [%t3] -> dynamic"),
        "{printed}"
    );
}

/// AZ-0348 (F2 of LANG-B16; the decision (B-57)): the module body calls
/// through a value the lambda a function returns, and that lambda reads a
/// module-level binding — `let h = g()` then `? h()`. The pass that settles
/// the bindings translates the body before the result of `g` is stated, so
/// `h()` is refused there; the refusal used to refuse the whole body, and
/// every function of the file lost the bindings. Now the pass publishes the
/// bindings the statements that translate state (`n`, `h`), `g` states its
/// result, and the body translates on the next pass: `h` holds the function
/// value of the lifted lambda, which reads the slot of `n` at its call.
#[test]
fn the_body_calls_through_a_value_a_lambda_a_function_returns_that_reads_a_binding() {
    let module = translated("n = 1\nfn g()\n    return () => n\nlet h = g()\n? h()\n");
    let slots: Vec<String> = module
        .slots
        .iter()
        .map(|slot| slot.name.to_string())
        .collect();
    assert_eq!(
        slots,
        ["$global.n"],
        "the slot of the binding the lambda reads"
    );
    let names: Vec<&str> = module
        .functions
        .iter()
        .map(|function| function.name.as_str())
        .collect();
    assert_eq!(names, ["g", "<lambda 3:12>", "module"], "{names:?}");
    let lambda = module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "<lambda 3:12>")
        .expect("the lifted lambda");
    let text = print_function(lambda);
    assert!(
        text.contains(" = load.global $global.n -> dynamic") && text.contains(" = unbox "),
        "{text}"
    );
    assert!(!text.contains("closure.get"), "{text}");
    let g = module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "g")
        .expect("the function returns the lambda");
    assert_eq!(g.result, Type::Function, "{g:?}");
    // The body calls the function value `h` holds, as the value of `g()`.
    let ops = body(&module);
    assert!(
        ops.iter()
            .any(|line| line.ends_with(" = call @g() -> function")),
        "{ops:?}"
    );
    assert!(
        ops.iter()
            .any(|line| line.contains(" = dyn.call ") && line.ends_with(", [] -> dynamic")),
        "{ops:?}"
    );
}

/// AZ-0348: the default value of a parameter of a lambda of the module body
/// reads a module-level binding. The helper of the default is a function of
/// the module, like the lifted lambda: it reads the slot of the binding at
/// its call, as a read in the body of the lambda does, and is not refused
/// while the pass that settles the bindings translates the body.
#[test]
fn a_lambda_of_the_module_body_whose_default_reads_a_binding_translates() {
    let module = translated("n = 1\nlet f = (a, b = n) => a + b\n? f(1)\n");
    let slots: Vec<String> = module
        .slots
        .iter()
        .map(|slot| slot.name.to_string())
        .collect();
    assert_eq!(
        slots,
        ["$global.n"],
        "the slot of the binding the default reads"
    );
    let helper = module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "<default of b in <lambda 2:9>>")
        .expect("the helper of the default is a function of the module");
    assert_eq!(helper.result, Type::Int, "{helper:?}");
    let text = print_function(helper);
    assert!(
        text.contains(" = load.global $global.n -> dynamic") && text.contains(" = unbox "),
        "{text}"
    );
    // The call that omits the argument evaluates the default through its
    // helper; the lambda is lifted, and the call goes through its value.
    let ops = body(&module);
    assert!(
        ops.iter()
            .any(|line| line.ends_with(" = call @<default of b in <lambda 2:9>>() -> int")),
        "{ops:?}"
    );
    assert!(
        ops.iter()
            .any(|line| line.contains(" = dyn.call ") && line.contains(", [%")),
        "{ops:?}"
    );
}

/// The binding that settles the mechanism (B-57): the type of a binding is
/// the one the module body states, never a `dynamic` typed before the body
/// states it — with `s` typed `dynamic` the string analysis refuses
/// `s + "c"` inside a top-level lambda. The lambda reads the slot of `s` as
/// the string box it holds, and the concatenation translates.
#[test]
fn a_concatenation_in_a_lambda_of_the_module_body_translates_with_the_binding_typed_str() {
    let module = translated("s = \"ab\"\nlet f = () => s + \"c\"\n? f()\n");
    let lambda = module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "<lambda 2:9>")
        .expect("the lifted lambda");
    let text = print_function(lambda);
    assert!(
        text.contains(" = load.global $global.s -> dynamic") && !text.contains(" = unbox "),
        "{text}"
    );
    assert!(
        print_module(&module).contains(" = dyn.binop "),
        "{module:?}"
    );
}

/// AZ-0348 (B-57): a body refused for its own sake keeps its diagnostic,
/// alone, and the functions of the file keep the bindings the statements
/// that translate state — before the refused statement and after it. Before,
/// the refusal of the body in the pass that settles the bindings published
/// no binding, and `f` was refused too for the two names it reads.
#[test]
fn a_body_refused_for_its_own_sake_keeps_its_diagnostic_and_the_functions_keep_their_bindings() {
    let source = "n = 1\n? g()()\nm = 2\nfn f()\n    return n + m\n";
    let diagnostics = translate_module(
        &azro_parser::parse(source).expect("the source parses"),
        "program",
        source,
    )
    .expect_err("the body is refused");
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    let diagnostic = &diagnostics[0];
    assert_eq!(diagnostic.function, "module", "{diagnostic:?}");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (2, 3),
        "{diagnostic:?}"
    );
    // Since AZ-0351 the inner call `g()` is translated first, and its own
    // refusal is the cause: no function of the file is named `g`.
    assert_eq!(
        diagnostic.message, "a call of `g`, which is not a function of the file",
        "{diagnostic:?}"
    );
}

/// The statement the settling pass leaves out is the one it refused, where
/// it stands (AZ-0348): a call through the local inside an `if` is refused
/// while the result of `g` is open, left out of the block alone, and
/// translated on the next pass; a statement refused for good inside a block
/// leaves the diagnostic of the body alone, and the function reads the
/// bindings stated around the block.
#[test]
fn the_statement_left_out_of_the_settling_pass_is_the_one_refused_inside_its_block() {
    let module =
        translated("n = 1\nfn g()\n    return () => n\nlet h = g()\nif n > 0\n    ? h()\n");
    let slots: Vec<String> = module
        .slots
        .iter()
        .map(|slot| slot.name.to_string())
        .collect();
    assert_eq!(slots, ["$global.n"], "{module:?}");
    assert!(print_module(&module).contains(" = dyn.call "), "{module:?}");

    let source = "n = 1\nif n > 0\n    ? g()()\nm = 2\nfn f()\n    return n + m\n";
    let diagnostics = translate_module(
        &azro_parser::parse(source).expect("the source parses"),
        "program",
        source,
    )
    .expect_err("the body is refused");
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    assert_eq!(diagnostics[0].function, "module", "{diagnostics:?}");
    assert_eq!(
        (diagnostics[0].line, diagnostics[0].column),
        (3, 7),
        "{diagnostics:?}"
    );
}

/// AZ-0351 (B-61): a call through the result of a call is the two-step form
/// `let h = g()` then `? h()` without its binding. The inner call translates
/// as the `let` translates its value (`call @g -> function`), and the
/// function value it gives is called through a `dyn.call` on that value
/// alone: no slot and no binding; the lifted lambda reads the slot of `n` at
/// its call. Inside a function the same two instructions translate.
#[test]
fn a_call_through_the_result_of_a_call_is_the_two_step_form_without_its_binding() {
    let module = translated("n = 1\nfn g()\n    return () => n\nn = 2\n? g()()\n");
    let slots: Vec<String> = module
        .slots
        .iter()
        .map(|slot| slot.name.to_string())
        .collect();
    assert_eq!(
        slots,
        ["$global.n"],
        "the slot of the binding the lambda reads, and no other"
    );
    let ops = body(&module);
    let value = ops
        .iter()
        .find(|line| line.ends_with(" = call @g() -> function"))
        .and_then(|line| line.split_whitespace().next())
        .expect("the inner call gives the function value");
    assert!(
        ops.iter()
            .any(|line| line.ends_with(&format!(" = dyn.call {value}, [] -> dynamic"))),
        "{ops:?}"
    );
    // The stores of the body are those of the binding `n` alone: the
    // function value `g()` gives is never bound.
    assert!(
        ops.iter()
            .all(|line| !line.starts_with("store.box") || line.starts_with("store.box $global.n,")),
        "{ops:?}"
    );

    let module = translated("n = 1\nfn g()\n    return () => n\nfn f()\n    return g()()\n? f()\n");
    let f = module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "f")
        .expect("the function calls through the result of `g()`");
    let text = print_function(f);
    let value = text
        .lines()
        .find(|line| line.contains(" = call @g() -> function"))
        .and_then(|line| line.split_whitespace().next())
        .expect("the inner call inside the function");
    assert!(
        text.contains(&format!(" = dyn.call {value}, [] -> dynamic")),
        "{text}"
    );
}

/// AZ-0351 (B-61): a call through the result of a call that gives no
/// function value stays refused by name, with the type the inner call gives.
#[test]
fn a_call_through_the_result_of_a_call_that_is_no_function_is_refused_by_name() {
    let diagnostic = refused("fn f()\n    return 1\n? f()()\n");
    assert_eq!(diagnostic.function, "module", "{diagnostic:?}");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (3, 3),
        "{diagnostic:?}"
    );
    assert_eq!(
        diagnostic.message, "a call through the result of `f()`, which is an `int`",
        "{diagnostic:?}"
    );
}

/// The number of positional arguments of the `dyn.call` line `line`, whose
/// arguments stand between `[` and `]`.
fn dyn_call_args(line: &str) -> Option<usize> {
    let args = line.split_once(" = dyn.call ")?.1;
    let args = args.split_once('[')?.1;
    let args = args.split_once(']')?.0;
    Some(if args.is_empty() {
        0
    } else {
        args.split(',').count()
    })
}

/// AZ-0357 (B-71): a function whose every `return` is one lambda publishes
/// that lambda as the signature of its result. A call through the result of
/// a call of it binds its arguments by that signature: the keyword argument
/// `a = 3` binds its parameter by name, and R13 receives it in position,
/// where it was refused as `a call with keyword arguments`.
#[test]
fn a_call_through_the_result_of_a_call_binds_a_keyword_argument_by_the_lambda_returned() {
    let source = "n = 1\nfn g()\n    return (a) => a + n\n? g()(a = 3)\n";
    let ops = body(&translated(source));
    let callee = ops
        .iter()
        .find(|line| line.ends_with(" = call @g() -> function"))
        .and_then(|line| line.split_whitespace().next())
        .expect("the inner call gives the function value");
    let call = ops
        .iter()
        .find(|line| line.contains(&format!("dyn.call {callee}, [")))
        .unwrap_or_else(|| panic!("the call through the result of `g()`: {ops:?}"));
    assert_eq!(dyn_call_args(call), Some(1), "{ops:?}");
    // The lambda is the one `g` returns, and no other function is lifted.
    let module = translated(source);
    let names: Vec<&str> = module
        .functions
        .iter()
        .map(|function| function.name.as_str())
        .collect();
    assert_eq!(names.len(), 3, "{names:?}");
    assert!(names[1].starts_with("<lambda 3:"), "{names:?}");
}

/// AZ-0357 (B-71): a default of the lambda returned binds too: `g()(1)`
/// evaluates the default of `b` by its helper and hands R13 the full
/// positional list, as a module-level binding holding the lambda does.
#[test]
fn a_call_through_the_result_of_a_call_binds_a_default_of_the_lambda_returned() {
    let module = translated("fn g()\n    return (a, b = 10) => a + b\n? g()(1)\n");
    let ops = body(&module);
    let callee = ops
        .iter()
        .find(|line| line.ends_with(" = call @g() -> function"))
        .and_then(|line| line.split_whitespace().next())
        .expect("the inner call gives the function value");
    let call = ops
        .iter()
        .find(|line| line.contains(&format!("dyn.call {callee}, [")))
        .unwrap_or_else(|| panic!("the call through the result of `g()`: {ops:?}"));
    assert_eq!(dyn_call_args(call), Some(2), "{ops:?}");
    let helper = module
        .functions
        .iter()
        .find(|function| {
            function
                .name
                .as_str()
                .starts_with("<default of b in <lambda ")
        })
        .expect("the helper of the default of `b`");
    assert!(
        ops.iter()
            .any(|line| line.ends_with(&format!(" = call @{}() -> int", helper.name.as_str()))),
        "{ops:?}"
    );
}

/// AZ-0357 (B-71): a function whose every `return` is one named function
/// of the file publishes it, and a call through the result of a call of it
/// is the direct call of that function: `g()` is evaluated, then `f` is
/// called with its arguments bound by its signature — no `dyn.call`.
#[test]
fn a_call_through_the_result_of_a_call_of_a_function_returning_a_named_function_calls_it_directly()
{
    let module =
        translated("fn f(a)\n    return a + 1\nfn g()\n    return f\n? g()(2)\n? g()(a = 2)\n");
    let ops = body(&module);
    assert!(
        ops.iter()
            .any(|line| line.ends_with(" = call @g() -> function")),
        "{ops:?}"
    );
    let direct: Vec<&String> = ops
        .iter()
        .filter(|line| line.contains(" = call @f("))
        .collect();
    assert_eq!(direct.len(), 2, "one direct call of `f` per call: {ops:?}");
    assert!(
        direct
            .iter()
            .all(|line| line.ends_with(") -> int") && !line.contains(',')),
        "{ops:?}"
    );
    assert!(
        ops.iter().all(|line| !line.contains("dyn.call")),
        "no call through a function value: {ops:?}"
    );
    // Inside a function the same two calls translate.
    let module = translated(
        "fn f(a)\n    return a + 1\nfn g()\n    return f\nfn h()\n    return g()(2) + g()(a = 2)\n? h()\n",
    );
    let h = module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "h")
        .expect("the function calls through the result of `g()`");
    let text = print_function(h);
    assert!(text.contains(" = call @g() -> function"), "{text}");
    assert_eq!(text.matches(" = call @f(").count(), 2, "{text}");
    assert!(!text.contains("dyn.call"), "{text}");
}

/// AZ-0357 (B-71): a function whose returns differ keeps `dyn.call` as
/// before: the two named functions it may return are not one signature, so
/// R13 receives the positional arguments alone and a keyword argument is
/// refused by name.
#[test]
fn a_function_with_two_different_returns_keeps_the_call_through_its_result_dynamic() {
    let module = translated(
        "fn f(a)\n    return a + 1\nfn h(a)\n    return a * 2\nfn g(c)\n    if c > 0\n        return f\n    return h\n? g(1)(3)\n",
    );
    let ops = body(&module);
    let callee = ops
        .iter()
        .find(|line| line.contains(" = call @g(") && line.ends_with(") -> function"))
        .and_then(|line| line.split_whitespace().next())
        .expect("the inner call gives the function value");
    let call = ops
        .iter()
        .find(|line| line.contains(&format!("dyn.call {callee}, [")))
        .unwrap_or_else(|| panic!("the call through the result of `g()`: {ops:?}"));
    assert_eq!(dyn_call_args(call), Some(1), "{ops:?}");
    assert!(
        ops.iter()
            .all(|line| !line.contains(" = call @f(") && !line.contains(" = call @h(")),
        "{ops:?}"
    );
    let diagnostic = refused(
        "fn f(a)\n    return a + 1\nfn h(a)\n    return a * 2\nfn g(c)\n    if c > 0\n        return f\n    return h\n? g(1)(a = 3)\n",
    );
    assert_eq!(
        diagnostic.message, "a call with keyword arguments",
        "{diagnostic:?}"
    );
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (9, 3),
        "{diagnostic:?}"
    );
}

/// AZ-0357 (B-71): a `return` that is a call, a parameter or a local names
/// no function for the translation, although the value may be one: the call
/// through the result keeps `dyn.call` with the positional arguments alone,
/// and a keyword argument stays refused. (A value of a module-level binding
/// is read as a box of `dynamic` type, so a function returning one has no
/// `function` result and the call through it is refused as before.)
#[test]
fn a_return_that_is_a_call_a_parameter_or_a_local_keeps_the_call_dynamic() {
    for source in [
        "fn f(a)\n    return a\nfn h()\n    return f\nfn g()\n    return h()\n? g()(1)\n",
        "fn f(a)\n    return a\nfn g(p, c)\n    if c > 0\n        p(0)\n    return p\n? g(f, 1)(1)\n",
        "fn f(a)\n    return a\nfn g()\n    let h = f\n    return h\n? g()(1)\n",
    ] {
        let module = translated(source);
        let ops = body(&module);
        let call = ops
            .iter()
            .find(|line| line.contains(" = dyn.call "))
            .unwrap_or_else(|| panic!("{source}\n{ops:?}"));
        assert_eq!(dyn_call_args(call), Some(1), "{source}\n{ops:?}");
        assert!(
            !ops.iter().any(|line| line.contains(" = call @f(")),
            "{source}\n{ops:?}"
        );
    }
    for source in [
        "fn f(a)\n    return a\nfn h()\n    return f\nfn g()\n    return h()\n? g()(a = 1)\n",
        "fn f(a)\n    return a\nfn g(p, c)\n    if c > 0\n        p(0)\n    return p\n? g(f, 1)(a = 1)\n",
        "fn f(a)\n    return a\nfn g()\n    let h = f\n    return h\n? g()(a = 1)\n",
    ] {
        let diagnostic = refused(source);
        assert_eq!(
            diagnostic.message, "a call with keyword arguments",
            "{source}\n{diagnostic:?}"
        );
    }
}

/// AZ-0357 (B-71): the direct call of the named function refuses by its
/// signature, as a call of `f` written directly does: the refusal names `f`.
#[test]
fn a_direct_call_through_the_result_of_a_call_refuses_by_the_signature_of_the_function() {
    let diagnostic = refused("fn f(a)\n    return a\nfn g()\n    return f\n? g()(1, 2)\n");
    assert_eq!(diagnostic.function, "module", "{diagnostic:?}");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (5, 3),
        "{diagnostic:?}"
    );
    assert_eq!(
        diagnostic.message, "a call of `f` with 2 arguments, which takes 1",
        "{diagnostic:?}"
    );
    let diagnostic = refused("fn f(a)\n    return a\nfn g()\n    return f\n? g()(x = 1)\n");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (5, 11),
        "{diagnostic:?}"
    );
    assert_eq!(
        diagnostic.message,
        "a call of `f` whose keyword argument `x` names no parameter: f() got an unexpected \
         keyword argument 'x'",
        "{diagnostic:?}"
    );
}

/// AZ-0357 (B-71): the value of a call of such a function names the
/// function it holds, as a `fn.ref` does, so a binding that receives the
/// result binds the calls through it by the signature (AZ-0167): the
/// two-step form `let h = g()` then `? h(1)` evaluates the default.
#[test]
fn a_binding_that_receives_the_result_of_a_call_binds_the_calls_through_it() {
    let module = translated("fn g()\n    return (a, b = 10) => a + b\nlet h = g()\n? h(1)\n");
    let ops = body(&module);
    let call = ops
        .iter()
        .find(|line| line.contains(" = dyn.call "))
        .unwrap_or_else(|| panic!("the call through the binding: {ops:?}"));
    assert_eq!(dyn_call_args(call), Some(2), "{ops:?}");
    assert!(
        module.functions.iter().any(|function| function
            .name
            .as_str()
            .starts_with("<default of b in <lambda ")),
        "{module:?}"
    );
}

/// AZ-0357 (B-71): the four programs of the native test
/// `azro-cli/tests/signature_of_a_call_result.rs` translate and pass the
/// verifier of the Typed IR, each with the form it runs: the keyword argument
/// and the default of the lambda in position, the named function called
/// directly, and two named functions returned called through `dyn.call`.
#[test]
fn the_programs_of_the_native_signature_of_a_call_result_test_translate_and_verify() {
    let ops = body(&translated(
        "n = 2\nfn g()\n    return (a) => a + n\n? g()(a = 3)\n",
    ));
    assert!(
        ops.iter().any(|line| dyn_call_args(line) == Some(1)),
        "{ops:?}"
    );
    let ops = body(&translated(
        "fn g()\n    return (a, b = 10) => a + b\n? g()(1)\n? g()(b = 5, a = 1)\n",
    ));
    assert_eq!(
        ops.iter()
            .filter(|line| dyn_call_args(line) == Some(2))
            .count(),
        2,
        "{ops:?}"
    );
    let ops = body(&translated(
        "fn f(a)\n    return a + 1\nfn g()\n    return f\n? g()(2)\n? g()(a = 2)\n",
    ));
    assert_eq!(
        ops.iter()
            .filter(|line| line.contains(" = call @f("))
            .count(),
        2,
        "{ops:?}"
    );
    assert!(
        ops.iter().all(|line| dyn_call_args(line).is_none()),
        "{ops:?}"
    );
    let ops = body(&translated(
        "fn f(a)\n    return a + 1\nfn h(a)\n    return a * 2\nfn g(c)\n    if c > 0\n        return f\n    \
         return h\n? g(1)(3)\n? g(0)(3)\n",
    ));
    assert_eq!(
        ops.iter()
            .filter(|line| dyn_call_args(line) == Some(1))
            .count(),
        2,
        "{ops:?}"
    );
}

/// AZ-0363 (F1 of LANG-B24; the decision (B-57)): the module body calls,
/// through a value naming it, a lambda defined inside a function whose
/// default reads a module-level binding — `let h = g()` then `? h(1)`. The
/// call through `h` binds the default by the signature of the lambda
/// (AZ-0357), and the helper of the default is a function of the module that
/// reads the slot of the binding at its call, as the helper of a lambda of
/// the module body does. Before, the pass that settles the bindings was
/// refused with the span of the default, inside the definition of `g`: no
/// statement of the body holds that span, so no binding was published and
/// the body was refused with "`n`, which is neither a parameter nor a local
/// of the function". Now a refusal of a statement of the module body that
/// stands outside the statement stands at the statement, the pass leaves the
/// call out alone, and the other statements state their bindings. A function
/// of the file that reads the binding keeps it.
#[test]
fn the_body_calls_through_a_value_a_lambda_a_function_returns_whose_default_reads_a_binding() {
    let definition = "fn g()\n    return (a, b = n) => a + b\n";
    let through_value = format!("n = 2\n{definition}let h = g()\n? h(1)\n");
    for source in [
        through_value.as_str(),
        // The one-step form.
        &format!("n = 2\n{definition}? g()(1)\n"),
        // The call inside a block of the module body: the statement of the
        // block is left out alone.
        &format!("n = 2\n{definition}let h = g()\nif n > 0\n    ? h(1)\n"),
        // A function of the file reads the binding beside the call.
        &format!("{through_value}fn k()\n    return n * 10\n? k()\n"),
    ] {
        let module = translated(source);
        let slots: Vec<String> = module
            .slots
            .iter()
            .map(|slot| slot.name.to_string())
            .collect();
        assert_eq!(slots, ["$global.n"], "{source}");
        let names: Vec<&str> = module
            .functions
            .iter()
            .map(|function| function.name.as_str())
            .collect();
        for name in [
            "g",
            "<lambda 3:12>",
            "<default of b in <lambda 3:12>>",
            "module",
        ] {
            assert!(names.contains(&name), "{name} in {names:?}");
        }
        let helper = module
            .functions
            .iter()
            .find(|function| function.name.as_str() == "<default of b in <lambda 3:12>>")
            .expect("the helper of the default is a function of the module");
        assert_eq!(helper.result, Type::Int, "{helper:?}");
        let text = print_function(helper);
        assert!(
            text.contains(" = load.global $global.n -> dynamic") && text.contains(" = unbox "),
            "{text}"
        );
        // The call that omits the argument evaluates the default through its
        // helper, and receives the full positional list: the lines of every
        // block of the module body, since the call may stand in a block.
        let printed = print_function(
            module
                .functions
                .iter()
                .find(|function| function.name.as_str() == "module")
                .expect("the module body"),
        );
        let ops: Vec<String> = printed
            .lines()
            .filter(|line| {
                line.trim_start().starts_with('%') || line.trim_start().starts_with("store.")
            })
            .map(|line| {
                line.trim_end()
                    .rsplit_once(' ')
                    .map_or_else(String::new, |(head, _)| head.trim().to_owned())
            })
            .collect();
        let calls_bound = ops
            .iter()
            .filter(|line| dyn_call_args(line) == Some(2))
            .count();
        assert_eq!(calls_bound, 1, "{source}\n{ops:?}");
        assert!(
            ops.iter()
                .any(|line| line.ends_with(" = call @<default of b in <lambda 3:12>>() -> int")),
            "{source}\n{ops:?}"
        );
        // The module body stores the binding the helper reads.
        assert!(
            ops.iter()
                .any(|line| line.starts_with("store.box $global.n")),
            "{source}\n{ops:?}"
        );
    }
    // The function of the file reads the binding through its slot.
    let module = translated(&format!(
        "n = 2\n{definition}let h = g()\n? h(1)\nfn k()\n    return n * 10\n? k()\n"
    ));
    let k = module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "k")
        .expect("the function reads the binding");
    assert!(
        print_function(k).contains(" = load.global $global.n -> dynamic"),
        "{k:?}"
    );
    // A named function whose default reads the binding, called from the
    // module body: its helper is translated at the call the same way, and
    // the module body keeps its bindings.
    let module = translated("n = 2\nfn f(a, b = n)\n    return a + b\n? f(1)\n? n\n");
    let slots: Vec<String> = module
        .slots
        .iter()
        .map(|slot| slot.name.to_string())
        .collect();
    assert_eq!(slots, ["$global.n"], "{module:?}");
    let helper = module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "<default of b in f>")
        .expect("the helper of the default is a function of the module");
    assert!(
        print_function(helper).contains(" = load.global $global.n -> dynamic"),
        "{helper:?}"
    );
    // The program of the native test `default_of_a_lambda_returned.rs`
    // that rebinds the binding: each call that omits the argument evaluates
    // the default, and the rebinding is stored into the slot.
    let module = translated(
        "n = 2\nfn g()\n    return (a, b = n) => a + b\nlet h = g()\n? h(1)\nn = 5\n? h(1)\n? \
         h(1, 10)\n",
    );
    let printed = print_function(
        module
            .functions
            .iter()
            .find(|function| function.name.as_str() == "module")
            .expect("the module body"),
    );
    let lines: Vec<&str> = printed.lines().map(str::trim).collect();
    assert_eq!(
        lines
            .iter()
            .filter(|line| line.starts_with("store.box $global.n"))
            .count(),
        2,
        "{printed}"
    );
    assert_eq!(
        lines
            .iter()
            .filter(|line| line.contains(" = call @<default of b in <lambda 3:12>>()"))
            .count(),
        2,
        "{printed}"
    );
    assert_eq!(
        lines
            .iter()
            .filter(|line| dyn_call_args(line) == Some(2))
            .count(),
        3,
        "{printed}"
    );
}

/// AZ-0363: a default that reads a name that is neither a parameter nor a
/// module-level binding stays refused, with the text that names the cause,
/// at the statement of the module body that needs it (the call `? h(1)`),
/// where a default of another type is refused. Before, the refusal of the
/// module body stood at the default, inside the definition of the function
/// the lambda was written in.
#[test]
fn a_default_of_a_lambda_returned_that_reads_an_unknown_name_is_refused_by_name_at_the_call() {
    let source = "n = 2\nfn g()\n    return (a, b = q) => a + b\nlet h = g()\n? h(1)\n";
    let diagnostics = translate_module(
        &azro_parser::parse(source).expect("the source parses"),
        "program",
        source,
    )
    .expect_err("the body is refused");
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    let diagnostic = &diagnostics[0];
    assert_eq!(diagnostic.function, "module", "{diagnostic:?}");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (5, 1),
        "{diagnostic:?}"
    );
    assert_eq!(
        diagnostic.message, "`q`, which is neither a parameter nor a local of the function",
        "{diagnostic:?}"
    );
}
