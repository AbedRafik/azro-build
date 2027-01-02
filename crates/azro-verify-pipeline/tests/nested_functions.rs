//! A function defined inside a function (AZ-0168, the decision (529)): it is
//! built as a capturing function value is. A nested function that reads a
//! parameter or a local of its enclosing function lifts into a function of
//! the module `@<fn name L:C>` whose environment precedes its parameters,
//! and the locals it reads are captured by value where the definition
//! stands, through the `fn.closure` that is the value of the definition; a
//! nested function that reads nothing of the enclosing function is `fn.ref`
//! of its lifted function, as a lambda without captures is. The name is
//! bound in the enclosing function, so a call of it is a call through a
//! value (`dyn.call`). A name the nested function binds is its own local
//! (the interpreter defines it in the scope of the call), never a capture.
//! The recursion follows the rule of a lambda, which refuses it. Every
//! refusal is by name at its position.

use azro_analysis::Edition;
use azro_ir::Type;
use azro_ir::printer::print_function;
use azro_ir::verify::verify_module;
use azro_verify_pipeline::{TranslationDiagnostic, translate_module, verify_module as gate};

/// The module `source` translates to, which must pass the verifier of the
/// Typed IR.
fn translated(source: &str) -> azro_ir::Module {
    let ast = azro_parser::parse(source).expect("the source parses");
    let module = translate_module(&ast, "program", source)
        .unwrap_or_else(|diagnostics| panic!("refused: {diagnostics:?}"));
    verify_module(&module).expect("the module passes the verifier");
    module
}

fn text(source: &str) -> String {
    azro_ir::printer::print_module(&translated(source))
}

/// The function `name` of the module `source`, printed beside its Typed IR.
fn function(source: &str, name: &str) -> (azro_ir::Function, String) {
    let module = translated(source);
    let function = module
        .functions
        .iter()
        .find(|function| function.name.as_str() == name)
        .unwrap_or_else(|| panic!("{name} is not a function of the module"));
    (function.clone(), print_function(function))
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

/// The first refusal of `source`: the diagnostic names `construct` and
/// stands in `function` at `line`:`column` (from 1).
fn refused_at(source: &str, function: &str, construct: &str, line: u32, column: u32) {
    let diagnostic = refused(source);
    assert!(
        diagnostic.message.contains(construct),
        "{construct:?} is not named by {:?} at {}:{}",
        diagnostic.message,
        diagnostic.line,
        diagnostic.column
    );
    assert_eq!(diagnostic.function, function, "{construct:?}");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (line, column),
        "{construct:?}"
    );
}

const CASE: &str = include_str!("../../azro-cli/tests/compat/L0/syntax_nested_functions.az");

/// The corpus case `syntax_nested_functions`: `outer()` defines `base` and
/// `inner`, which reads it. The lifted function takes its environment first;
/// the captured local comes back through an `unbox` typed as it was; the
/// definition is `fn.closure` of the box of the local, read where the
/// definition stands; the call of the name is `dyn.call`.
#[test]
fn a_nested_function_that_reads_a_local_of_its_enclosing_function_captures_it_by_value() {
    let module = translated(CASE);
    let names: Vec<&str> = module
        .functions
        .iter()
        .map(|function| function.name.as_str())
        .collect();
    assert_eq!(
        names,
        vec!["outer", "<fn inner 4:5>", "module"],
        "{names:?}"
    );
    let (inner, printed) = function(CASE, "<fn inner 4:5>");
    assert_eq!(inner.params.len(), 1);
    assert_eq!(inner.params[0].name.as_str(), "<fn inner 4:5>.env");
    assert_eq!(inner.params[0].ty, Type::Function);
    assert_eq!(inner.result, Type::Int);
    assert!(
        printed.contains("fn @<fn inner 4:5>(%<fn inner 4:5>.env: function)"),
        "{printed}"
    );
    assert!(
        printed.contains(" = closure.get %<fn inner 4:5>.env, 0 -> dynamic @4:5"),
        "{printed}"
    );
    // The captured scalar is read back as the scalar it was.
    assert!(printed.contains(" = unbox %n"), "{printed}");
    assert!(printed.contains(" -> int @4:5"), "{printed}");
    assert!(printed.contains(" = iadd %c"), "{printed}");
    assert!(printed.contains("ret %t4 @5:9"), "{printed}");
    let (outer, printed) = function(CASE, "outer");
    // The enclosing function: the local is boxed for the environment where
    // the definition stands, the value is `fn.closure`, and the call of the
    // name goes through the value.
    assert!(printed.contains(" = box %k1 -> dynamic @4:5"), "{printed}");
    assert!(
        printed.contains(" = fn.closure @<fn inner 4:5>, [%t2] -> function @4:5"),
        "{printed}"
    );
    assert!(
        printed.contains(" = dyn.call %f3, [] -> dynamic @6:12"),
        "{printed}"
    );
    assert!(!printed.contains("fn.ref"), "{printed}");
    // A call through a value gives a value of `dynamic` type.
    assert_eq!(outer.result, Type::Dynamic);
    let printed = text(CASE);
    assert_eq!(printed.matches(" = fn.closure ").count(), 1, "{printed}");
}

/// A nested function that reads nothing of its enclosing function is `fn.ref`
/// of a function of the module, as a lambda without captures is: the lifted
/// function has no environment, its parameters are those of a named
/// function, and its result is the type of its `return` statements.
#[test]
fn a_nested_function_that_reads_nothing_of_its_enclosing_function_is_fn_ref() {
    let source = "fn outer(x)\n    fn double(y: int) -> int\n        return y * 2\n    return double(x) + 1\n? outer(3)\n";
    let module = translated(source);
    let names: Vec<&str> = module
        .functions
        .iter()
        .map(|function| function.name.as_str())
        .collect();
    assert_eq!(
        names,
        vec!["outer", "<fn double 2:5>", "module"],
        "{names:?}"
    );
    let (double, printed) = function(source, "<fn double 2:5>");
    assert_eq!(double.params.len(), 1);
    assert_eq!(double.params[0].name.as_str(), "y.p");
    assert_eq!(double.params[0].ty, Type::Int);
    assert_eq!(double.result, Type::Int);
    assert!(!printed.contains("closure.get"), "{printed}");
    assert!(printed.contains(" = imul %y.p"), "{printed}");
    let (_, printed) = function(source, "outer");
    assert!(
        printed.contains(" = fn.ref @<fn double 2:5> -> function @2:5"),
        "{printed}"
    );
    // A call of the name is a call through its value: the argument boxed,
    // the result `dynamic`, unboxed for the addition.
    assert!(
        printed.contains(" = box %x.p -> dynamic @4:19"),
        "{printed}"
    );
    assert!(
        printed.contains(" = dyn.call %f1, [%t2] -> dynamic @4:12"),
        "{printed}"
    );
    // The arithmetic on the box the call returns is dynamic (AZ-0354).
    assert!(printed.contains(" = dyn.binop AZOP_"), "{printed}");
    assert!(!printed.contains("unbox"), "{printed}");
    assert!(!printed.contains("fn.closure"), "{printed}");
    // A parameter without annotation of a named function is `int` (D0025);
    // the annotations `str`, `list` and `dict` and a result `list` are
    // admitted as they are for a function of the file, and a result `str` is
    // not: the signature of a function of the file.
    let source = "fn outer()\n    fn size(xs: list) -> int\n        return len(xs)\n    fn label(s: str)\n        return s\n    fn tail(xs: list) -> list\n        return xs\n    return size([1, 2])\n? outer()\n";
    let module = translated(source);
    let lifted: Vec<(usize, Type)> = module
        .functions
        .iter()
        .filter(|function| function.name.as_str().starts_with("<fn "))
        .map(|function| (function.params.len(), function.result.clone()))
        .collect();
    assert_eq!(
        lifted,
        vec![(1, Type::Int), (1, Type::Str), (1, Type::Dynamic)],
        "{lifted:?}"
    );
    let (_, printed) = function(source, "<fn label 4:5>");
    assert!(printed.contains("%s.p: str"), "{printed}");
    let (_, printed) = function(source, "<fn tail 6:5>");
    assert!(printed.contains("ret %xs.p @7:9"), "{printed}");
    translated(
        "fn outer()\n    fn label(s: str) -> str\n        return s\n    return label(\"a\")\nouter()\n",
    );
}

/// Two names are captured in the order of their names, each as a box where
/// the definition stands; a list is captured as the box it is; a name the
/// enclosing function binds after the definition is not seen: the value is
/// the one of the definition.
#[test]
fn the_names_are_captured_in_the_order_of_their_names_at_the_definition() {
    let source = "fn outer(a, b)\n    let c = a + b\n    fn inner()\n        return a + b + c\n    return inner()\n? outer(1, 2)\n";
    let (_, printed) = function(source, "outer");
    let creation = printed
        .lines()
        .find(|line| line.contains(" = fn.closure "))
        .expect("the creation of the environment");
    assert!(
        creation.contains(" = fn.closure @<fn inner 3:5>, [%t2, %t3, %t4] -> function @3:5"),
        "{creation}"
    );
    let (inner, printed) = function(source, "<fn inner 3:5>");
    assert_eq!(inner.params.len(), 1);
    for (index, name) in ["a", "b", "c"].iter().enumerate() {
        assert!(
            printed.contains(&format!(
                " = closure.get %<fn inner 3:5>.env, {index} -> dynamic @3:5"
            )),
            "{name}: {printed}"
        );
    }
    assert_eq!(printed.matches(" -> int @3:5").count(), 3, "{printed}");

    // A list the translation knows is captured as the box it is, and `len`
    // of it goes through R24 inside the nested function.
    let source = "fn outer()\n    xs = [1, 2, 3]\n    fn size()\n        return len(xs)\n    return size()\n? outer()\n";
    assert_eq!(translated(source).functions.len(), 3, "{source}");
    let (outer, _) = function(source, "outer");
    assert!(outer.result == Type::Dynamic);
    let (_, printed) = function(source, "<fn size 3:5>");
    assert!(
        printed.contains(" = list.len %n1 -> int @4:16"),
        "{printed}"
    );
    let printed = text(source);
    assert!(
        printed.contains(" = fn.closure @<fn size 3:5>, [%t7] -> function @3:5"),
        "{printed}"
    );
    assert_eq!(printed.matches(" = box ").count(), 3, "{printed}");

    // The value the definition meets: a change of the name in the enclosing
    // function afterwards is not seen (the capture is by value).
    let source = "fn outer()\n    base = 10\n    fn inner()\n        return base + 1\n    base = 100\n    return inner()\n? outer()\n";
    let printed = text(source);
    assert!(
        printed.contains(" = fn.closure @<fn inner 3:5>, [%t2] -> function @3:5"),
        "{printed}"
    );
    assert!(
        printed.contains(" = const.int 10 @2:12") && printed.contains(" = const.int 100 @5:12"),
        "{printed}"
    );
}

/// A module-level binding read inside a nested function is loaded there as
/// anywhere in a function; a local of the enclosing function that shadows it
/// is captured by value.
#[test]
fn a_module_level_binding_is_read_live_and_a_local_that_shadows_it_is_captured() {
    let source =
        "g = 5\nfn outer()\n    fn inner()\n        return g + 1\n    return inner()\n? outer()\n";
    let module = translated(source);
    assert!(
        module.functions.iter().any(
            |function| function.name.as_str() == "<fn inner 3:5>" && function.params.is_empty()
        ),
        "{module:?}"
    );
    let printed = text(source);
    assert!(
        printed.contains(" = load.global $global.g -> dynamic @4:16"),
        "{printed}"
    );
    assert!(!printed.contains("fn.closure"), "{printed}");

    let source = "g = 5\nfn outer()\n    g = 1\n    fn inner()\n        return g + 1\n    g = 2\n    return inner()\n? outer()\n";
    let (_, printed) = function(source, "<fn inner 4:5>");
    assert!(
        printed.contains(" = closure.get %<fn inner 4:5>.env, 0 -> dynamic @4:5"),
        "{printed}"
    );
    assert!(!printed.contains("load.global"), "{printed}");
}

/// A name the nested function binds is its own local, never a capture: the
/// interpreter defines it in the scope of the call. A loop variable named
/// as a local of the enclosing function binds as any other, and the
/// augmented assignment inside the nested function writes its own local.
#[test]
fn a_name_the_nested_function_binds_is_its_own_local_and_never_a_capture() {
    let source = "fn outer(s)\n    fn total(xs: list)\n        s = 0\n        for x in xs\n            s += x\n        return s\n    return total([1, 2, 3]) + s\n? outer(9)\n";
    let (total, printed) = function(source, "<fn total 2:5>");
    // The lifted function has its parameter alone: no environment.
    assert_eq!(total.params.len(), 1, "{total:?}");
    assert_eq!(total.params[0].name.as_str(), "xs.p");
    assert!(!printed.contains("closure.get"), "{printed}");
    // `s` is a local of the lifted function, carried by the loop.
    assert!(printed.contains("b1("), "{printed}");
    assert!(printed.contains(" = list.get %xs.p"), "{printed}");
    assert!(printed.contains(" = dyn.binop AZOP_ADD "), "{printed}");
    assert!(!printed.contains("iadd %s."), "{printed}");
    // The enclosing function still holds its own `s` after the call.
    let (_, printed) = function(source, "outer");
    // The result of the call is a box and `s` an `int` parameter: the box of
    // `s` beside it, then the dynamic addition (AZ-0354).
    assert!(
        printed.contains(" = box %s.p -> dynamic @7:12")
            && printed.contains(" = dyn.binop AZOP_ADD %t9, %t10 -> dynamic @7:12"),
        "{printed}"
    );
    assert!(
        printed.contains(" = fn.ref @<fn total 2:5> -> function @2:5"),
        "{printed}"
    );

    // The same for `let`, a destructuring and a nested definition of its own.
    let source = "fn outer(p)\n    fn inner(q)\n        let p = q + 1\n        return p\n    return inner(1)\n? outer(5)\n";
    let printed = text(source);
    assert!(
        printed.contains(" = fn.ref @<fn inner 2:5> -> function @2:5"),
        "{printed}"
    );
    assert!(!printed.contains("fn.closure"), "{printed}");
}

/// A read of a name the nested function binds before its binding is refused
/// where it stands, as a name the function does not bind: the interpreter
/// would read the local of the enclosing function, and the nested function
/// receives the locals it reads by value.
#[test]
fn a_read_before_its_binding_inside_the_nested_function_is_refused_where_it_stands() {
    refused_at(
        "fn outer()\n    base = 10\n    fn inner()\n        ? base\n        base = 5\n    inner()\nouter()\n",
        "outer",
        "`base`, which is neither a parameter nor a local of the function",
        4,
        11,
    );
    // The diagnostic names the function of the file the definition stands in.
    assert_eq!(
        refused(
            "fn outer()\n    base = 10\n    fn inner()\n        ? base\n        base = 5\n    inner()\nouter()\n"
        )
        .function,
        "outer"
    );
}

/// An augmented assignment to a local of the enclosing function: the
/// interpreter writes it through the scopes to the enclosing function, and a
/// value received by value cannot carry the write. Refused by name inside the
/// nested function, where the statement stands.
#[test]
fn an_augmented_assignment_to_a_local_of_the_enclosing_function_is_refused_by_name() {
    refused_at(
        "fn outer()\n    count = 0\n    fn bump()\n        count += 1\n        return count\n    bump()\n    return count\n? outer()\n",
        "outer",
        "an augmented assignment to `count`, which is not a local of the function",
        4,
        9,
    );
    // Bound first, the name is a local of the nested function and the
    // augmented assignment writes it.
    let source = "fn outer()\n    count = 0\n    fn bump()\n        count = 1\n        count += 1\n        return count\n    return bump() + count\n? outer()\n";
    let (_, printed) = function(source, "<fn bump 3:5>");
    assert!(printed.contains(" = iadd %"), "{printed}");
    assert!(!printed.contains("closure.get"), "{printed}");
}

/// The recursion follows the rule of a lambda, which refuses it: the name
/// binds in the enclosing function after the definition, so the body would
/// read what the definition meets — nothing, a function of the file, a local
/// from before — and never the nested function. Refused by name at the
/// definition, in each of the three cases; a parameter or a local of the
/// nested function carrying its own name shadows it.
#[test]
fn a_nested_function_that_reads_its_own_name_is_refused_by_name() {
    let construct = "a nested function `rec` that reads its own name";
    refused_at(
        "fn outer()\n    fn rec(k)\n        if k <= 0\n            return 0\n        return k + rec(k - 1)\n    return rec(3)\n? outer()\n",
        "outer",
        construct,
        2,
        5,
    );
    // A function of the file carrying the name.
    refused_at(
        "fn rec(k)\n    return k * 10\nfn outer()\n    fn rec(k)\n        return rec(k)\n    return rec(3)\n? outer()\n",
        "outer",
        construct,
        4,
        5,
    );
    // A local of the enclosing function from before the definition.
    refused_at(
        "fn other(x)\n    return x\nfn outer()\n    helper = other\n    fn helper(x)\n        return helper(x)\n    return helper(1)\n? outer()\n",
        "outer",
        "a nested function `helper` that reads its own name",
        5,
        5,
    );
    // The read may stand in a lambda inside the nested function.
    refused_at(
        "fn outer()\n    fn rec(k)\n        return (() => rec(k))()\n    return rec(3)\n? outer()\n",
        "outer",
        construct,
        2,
        5,
    );
    // A parameter of the nested function, and a local it binds, carry the
    // name without a recursion.
    let source = "fn outer()\n    fn inner(inner)\n        return inner + 1\n    fn more()\n        more = 7\n        return more\n    return inner(1) + more()\n? outer()\n";
    let module = translated(source);
    let lifted: Vec<&str> = module
        .functions
        .iter()
        .filter_map(|function| {
            (function.name.as_str().starts_with("<fn ")).then_some(function.name.as_str())
        })
        .collect();
    assert_eq!(
        lifted,
        vec!["<fn inner 2:5>", "<fn more 4:5>"],
        "{lifted:?}"
    );
    let (_, printed) = function(source, "<fn inner 2:5>");
    assert!(printed.contains(" = iadd %inner.p, %k1 @3:16"), "{printed}");
}

/// A nested function inside a nested function captures what its enclosing
/// nested function holds, which captured it: the values pass through the two
/// environments; a lambda written beside it captures from the function too.
#[test]
fn the_captures_pass_through_a_nested_function_inside_a_nested_one() {
    let source = "fn outer(a)\n    b = 2\n    fn mid()\n        fn deep(c)\n            return a + b + c\n        return deep(3)\n    return mid() + (() => a + b)()\n? outer(1)\n";
    let module = translated(source);
    let names: Vec<&str> = module
        .functions
        .iter()
        .map(|function| function.name.as_str())
        .collect();
    assert_eq!(
        names,
        // The innermost lifted function comes first, as the lambdas of a
        // body do.
        vec![
            "outer",
            "<fn deep 4:9>",
            "<fn mid 3:5>",
            "<lambda 7:21>",
            "module"
        ],
        "{names:?}"
    );
    let (deep, printed) = function(source, "<fn deep 4:9>");
    assert_eq!(deep.params.len(), 2, "{deep:?}");
    assert_eq!(deep.params[1].ty, Type::Int);
    for index in 0..2 {
        assert!(
            printed.contains(&format!(
                " = closure.get %<fn deep 4:9>.env, {index} -> dynamic @4:9"
            )),
            "{printed}"
        );
    }
    // `mid` captured the two values and gives them to `deep` as boxes again.
    let (_, printed) = function(source, "<fn mid 3:5>");
    assert!(
        printed.contains(" = fn.closure @<fn deep 4:9>, [%t5, %t6] -> function @4:9"),
        "{printed}"
    );
    assert!(
        printed.contains(" = closure.get %<fn mid 3:5>.env, 1 -> dynamic @3:5"),
        "{printed}"
    );
    let (_, printed) = function(source, "<lambda 7:21>");
    assert!(
        printed.contains(" = closure.get %<lambda 7:21>.env, 0 -> dynamic @7:21"),
        "{printed}"
    );
}

/// The value of a nested function that captures is returned by its function
/// and bound at the top level: the environment lives on the managed heap as
/// long as the value does, so two calls of the function give two closures
/// of two environments.
#[test]
fn the_value_of_a_nested_function_is_returned_by_its_function() {
    let source = "fn outer(n)\n    fn add(x)\n        return x + n\n    return add\nlet a = outer(1)\nlet b = outer(2)\n? a(1) + b(1)\n";
    let (outer, _) = function(source, "outer");
    assert_eq!(outer.result, Type::Function, "{outer:?}");
    let printed = text(source);
    assert!(
        printed.contains(" = fn.closure @<fn add 2:5>, [%t1] -> function @2:5"),
        "{printed}"
    );
    assert!(
        printed.contains(" = call @outer(%k1) -> function @5:9")
            && printed.contains(" = call @outer(%k3) -> function @6:9"),
        "{printed}"
    );
    assert_eq!(printed.matches(" = dyn.call ").count(), 2, "{printed}");
}

/// A nested function defined in the body of a loop captures where each
/// iteration stands: the environment is built in the body, from the value
/// the loop carries to the iteration.
#[test]
fn a_nested_function_defined_in_a_loop_captures_in_each_iteration() {
    let source = "fn outer(n)\n    while n > 0\n        fn inner(x)\n            return x + n\n        ? inner(1)\n        n -= 1\nouter(2)\n";
    let printed = text(source);
    assert!(
        printed.contains(" = fn.closure @<fn inner 3:9>, [%t5] -> function @3:9"),
        "{printed}"
    );
    assert!(printed.contains(" = box %n.1 -> dynamic @3:9"), "{printed}");
    assert_eq!(printed.matches(" = fn.closure ").count(), 1, "{printed}");
}

/// A nested function defined in both arms of an `if` is one of two function
/// values at the merge: the merge block takes a parameter of type
/// `function`. Defined in one arm alone, the name is defined in one arm of
/// an `if` only: refused by name at the `if`, as any local is.
#[test]
fn a_nested_function_defined_in_the_two_arms_of_an_if_merges_as_a_function() {
    let source = "fn outer(c)\n    if c\n        fn inner()\n            return 1\n    else\n        fn inner()\n            return 2\n    return inner()\n? outer(1)\n? outer(0)\n";
    let module = translated(source);
    let names: Vec<&str> = module
        .functions
        .iter()
        .map(|function| function.name.as_str())
        .collect();
    assert_eq!(
        names,
        vec!["outer", "<fn inner 3:9>", "<fn inner 6:9>", "module"],
        "{names:?}"
    );
    let (_, printed) = function(source, "outer");
    assert!(printed.contains("b3(%inner.5: function):"), "{printed}");
    assert!(printed.contains("ret %t6 @8:5"), "{printed}");
    let printed = text(source);
    assert!(
        printed.contains(" = fn.ref @<fn inner 3:9> -> function @3:9"),
        "{printed}"
    );
    assert!(
        printed.contains(" = fn.ref @<fn inner 6:9> -> function @6:9"),
        "{printed}"
    );
    refused_at(
        "fn outer(c)\n    if c\n        fn inner()\n            return 1\n    return inner()\n? outer(1)\n",
        "outer",
        "the local `inner`, defined in one arm of an `if` only",
        2,
        5,
    );
}

/// A nested function named as a function of the file or as a method of a
/// class lifts under its own name; before its definition the name is the
/// function of the file, called statically, and after it the nested
/// function, called through its value.
#[test]
fn a_nested_function_lifts_under_its_own_name() {
    let source = "fn get()\n    return 9\nclass Box\n    fn get(self)\n        return 8\nfn outer()\n    fn get()\n        return 7\n    let b = Box()\n    return get() + b.get() + get()\n? outer()\n";
    let module = translated(source);
    let names: Vec<&str> = module
        .functions
        .iter()
        .map(|function| function.name.as_str())
        .collect();
    assert_eq!(
        names,
        vec!["get", "outer", "<fn get 7:5>", "<class Box>.get", "module"],
        "{names:?}"
    );
    let (_, printed) = function(source, "outer");
    assert!(
        printed.contains(" = fn.ref @<fn get 7:5> -> function @7:5"),
        "{printed}"
    );
    assert_eq!(printed.matches(" = dyn.call ").count(), 2, "{printed}");

    let source = "fn inner()\n    return 1\nfn outer()\n    ? inner()\n    fn inner()\n        return 2\n    return inner()\n? outer()\n";
    let (_, printed) = function(source, "outer");
    assert!(
        printed.contains(" = call @inner() -> int @4:7"),
        "{printed}"
    );
    assert!(
        printed.contains(" = dyn.call %f3, [] -> dynamic @7:12"),
        "{printed}"
    );
    // Two nested functions of one name in two functions are two functions.
    let source = "fn one()\n    fn h()\n        return 1\n    return h()\nfn two()\n    fn h()\n        return 2\n    return h()\n? one() + two()\n";
    let module = translated(source);
    let names: Vec<&str> = module
        .functions
        .iter()
        .filter_map(|function| {
            (function.name.as_str().starts_with("<fn ")).then_some(function.name.as_str())
        })
        .collect();
    assert_eq!(names, vec!["<fn h 2:5>", "<fn h 6:5>"], "{names:?}");
}

/// The body of a nested function translates as the body of a function of the
/// file: it calls the functions of the file, reads the imports of its file,
/// and a list it gives to a parameter annotated `dict` of a function of the
/// file is refused there as anywhere else.
#[test]
fn the_body_of_a_nested_function_translates_as_the_body_of_a_function() {
    let source = "import math\nfn double(x)\n    return x * 2\nfn outer(x)\n    fn root(y)\n        return math.sqrt(y) + double(y)\n    return root(x)\n? outer(4)\n";
    let module = translated(source);
    let (root, printed) = function(source, "<fn root 5:5>");
    assert_eq!(root.params.len(), 1, "{root:?}");
    assert!(
        printed.contains(" = i2f %y.p") && printed.contains(" = fsqrt %"),
        "{printed}"
    );
    assert!(
        printed.contains(" = call @double(%y.p) -> int @6:31"),
        "{printed}"
    );
    assert!(module.slots.is_empty(), "{module:?}");
    // A call through the value gives a `dynamic` result.
    let (outer, _) = function(source, "outer");
    assert_eq!(outer.result, Type::Dynamic);
    refused_at(
        "fn take(d: dict)\n    pass\nfn outer()\n    fn give()\n        take([1])\n    return give()\nouter()\n",
        "outer",
        "argument 1 of `take`, a list for a parameter annotated `dict`",
        5,
        14,
    );
}

/// A call of a nested function defined before, inside a nested function
/// defined after: the function value is captured as the box it is and comes
/// back from the environment typed `function` (AZ-0185, the decision (540)),
/// so the call of `a` is one `dyn.call` of that read, as the call of a
/// function value held by a local is.
#[test]
fn a_nested_function_that_calls_a_nested_function_defined_before_translates() {
    let module = translated(
        "fn outer(n)\n    fn a(x)\n        return x + n\n    fn b(x)\n        return a(x) * 2\n    return b(1)\n? outer(1)\n",
    );
    let b = module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "<fn b 4:5>")
        .expect("`b` is a function of the module");
    let printed = print_function(b);
    assert!(
        printed.contains(" = closure.get %<fn b 4:5>.env, 0 -> function @4:5"),
        "{printed}"
    );
    let calls: Vec<String> = printed
        .lines()
        .filter(|line| line.contains("dyn.call %n1, "))
        .map(str::to_owned)
        .collect();
    assert_eq!(calls.len(), 1, "{printed}");
    // Given as a value, the captured function crosses as the box it is: the
    // environment holds the function value, and a read of it is typed
    // `function` inside the lifted function, which returns it as such.
    let source = "fn outer()\n    fn a(x)\n        return x + 1\n    fn hand()\n        return a\n    ? hand()\n? outer()\n";
    let (hand, printed) = function(source, "<fn hand 4:5>");
    assert_eq!(hand.result, Type::Function, "{hand:?}");
    assert!(
        printed.contains(" = closure.get %<fn hand 4:5>.env, 0 -> function @4:5"),
        "{printed}"
    );
    assert!(printed.contains("ret %n1 @5:9"), "{printed}");
    let printed = text(source);
    assert!(
        printed.contains(" = fn.closure @<fn hand 4:5>, [%f1] -> function @4:5"),
        "{printed}"
    );
}

/// The forms of a function definition that wait: refused by name, at the
/// position of the definition.
#[test]
fn the_forms_that_wait_are_refused_by_name_at_the_definition() {
    for (source, construct) in [
        (
            "fn outer() mem explicit\n    fn inner()\n        return 1\n    return inner()\nouter()\n",
            "a nested function inside a `mem explicit` function",
        ),
        (
            "fn outer()\n    async fn inner()\n        return 1\n    return inner()\nouter()\n",
            "a nested function declared `async`",
        ),
        (
            "fn outer()\n    fn inner() mem explicit\n        return 1\n    return inner()\nouter()\n",
            "a nested function under the `mem explicit` modifier",
        ),
        (
            "fn outer(x)\n    fn inner(y)\n        ensures result > 0\n        return y\n    return inner(x)\nouter(1)\n",
            "a contract clause without the directive `@verify`",
        ),
        // A parameter with a default value binds the calls of the nested
        // function since AZ-0167 (`tests/default_arguments.rs`).
        (
            "fn outer()\n    fn inner(y: string)\n        return y\n    return inner(\"a\")\nouter()\n",
            "the parameter `y`, which is annotated with a type other than `int`, `str`, `list` and `dict`",
        ),
        (
            "fn outer()\n    fn inner(y) -> float\n        return \"a\"\n    return inner()\nouter()\n",
            "a return type other than `int`, `list`, `dict` and `str`",
        ),
        (
            "fn outer(inner)\n    fn inner()\n        return 1\n    return inner()\nouter(1)\n",
            "a nested function `inner` that shadows the parameter `inner`",
        ),
    ] {
        refused_at(source, "outer", construct, 2, 5);
    }
    // The refusal inside a `mem explicit` function carries its identifier.
    let diagnostic = refused(
        "fn outer() mem explicit\n    fn inner()\n        return 1\n    return inner()\nouter()\n",
    );
    assert!(
        diagnostic.message.contains("E-MEM-MANAGED"),
        "{diagnostic:?}"
    );
}

/// A function definition inside the lifted body of a `try`, at any depth of
/// its blocks, or inside the body of its `finally` is refused by name where
/// the definition stands: the lifted body would bind the name in its own
/// function alone, and the `finally` runs on the two paths of the `try`.
#[test]
fn a_definition_inside_the_body_or_the_finally_of_a_try_is_refused_by_name() {
    for (source, construct, line, column) in [
        (
            "fn outer()\n    try\n        fn inner()\n            return 1\n    catch e\n        ? e\nouter()\n",
            "a nested function definition inside the body of a `try`",
            3,
            9,
        ),
        (
            "fn outer()\n    try\n        if 1\n            fn inner()\n                return 1\n    catch e\n        ? e\nouter()\n",
            "a nested function definition inside the body of a `try`",
            4,
            13,
        ),
        (
            "fn outer()\n    try\n        ? 1\n    finally\n        fn inner()\n            pass\nouter()\n",
            "a nested function definition inside the body of a `finally`",
            5,
            9,
        ),
        (
            "fn outer()\n    f = 1\n    try\n        fn f()\n            return 2\n    catch e\n        ? e\n    ? f\nouter()\n",
            "a nested function definition inside the body of a `try`",
            4,
            9,
        ),
    ] {
        refused_at(source, "outer", construct, line, column);
    }
    // The `catch` clause stays inline in the enclosing function: a
    // definition there is defined on the caught path alone.
    refused_at(
        "fn outer()\n    try\n        ? 1 // 0\n    catch e\n        fn inner()\n            return 1\n    return 0\nouter()\n",
        "outer",
        "the local `inner`, defined on one path of a `try` only",
        2,
        5,
    );
}

/// A function defined inside a block of the top level of the file is still
/// refused by name: a function is declared at the top level of the file
/// alone, or inside a function.
#[test]
fn a_definition_inside_a_block_of_the_top_level_stays_refused_by_name() {
    for (source, line, column) in [
        (
            "let c = 1\nif c != 0:\n    fn inner():\n        return 1\n    inner()\n",
            3,
            5,
        ),
        (
            "n = 0\nwhile n < 1\n    fn inner():\n        return 1\n    n += 1\n",
            3,
            5,
        ),
        ("n = 0\nrepeat 1\n    fn inner():\n        return 1\n", 3, 5),
    ] {
        let diagnostic = refused(source);
        assert_eq!(diagnostic.function, "module", "{diagnostic:?}");
        assert_eq!(
            (
                diagnostic.message.as_str(),
                diagnostic.line,
                diagnostic.column
            ),
            ("a nested function definition", line, column),
            "{diagnostic:?}"
        );
    }
    // A lambda defined in the same blocks is admitted, as today.
    translated("let c = 1\nif c != 0:\n    ? (() => 1)()\n");
}

/// The verification keeps its fragment: a nested function definition is
/// refused by name at its position in the enclosing function, the nested
/// function itself is translated as a function of the file and refused on
/// its read of the enclosing local, and a verified file that defines one is
/// refused by the gate before the native entry translates anything.
#[test]
fn the_verification_refuses_a_nested_function_by_name() {
    let source = "@verify contracts\nfn outer(x: int) -> int\n    requires x > 0\n    fn inner()\n        return 1\n    return inner() + x\n? outer(1)\n";
    let module = azro_parser::parse(source).expect("the source parses");
    let report = gate(&module, &Edition::open_default(), source);
    let named: Vec<(&str, &str, u32, u32)> = report
        .diagnostics
        .iter()
        .map(|diagnostic| {
            (
                diagnostic.function.as_str(),
                diagnostic.message.as_str(),
                diagnostic.line,
                diagnostic.column,
            )
        })
        .collect();
    assert_eq!(
        named,
        vec![("outer", "a nested function definition", 4, 5)],
        "{named:?}"
    );
    assert!(!report.artifact_permitted);
    refused_at(
        source,
        "module",
        "a verified file the verification refuses",
        1,
        1,
    );

    // The corpus case under the directive: the enclosing function is
    // refused on its assignment first, by a text that names the form
    // (AZ-0190), and the nested function, translated as a function of the
    // file, on its read of the enclosing local.
    let source = format!("@verify contracts\n{CASE}");
    let module = azro_parser::parse(&source).expect("the source parses");
    let report = gate(&module, &Edition::open_default(), &source);
    let named: Vec<(&str, &str, u32, u32)> = report
        .diagnostics
        .iter()
        .map(|diagnostic| {
            (
                diagnostic.function.as_str(),
                diagnostic.message.as_str(),
                diagnostic.line,
                diagnostic.column,
            )
        })
        .collect();
    assert_eq!(
        named,
        vec![
            (
                "outer",
                "an assignment to `base`, which is not a local of the function (a name of a \
                 verified file is declared by `let` before its first assignment: `let base = …`)",
                4,
                5
            ),
            (
                "inner",
                "`base`, which is neither a parameter nor a local of the function",
                6,
                16
            ),
        ],
        "{named:?}"
    );
    assert!(!report.artifact_permitted);
}
