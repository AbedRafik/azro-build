//! The parameter of a lambda (AZ-0066, TYPES-23; the decision (395)):
//! a parameter without annotation has the type `dynamic` — the
//! lifted function receives the box and the body translates each use of the
//! parameter as it translates a value of unstated kind (an arithmetic
//! operation unboxes it through R16, an index goes to the service by the kind
//! of the box, a return gives the box as it is); a parameter with an
//! annotation has the type of its annotation when the annotation names a kind
//! the translation admits (`int`, `float`, `bool`, `str`, `list`, `dict`,
//! `function`), and one that the body calls is `function`. A box given to a
//! scalar parameter of a function of the file at a direct call is admitted.
//! A parameter with a default value is admitted (AZ-0167;
//! `default_arguments.rs`), as an annotation of another type is refused. A parameter without annotation of a named
//! function stays `int` (D0025): the asymmetry is recorded, not lifted here.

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

/// The functions lifted from the lambdas of the module `source`, in source
/// order, each printed beside its Typed IR.
fn lambdas(source: &str) -> Vec<(azro_ir::Function, String)> {
    translated(source)
        .functions
        .iter()
        .filter(|function| function.name.as_str().starts_with("<lambda"))
        .map(|function| (function.clone(), print_function(function)))
        .collect()
}

/// The function `name` of the module `source`, printed.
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

/// The parameter of a lambda without annotation is `dynamic`: the lifted
/// function returns the box it receives, and nothing stands between its
/// entry and its `ret`.
#[test]
fn a_lambda_parameter_without_annotation_is_dynamic() {
    let lifted = lambdas("let f = x => x\n? f(1)\n");
    assert_eq!(lifted.len(), 1);
    let (lambda, printed) = &lifted[0];
    assert_eq!(lambda.params.len(), 1);
    assert_eq!(lambda.params[0].name.as_str(), "x.p");
    assert_eq!(lambda.params[0].ty, Type::Dynamic);
    assert_eq!(lambda.result, Type::Dynamic);
    assert!(
        printed.contains("fn @<lambda 1:9>(%x.p: dynamic)"),
        "{printed}"
    );
    assert!(printed.contains("ret %x.p"), "{printed}");
    assert!(!printed.contains("box "), "{printed}");
    assert!(!printed.contains("unbox "), "{printed}");
    // The call boxes its argument, as every call through a value does.
    assert!(
        text("let f = x => x\n? f(1)\n").contains(" = dyn.call %f1, [%t3] -> dynamic"),
        "{}",
        text("let f = x => x\n? f(1)\n")
    );
    // Two parameters, both boxes.
    let lifted = lambdas("let f = (a, b) => a\n? f(1, \"b\")\n");
    assert_eq!(lifted[0].0.params[0].ty, Type::Dynamic);
    assert_eq!(lifted[0].0.params[1].ty, Type::Dynamic);
}

/// Each use of the parameter is translated as a use of a value of unstated
/// kind: an arithmetic operation on two boxes is a dynamic operation (R12,
/// AZ-0354), a comparison unboxes the box to the type of the other operand, a
/// print and a list literal take the box, and an index goes to the service
/// of the lists, which refuses a box of another kind at run time.
#[test]
fn each_use_of_an_unannotated_parameter_is_the_use_of_a_value_of_unstated_kind() {
    // The arithmetic on two boxes is a dynamic operation through R12 since
    // AZ-0354: no unboxing, the service decides by the kinds at run time.
    let (_, printed) = &lambdas("let f = (a, b) => a + b\n? f(1, 2)\n")[0];
    assert!(
        printed.contains(" = dyn.binop AZOP_ADD %a.p, %b.p -> dynamic"),
        "{printed}"
    );
    assert!(!printed.contains("unbox"), "{printed}");
    assert!(!printed.contains("iadd %a.p"), "{printed}");
    assert_eq!(printed.matches(" = unbox ").count(), 0, "{printed}");

    let (_, printed) = &lambdas("nums = [1]\n? nums.filter(x => x % 2 == 0)\n")[0];
    // The modulo is dynamic on the box and the boxed `2`; the comparison
    // of its box with `0` unboxes that box to an `int` (the slice 4b).
    assert!(
        printed.contains(" = dyn.binop AZOP_MOD %x.p, "),
        "{printed}"
    );
    assert!(!printed.contains("imod"), "{printed}");
    assert!(printed.contains(" = ieq %t"), "{printed}");
    assert_eq!(printed.matches(" = unbox ").count(), 1, "{printed}");

    // `x + 1` beside a literal: the addition is dynamic on the box and the
    // boxed literal, with no unboxing.
    let (_, printed) = &lambdas("? [1].map(x => x + 1)\n")[0];
    assert!(
        printed.contains(" = dyn.binop AZOP_ADD %x.p, "),
        "{printed}"
    );
    assert!(!printed.contains("unbox"), "{printed}");

    // The list literal takes the box as it is.
    let (_, printed) = &lambdas("? [1].map(x => [x, x])\n")[0];
    assert!(
        printed.contains(" = list.new [%x.p, %x.p] -> dynamic"),
        "{printed}"
    );
    assert!(!printed.contains("box %x.p"), "{printed}");
    assert!(!printed.contains("unbox"), "{printed}");

    // An index of the parameter goes to the service of the lists.
    let (_, printed) = &lambdas("? [[1]].map(xs => xs[0])\n")[0];
    assert!(
        printed.contains(" = list.get %xs.p, %k") && printed.contains(" -> dynamic"),
        "{printed}"
    );
    assert!(!printed.contains("unbox"), "{printed}");
}

/// A parameter with an annotation has the type of its annotation: the four
/// scalar kinds, a `str` value, a list and a dict the translation knows (a
/// box each), and a function value.
#[test]
fn an_annotated_parameter_has_the_type_of_its_annotation() {
    let (lambda, printed) = &lambdas("let f = (n: int) => n * 2\n? f(3)\n")[0];
    assert_eq!(lambda.params[0].ty, Type::Int);
    assert_eq!(lambda.result, Type::Int);
    assert!(printed.contains(" = imul %n.p, %k"), "{printed}");
    assert!(!printed.contains("unbox"), "{printed}");

    let (lambda, printed) = &lambdas("let f = (x: float) => x * 2.0\n? f(3.0)\n")[0];
    assert_eq!(lambda.params[0].ty, Type::Float);
    assert!(printed.contains(" = fmul %x.p, %k"), "{printed}");

    let (lambda, printed) = &lambdas("let f = (b: bool) => b\n? f(true)\n")[0];
    assert_eq!(lambda.params[0].ty, Type::Bool);
    assert_eq!(lambda.result, Type::Bool);
    assert!(printed.contains("ret %b.p"), "{printed}");

    // A `str` parameter keeps the box of its argument and returns it as it
    // is.
    let (lambda, printed) = &lambdas("? [\"ab\"].map((s: str) => s)\n")[0];
    assert_eq!(lambda.params[0].ty, Type::Str);
    assert_eq!(lambda.result, Type::Str);
    assert!(printed.contains("ret %s.p"), "{printed}");
    assert!(!printed.contains("box %s.p"), "{printed}");

    let (lambda, printed) = &lambdas("? [[1, 2]].map((xs: list) => len(xs))\n")[0];
    assert_eq!(lambda.params[0].ty, Type::Dynamic);
    assert_eq!(lambda.result, Type::Int);
    assert!(printed.contains(" = list.len %xs.p -> int"), "{printed}");

    let (lambda, printed) = &lambdas("? [{\"a\": 1}].map((d: dict) => d[\"a\"])\n")[0];
    assert_eq!(lambda.params[0].ty, Type::Dynamic);
    assert!(printed.contains(" = dict.get %d.p, %t"), "{printed}");

    let (lambda, printed) =
        &lambdas("fn double(x)\n    return x * 2\n? [1].map((g: function) => g(2))\n")[0];
    assert_eq!(lambda.params[0].ty, Type::Function);
    assert!(printed.contains(" = dyn.call %g.p, ["), "{printed}");
}

/// A default value is admitted (AZ-0167), its parameter keeping the type
/// `dynamic` of a lambda's, and an annotation that names no kind the
/// translation admits is refused by name, with the parameter.
#[test]
fn a_default_value_is_admitted_and_another_annotation_is_refused_by_name() {
    let lifted = lambdas("let f = (a, b = 10) => a + b\n? f(1)\n");
    assert_eq!(lifted.len(), 1);
    let (lambda, _) = &lifted[0];
    assert_eq!(lambda.params.len(), 2);
    assert_eq!(lambda.params[1].ty, Type::Dynamic);
    assert!(
        print_module(&translated("let f = (a, b = 10) => a + b\n? f(1)\n"))
            .contains(" = call @<default of b in <lambda 1:9>>() -> int"),
        "the call that omits the argument evaluates the default"
    );
    // A name that is no kind the translation admits.
    let source = "let f = (a: foo) => a\n";
    let diagnostic = refused(source);
    assert!(
        diagnostic
            .message
            .contains("a lambda whose parameter `a` is annotated with a type other than"),
        "{source:?}: {diagnostic:?}"
    );
    assert_eq!((diagnostic.line, diagnostic.column), (1, 9));
}

/// D0025 is unchanged for a named function: a parameter without annotation
/// is `int`; one the body calls is `function`; the annotations `list` and
/// `dict` still give a box the translation knows.
#[test]
fn a_named_function_parameter_without_annotation_stays_int() {
    let (id, printed) = function("fn id(x)\n    return x\n? id(1)\n", "id");
    assert_eq!(id.params[0].ty, Type::Int);
    assert!(printed.contains("fn @id(%x.p: int)"), "{printed}");

    let (apply, _) = function(
        "fn double(x)\n    return x * 2\nfn apply(f, x)\n    return f(x)\n? apply(double, 3)\n",
        "apply",
    );
    assert_eq!(apply.params[0].ty, Type::Function);
    assert_eq!(apply.params[1].ty, Type::Int);

    let (show, printed) = function(
        "fn show(xs: list) -> int\n    return len(xs)\n? show([1])\n",
        "show",
    );
    assert_eq!(show.params[0].ty, Type::Dynamic);
    assert!(printed.contains(" = list.len %xs.p -> int"), "{printed}");

    let (add, printed) = function("fn add(d: dict)\n    ? d[\"a\"]\nadd({\"a\": 1})\n", "add");
    assert_eq!(add.params[0].ty, Type::Dynamic);
    assert!(printed.contains(" = dict.get %d.p, %t"), "{printed}");
}

/// A parameter without annotation that the body calls is a `function` value,
/// as a parameter of a named function the body calls is: `f => f(1)` is a
/// call through the value; an annotated parameter keeps its annotation.
#[test]
fn a_lambda_parameter_that_the_body_calls_is_a_function() {
    let (lambda, printed) =
        &lambdas("fn double(x)\n    return x * 2\n? [double].map(f => f(1))\n")[0];
    assert_eq!(lambda.params[0].ty, Type::Function);
    assert_eq!(lambda.result, Type::Dynamic);
    assert!(printed.contains(" = dyn.call %f.p, ["), "{printed}");
    let (lambda, _) = &lambdas("fn double(x)\n    return x * 2\n? [1].map((f: int) => f)\n")[0];
    assert_eq!(lambda.params[0].ty, Type::Int);
}

/// A box given to a scalar parameter of a function of the file at a direct
/// call is admitted: the verifier accepts the box and the lowering unboxes it
/// through R16 at the call site (the decision on F7); a
/// `list` parameter receives the box as it is.
#[test]
fn a_box_argument_of_a_direct_call_for_a_scalar_parameter_is_admitted() {
    let (_, printed) =
        &lambdas("fn double(x)\n    return x * 2\n? [1, 2].map(x => double(x))\n")[0];
    assert!(
        printed.contains(" = call @double(%x.p) -> int"),
        "{printed}"
    );
    assert!(!printed.contains("unbox"), "{printed}");
    translated("fn total(xs: list) -> int\n    return len(xs)\n? [[1]].map(xs => total(xs))\n");
}

/// The programs of the native tests of `azro-codegen`
/// (`source_to_native.rs`, the parameter of a lambda) translate and pass the
/// verifier of the Typed IR: a lowered program is admitted only once its
/// Typed IR is verified.
#[test]
fn the_programs_of_the_native_tests_translate_and_verify() {
    for source in [
        "? [1, \"a\", null].map(x => x)\n",
        "? [1, 2, 3, 4].filter(x => x % 2 == 0)\n",
        "? [\"ab\", \"c\"].map((s: str) => s)\n",
        "? [[1, 2], [3]].map(xs => len(xs))\n",
        "? [[1, 2], [3]].map(xs => xs[0])\n",
        "? [1, \"a\"].map(x => x % 2)\n",
        "? [1, \"a\", null].filter(x => x)\n",
        "? [0, \"\", \"a\", null, 7].filter(x => x)\n",
        "fn double(x)\n    return x * 2\n? [1, 2].map(x => double(x))\n",
        "fn double(x)\n    return x * 2\n? [1, \"a\"].map(x => double(x))\n",
        "fn double(x)\n    return x * 2\n? [double].map(f => f(1))\n",
        "? [true, false].map((b: bool) => b and true)\n",
        "? [true, false].map((b: bool) => 1 if b else 2)\n",
        "? [true, false].map((b: bool) => b)\n",
        "? [true, false].map((b: bool) => not b)\n",
        "xs = [1, 2]\nd = {\"a\": 1}\nfn has(v)\n    return v in xs\nfn key(k: str)\n    return k in d\n? has(2)\n? has(5)\n? key(\"a\")\n? key(\"b\")\n",
    ] {
        translated(source);
    }
}

/// A function value is no operand of an arithmetic operator: refused by
/// name, with the operator and the type, before any unboxing (the decision on
/// F2 of the review of TYPES-23); two function values still compare through
/// the service of the Typed IR.
#[test]
fn a_function_operand_of_an_arithmetic_operator_is_refused_by_name() {
    for (source, operator) in [
        (
            "fn double(x)\n    return x * 2\n? [double].map(f => f(1) + f)\n",
            "`+`",
        ),
        (
            "fn double(x)\n    return x * 2\n? [double].map(f => f(1) * f)\n",
            "`*`",
        ),
        (
            "fn double(x)\n    return x * 2\n? [double].map((f: function) => f + 1)\n",
            "`+`",
        ),
        (
            "fn double(x)\n    return x * 2\n? [double].map((f: function) => 1 + f)\n",
            "`+`",
        ),
        (
            "fn double(x)\n    return x * 2\n? [double].map((f: function) => f + f)\n",
            "`+`",
        ),
    ] {
        let diagnostic = refused(source);
        assert!(
            diagnostic
                .message
                .contains(&format!("the operator {operator} on a function")),
            "{source:?}: {diagnostic:?}"
        );
    }
    translated("fn double(x)\n    return x * 2\n? [double].map(f => f == f)\n");
    translated("fn double(x)\n    return x * 2\n? [double].map((f: function) => f)\n");
}

/// The unary `-` on a function value is refused by name, with the operator
/// and the type, as `not f`, `f and true` and `1 if f else 2` are. Before,
/// the negation was built on the box of the function and the verifier of the
/// Typed IR refused it (`ineg needs int for operand 1 and got function`).
#[test]
fn the_unary_minus_on_a_function_value_is_refused_by_name() {
    for source in [
        "fn double(x)\n    return x * 2\n? [double].map((f: function) => -f)\n",
        "fn double(x)\n    return x * 2\n? -double\n",
    ] {
        let diagnostic = refused(source);
        assert!(
            diagnostic
                .message
                .contains("the unary operator `-` on a function"),
            "{source:?}: {diagnostic:?}"
        );
    }
    // A function value stays a value of the other forms of the subset.
    translated("fn double(x)\n    return x * 2\n? [double].map((f: function) => f)\n");
}
