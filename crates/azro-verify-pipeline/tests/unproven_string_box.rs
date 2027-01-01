//! The two constructs the lowering alone refused on an ordinary file are
//! refused by the translation, by name and at the construct (AZ-0324): the
//! concatenation with `+` of a string and of a box the string analysis of the
//! Typed IR does not prove a string box on every edge of the function
//! (`"x" + xs[0]`, an element read from a list), and a `dynamic` argument of a
//! parameter annotated `str` that the analysis does not prove (`f(xs[0])`).
//! No gate runs on an ordinary file, so the refusal of the lowering named no
//! position; the translation decides the two forms by the same analysis, on
//! the Typed IR of the function once it is built
//! (`translate/string_paths.rs`), and the two guards of the lowering stay
//! (`NOT_A_CONCATENATION` and `UNPROVED_STRING_ARGUMENT`).
//!
//! What the analysis proves stays translated and passes the verifier of the
//! Typed IR: two `str` values, a `str` a callee returns, a built string, a
//! value every path into a block gives a string, and the box of a module-level
//! binding that holds a string. The result of a call is left to the verifier
//! and to the lowering, which hold the fact of the module: whether the callee
//! returns a string box on every exit.

use std::collections::BTreeMap;

use azro_ir::verify::verify_module;
use azro_ir::{Op, Type};
use azro_verify_pipeline::{
    Entry, Imports, Interface, MODULE_BODY, TranslateError, TranslatedModule,
    TranslationDiagnostic, translate_module_with_ownership, translate_unit,
};

fn parsed(source: &str) -> azro_ast::Module {
    azro_parser::parse(source).expect("the source parses")
}

fn translated(source: &str) -> Result<TranslatedModule, TranslateError> {
    translate_module_with_ownership(&parsed(source), "program", source)
}

/// The translation of `source`, which the native entry admits.
fn admitted(source: &str) -> TranslatedModule {
    translated(source).unwrap_or_else(|error| panic!("{source:?}: refused: {error:?}"))
}

/// The diagnostics of the refusal of `source`; at least one.
fn refusals(source: &str) -> Vec<TranslationDiagnostic> {
    match translated(source).expect_err("the native entry refuses the file") {
        TranslateError::Outside(diagnostics) => {
            assert!(!diagnostics.is_empty(), "{source:?}");
            diagnostics
        }
        TranslateError::Ownership(refusal) => {
            panic!("{source:?}: an ownership refusal: {refusal:?}")
        }
    }
}

/// The one diagnostic of the refusal of `source` in the function
/// `function`. A function the translation refuses states no result, so a
/// call of it in the module body is refused too: the diagnostic of the
/// function is the one read here.
fn refused_in(source: &str, function: &str) -> TranslationDiagnostic {
    let diagnostics = refusals(source);
    let found: Vec<_> = diagnostics
        .iter()
        .filter(|diagnostic| diagnostic.function == function)
        .collect();
    assert_eq!(found.len(), 1, "{source:?}: {diagnostics:?}");
    found[0].clone()
}

/// `fn f(s: str)`: the callee whose parameter is annotated `str`.
const STR_CALLEE: &str = "fn f(s: str):\n    ? s\n";

/// The interface of a unit that exports `f` with a parameter annotated `str`,
/// as the code generation builds it from the Typed IR of the unit.
fn str_interface(module_name: &str) -> Interface {
    let source = format!("{STR_CALLEE}export f\n");
    let unit = translate_module_with_ownership(&parsed(&source), module_name, &source)
        .expect("the unit translates");
    let f = unit
        .module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "f")
        .expect("the exported function");
    let body = unit
        .module
        .functions
        .iter()
        .find(|function| function.name.as_str() == MODULE_BODY)
        .expect("the body of the unit");
    Interface {
        module_name: module_name.to_owned(),
        entries: vec![
            Entry {
                name: "f".to_owned(),
                params: f.params.iter().map(|param| param.ty.clone()).collect(),
                result: f.result.clone(),
                declared: None,
            },
            Entry {
                name: MODULE_BODY.to_owned(),
                params: body.params.iter().map(|param| param.ty.clone()).collect(),
                result: body.result.clone(),
                declared: None,
            },
        ],
    }
}

/// The imports of an entry that imports the unit `util` as a module.
fn util_module() -> Imports {
    Imports {
        entry: true,
        modules: BTreeMap::from([("util".to_owned(), str_interface("util"))]),
        names: BTreeMap::new(),
        bodies: Vec::new(),
    }
}

/// The imports of an entry that imports `f` from the unit `util` by name.
fn util_name() -> Imports {
    Imports {
        entry: true,
        modules: BTreeMap::new(),
        names: BTreeMap::from([("f".to_owned(), str_interface("util"))]),
        bodies: Vec::new(),
    }
}

/// The one diagnostic of the refusal of the entry `source` translated with
/// `imports`, in the function `function`.
fn refused_unit(source: &str, imports: &Imports, function: &str) -> TranslationDiagnostic {
    match translate_unit(&parsed(source), "main", source, imports)
        .expect_err("the native entry refuses the entry")
    {
        TranslateError::Outside(diagnostics) => {
            let found: Vec<_> = diagnostics
                .iter()
                .filter(|diagnostic| diagnostic.function == function)
                .collect();
            assert_eq!(found.len(), 1, "{source:?}: {diagnostics:?}");
            found[0].clone()
        }
        TranslateError::Ownership(refusal) => {
            panic!("{source:?}: an ownership refusal: {refusal:?}")
        }
    }
}

/// Whether `module` holds a `dyn.binop AZOP_ADD` whose operand is defined by
/// a row `row`.
fn concatenates_a_box_defined_by(module: &TranslatedModule, row: fn(&Op) -> bool) -> bool {
    module
        .module
        .functions
        .iter()
        .flat_map(|function| &function.blocks)
        .flat_map(|block| &block.instrs)
        .filter(|instruction| {
            matches!(
                &instruction.op,
                Op::DynBinop {
                    op: azro_ir::OperatorCode::Add,
                    ..
                }
            )
        })
        .any(|instruction| {
            let Op::DynBinop { lhs, rhs, .. } = &instruction.op else {
                unreachable!("a concatenation")
            };
            [lhs, rhs].into_iter().any(|operand| {
                module
                    .module
                    .functions
                    .iter()
                    .flat_map(|function| &function.blocks)
                    .flat_map(|block| &block.instrs)
                    .any(|definition| {
                        definition.result.as_ref() == Some(operand) && row(&definition.op)
                    })
            })
        })
}

fn is_list_get(op: &Op) -> bool {
    matches!(op, Op::ListGet { .. })
}

fn is_call(op: &Op) -> bool {
    matches!(op, Op::Call { .. })
}

/// The concatenation of a string literal with an element read from a list is
/// refused by the translation, in the function that holds it, at the `+`:
/// the text names the operand (the right one) and what defines it, with the
/// position of the read. The module body holds the same form at its own
/// position. Before AZ-0324 the translation admitted both and the lowering
/// alone refused them, without a position.
#[test]
fn a_concatenation_with_an_element_read_from_a_list_is_refused_by_name_at_the_operator() {
    let source = "import mathx\n\nfn joined() -> int:\n    xs = [\"a\"]\n    ? \"x\" + xs[0]\n    \
                  1\n\nexport joined\n";
    let diagnostic = refused_in(source, "joined");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (5, 7),
        "{diagnostic:?}"
    );
    assert!(
        diagnostic.message.starts_with(
            "the concatenation with `+` of a string and of a value the string analysis does not \
             prove a string box on every edge of the function: the right operand of `+`, defined \
             by `list.get` at 5:13, is not a string on every path"
        ),
        "{}",
        diagnostic.message
    );

    let diagnostic = refused_in("xs = [\"a\"]\n? \"x\" + xs[0]\n", "module");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (2, 3),
        "{diagnostic:?}"
    );
    assert!(
        diagnostic
            .message
            .contains("the right operand of `+`, defined by `list.get` at 2:9"),
        "{}",
        diagnostic.message
    );
}

/// The operand on the other side is named as the left one, and a value read
/// from a dict, an element of a destructuring and a tuple are refused the
/// same way, each by the row that defines it.
#[test]
fn the_left_operand_and_every_other_unproved_box_are_named_by_their_row() {
    let diagnostic = refused_in("xs = [\"a\"]\n? xs[0] + \"x\"\n", "module");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (2, 3),
        "{diagnostic:?}"
    );
    assert!(
        diagnostic
            .message
            .contains("the left operand of `+`, defined by `list.get` at 2:3"),
        "{}",
        diagnostic.message
    );
    let diagnostic = refused_in("d = {\"k\": 1}\n? \"x\" + d[\"k\"]\n", "module");
    assert!(
        diagnostic
            .message
            .contains("the right operand of `+`, defined by `dict.get` at 2:9"),
        "{}",
        diagnostic.message
    );
    let diagnostic = refused_in("xs = [1]\nlet [a] = xs\n? \"x\" + a\n", "module");
    assert!(
        diagnostic
            .message
            .contains("the right operand of `+`, defined by `list.get` at 2:1"),
        "{}",
        diagnostic.message
    );
    let diagnostic = refused_in("p = (1, 2)\n? \"x\" + p\n", "module");
    assert!(
        diagnostic
            .message
            .contains("the right operand of `+`, defined by `tuple.new` at 1:5"),
        "{}",
        diagnostic.message
    );
}

/// A `dynamic` argument of a parameter annotated `str` that the analysis
/// does not prove is refused at the argument: an element read from a list, a
/// list, and the element of a loop over a list. The text names the argument,
/// the call and what defines the value.
#[test]
fn a_dynamic_argument_of_a_str_parameter_is_refused_by_name_at_the_argument() {
    let source = format!("{STR_CALLEE}fn g():\n    xs = [1]\n    f(xs[0])\n    return 1\n? g()\n");
    let diagnostic = refused_in(&source, "g");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (5, 7),
        "{diagnostic:?}"
    );
    assert!(
        diagnostic.message.starts_with(
            "argument 1 of `f`, a `dynamic` value for a parameter annotated `str`: defined by \
             `list.get` at 5:7, which is not a string on every path of the function"
        ),
        "{}",
        diagnostic.message
    );

    let source = format!("{STR_CALLEE}? f([1])\n");
    let diagnostic = refused_in(&source, "module");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (3, 5),
        "{diagnostic:?}"
    );
    assert!(
        diagnostic.message.contains(
            "argument 1 of `f`, a `dynamic` value for a parameter annotated `str`: \
                       defined by `list.new` at 3:5"
        ),
        "{}",
        diagnostic.message
    );

    let source = format!("{STR_CALLEE}xs = [1]\n? f(xs)\n");
    let diagnostic = refused_in(&source, "module");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (4, 5),
        "{diagnostic:?}"
    );
    assert!(
        diagnostic.message.contains("defined by `list.new` at 3:6"),
        "{}",
        diagnostic.message
    );

    let source = format!("{STR_CALLEE}xs = [1]\nfor x in xs:\n    f(x)\n");
    let diagnostic = refused_in(&source, "module");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (5, 7),
        "{diagnostic:?}"
    );
    assert!(
        diagnostic.message.contains(
            "argument 1 of `f`, a `dynamic` value for a parameter annotated `str`: \
                       defined by `list.get` at 4:1"
        ),
        "{}",
        diagnostic.message
    );
}

/// The same argument given to a function of another unit of the program, by
/// its name through a `from` import or through the module binding: refused
/// at the argument, the call named as the source writes it.
#[test]
fn an_unproved_argument_of_a_function_of_another_unit_is_refused_as_well() {
    let diagnostic = refused_unit(
        "from util import f\n\nxs = [1]\nf(xs[0])\n",
        &util_name(),
        "module",
    );
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (4, 3),
        "{diagnostic:?}"
    );
    assert!(
        diagnostic.message.starts_with(
            "argument 1 of `f`, a `dynamic` value for a parameter annotated `str`: defined by \
             `list.get` at 4:3"
        ),
        "{}",
        diagnostic.message
    );
    let diagnostic = refused_unit(
        "import util\n\nxs = [1]\nutil.f(xs[0])\n",
        &util_module(),
        "module",
    );
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (4, 8),
        "{diagnostic:?}"
    );
    assert!(
        diagnostic
            .message
            .starts_with("argument 1 of `util.f`, a `dynamic` value for a parameter"),
        "{}",
        diagnostic.message
    );
}

/// A value two paths merge is refused when a path gives it an unproved box,
/// although another gives it a built string: the text names the block whose
/// parameter it is and the block whose edge reaches it with the value that is
/// not a string box. A value a loop carries is refused the same way when a
/// back edge gives it an unproved box.
#[test]
fn a_merged_value_a_path_gives_an_unproved_box_is_refused_naming_that_path() {
    let diagnostic = refused_in(
        "s = \"a\" + \"b\"\nxs = [1]\nif 1:\n    s = xs[0]\n? \"x\" + s\n",
        "module",
    );
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (5, 3),
        "{diagnostic:?}"
    );
    assert!(
        diagnostic
            .message
            .contains("the right operand of `+`, defined by the parameter of block"),
        "{}",
        diagnostic.message
    );
    assert!(
        diagnostic
            .message
            .contains("reaches with a value that is not a string box"),
        "{}",
        diagnostic.message
    );
    let diagnostic = refused_in(
        "s = \"a\"\nxs = [1]\nn = 0\nwhile n < 2:\n    n = n + 1\n    s = xs[0]\n? s + \"c\"\n",
        "module",
    );
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (7, 3),
        "{diagnostic:?}"
    );
    assert!(
        diagnostic.message.contains(
            "the left operand of `+`, defined by the parameter of block b3, which an edge from \
             block b1 reaches with a value that is not a string box"
        ),
        "{}",
        diagnostic.message
    );
    let diagnostic = refused_in(
        "fn f(s: str):\n    ? s\ns = \"a\" + \"b\"\nxs = [1]\nif 1:\n    s = xs[0]\n? f(s)\n",
        "module",
    );
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (7, 5),
        "{diagnostic:?}"
    );
    assert!(
        diagnostic.message.contains(
            "argument 1 of `f`, a `dynamic` value for a parameter annotated `str`: defined by the \
             parameter of block b3, which an edge from block b1 reaches with a value that is not a \
             string box"
        ),
        "{}",
        diagnostic.message
    );
}

/// What the analysis proves stays translated: two `str` values, a `str` a
/// callee returns, a built string, a `str` parameter, a value every path into
/// its block gives a string, a value a loop builds from a string, the
/// character of a loop over a string and the box of a module-level binding
/// that holds a string, as an operand and as an argument. Each passes the
/// verifier of the Typed IR.
#[test]
fn what_the_string_analysis_proves_stays_translated() {
    for source in [
        "? \"x\" + \"y\"\n",
        "fn f() -> str:\n    return \"a\"\n? \"x\" + f()\n? f() + \"x\"\n",
        "? \"x\" + (\"a\" + \"b\")\n",
        "s = \"a\" + \"b\"\n? \"x\" + s\n",
        "fn f(x: str):\n    ? x + \"!\"\n? f(\"a\")\n? f(\"a\" + \"b\")\n",
        "fn f(x: str):\n    ? x\nfn m(x: str):\n    f(x)\n? m(\"a\" + \"b\")\n",
        "fn f(x: str):\n    if 1:\n        t = x\n    else:\n        t = \"y\"\n    ? t == \"a\"\n? f(\"a\" + \"b\")\n",
        "s = \"a\" + \"b\"\nn = 0\nd = s if n < 1 else \"x\"\ne = s if n > 1 else \"x\"\n? d == \"ab\"\n? e + \"!\"\n",
        "s = \"a\"\nn = 0\nwhile n < 2:\n    s = s + \"b\"\n    n = n + 1\n? s == \"abb\"\n? s + \"c\"\n",
        "s = \"abc\"\nfn f(x: str):\n    ? x\nfn read() -> str:\n    return s\nfn c()\n    ? s + \"d\"\n    f(s)\n? read()\nc()\n",
        "fn f(x: str):\n    ? x\nfor c in \"ab\":\n    ? c + \"!\"\n    f(c)\n",
    ] {
        let module = admitted(source);
        verify_module(&module.module)
            .unwrap_or_else(|error| panic!("{source:?}: the verifier refuses it: {error}"));
    }
    // The concatenations of two `str` values build their two boxes and the
    // addition; a `str` a callee returns is a `str` value boxed as one.
    let module = admitted("? \"x\" + \"y\"\n");
    assert_eq!(
        module
            .module
            .functions
            .iter()
            .flat_map(|function| &function.blocks)
            .flat_map(|block| &block.instrs)
            .filter(|instruction| {
                matches!(
                    &instruction.op,
                    Op::DynBinop {
                        op: azro_ir::OperatorCode::Add,
                        ..
                    }
                )
            })
            .count(),
        1
    );
}

/// The result of a call is not decided by the translation, which translates
/// one function and does not hold what its callees return: a callee that
/// returns a built string and a callee that returns a box of another kind on
/// one exit are both admitted, as operands and as arguments. The verifier of
/// the Typed IR, which holds the fact of the module, admits the first and
/// refuses the second; the lowering decides the same on an ordinary file.
#[test]
fn the_result_of_a_call_is_left_to_the_verifier_and_to_the_lowering() {
    let returns_a_string = "fn g():\n    return \"a\" + \"b\"\nfn f(x: str):\n    ? x\n\
                            ? \"x\" + g()\n? g() + \"x\"\n? f(g())\n";
    let module = admitted(returns_a_string);
    assert!(concatenates_a_box_defined_by(&module, is_call));
    verify_module(&module.module).expect("the callee returns a string box on every exit");

    let returns_another_kind = "fn pick(n):\n    if n:\n        return \"a\" + \"b\"\n    return [1]\n\
                                 fn f(x: str):\n    ? x\n? \"x\" + pick(1)\n? f(pick(1))\n";
    let module = admitted(returns_another_kind);
    assert!(concatenates_a_box_defined_by(&module, is_call));
    let report = verify_module(&module.module).expect_err("the verifier refuses the two forms");
    let text = report.to_string();
    assert!(
        text.contains(
            "a dynamic argument of a parameter annotated `str` must be a string box on every edge"
        ) && text.contains("defined by `call`"),
        "{text}"
    );
}

/// A value a loop carries from the result of a call is not decided either:
/// the module holds whether the callee returns a string box on every exit.
/// A value a loop carries from an element read on a back edge is refused.
#[test]
fn a_loop_value_a_call_fills_is_left_to_the_verifier_and_an_unproved_back_edge_is_refused() {
    let call = "fn f(n):\n    if n:\n        return 1\n    return \"x\"\n\
                s = \"a\" + \"b\"\nn = 0\nwhile n < 2:\n    n = n + 1\n    if n > 1:\n        s = f(n)\n    \
                else:\n        s = s + \"c\"\n? s == \"ab\"\n";
    let module = admitted(call);
    verify_module(&module.module).expect_err("the verifier refuses the loop value");
    assert!(!concatenates_a_box_defined_by(&module, is_list_get));

    let element = "s = \"a\" + \"b\"\nxs = [1]\nn = 0\nwhile n < 2:\n    n = n + 1\n    \
                   if n > 1:\n        s = xs[0]\n    else:\n        s = s + \"c\"\n? s == \"ab\"\n";
    let diagnostic = refused_in(element, "module");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (9, 13),
        "{diagnostic:?}"
    );
    assert!(
        diagnostic.message.contains(
            "the left operand of `+`, defined by the parameter of block b1, which an edge from \
             block b8 reaches with a value that is not a string box"
        ),
        "{}",
        diagnostic.message
    );
}

/// The parameter of the function is never a string box for the analysis: a
/// box parameter of a lambda concatenated with a string is refused, the text
/// naming a parameter of the function.
#[test]
fn a_parameter_of_a_lambda_is_refused_as_an_operand_of_a_concatenation() {
    let source = "g = (x) => x + \"!\"\n";
    let diagnostics = refusals(source);
    assert!(
        diagnostics.iter().any(|diagnostic| diagnostic
            .message
            .contains("defined by a parameter of the function")),
        "{diagnostics:?}"
    );
}

/// The refusal of the translation replaces the one of the lowering on an
/// ordinary file: the Typed IR the lowering refuses is never built, so no
/// `dyn.binop AZOP_ADD` of the refused programs reaches it.
#[test]
fn no_refused_program_builds_its_addition_of_two_boxes() {
    for source in [
        "xs = [\"a\"]\n? \"x\" + xs[0]\n",
        "d = {\"k\": 1}\n? d[\"k\"] + \"x\"\n",
    ] {
        assert!(
            translated(source).is_err(),
            "{source:?}: the translation refuses the concatenation"
        );
    }
    let source = format!("{STR_CALLEE}? f([1])\n");
    assert!(
        translated(&source).is_err(),
        "the translation refuses the argument"
    );
}

/// The type of the `str` parameter is what decides the argument: a box given
/// to a parameter of another type stays admitted, as `list.get` defines it.
#[test]
fn a_box_given_to_a_parameter_of_another_type_stays_admitted() {
    let module = admitted("fn g(x):\n    return x\nxs = [1]\n? g(xs[0])\n");
    let calls: Vec<&Op> = module
        .module
        .functions
        .iter()
        .flat_map(|function| &function.blocks)
        .flat_map(|block| &block.instrs)
        .map(|instruction| &instruction.op)
        .filter(|op| matches!(op, Op::Call { .. }))
        .collect();
    assert_eq!(calls.len(), 1, "{calls:?}");
    let g = module
        .module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "g")
        .expect("the callee");
    assert_eq!(g.params[0].ty, Type::Int);
}
