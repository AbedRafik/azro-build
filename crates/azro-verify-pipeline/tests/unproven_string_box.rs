//! The concatenation with `+` of a string and of a box the string analysis of
//! the Typed IR does not prove a string box on every edge of the function
//! (`"x" + xs[0]`, an element read from a list), and a `dynamic` argument of a
//! parameter annotated `str` that the analysis does not prove (`f(xs[0])`).
//! No gate runs on an ordinary file, so the refusal of the lowering named no
//! position; the translation decides the two forms by the same analysis, on
//! the Typed IR of the function once it is built
//! (`translate/string_paths.rs`), and the two guards of the lowering stay
//! (`NOT_A_CONCATENATION` and `UNPROVED_STRING_ARGUMENT`).
//!
//! The concatenation is the dynamic concatenation since AZ-0343 (the plan of
//! the dynamic values, D1 to D8): the translation no longer refuses it, it
//! emits a kind test on the unproved operand, the concatenation on the string
//! arm and `raise.type` on the other arm, and the program decides at run
//! time. The argument stays refused: the callee reads the parameter as a
//! string box without a test. Around the dynamic concatenation stay refused,
//! by name: two operands neither of which the analysis proves, and the
//! concatenation inside a `mem explicit` function (D5).
//!
//! What the analysis proves stays translated as before, with no kind test,
//! and passes the verifier of the Typed IR: two `str` values, a `str` a
//! callee returns, a built string, a value every path into a block gives a
//! string, and the box of a module-level binding that holds a string. The
//! result of a call is decided by a second pass, over the module once every
//! function of it is translated (AZ-0336): whether the callee returns a
//! string box on every exit is a fact of the module (the rule 6 of
//! `azro_ir::strings`), which the pass over a function alone does not hold. A
//! callee that returns a string box on every exit is admitted; one that
//! returns a box of another kind on an exit is refused by name, at the call:
//! the second pass reads the module and cannot rewrite the function, so the
//! dynamic form is built by the pass over the function alone. A call result
//! that reaches its use through a merge or a loop parameter stays with the
//! verifier and the lowering.

use std::collections::BTreeMap;

use azro_ir::verify::verify_module;
use azro_ir::{Op, OperatorCode, Terminator, Type, ValueId};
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

/// A unit that exports three functions: `word`, whose result is `str`; `pick`,
/// whose result is a box that is a string on one exit and a list on the other;
/// and `f`, whose parameter is annotated `str`. Its interface, as the code
/// generation builds it from the Typed IR of the unit.
fn words_interface(module_name: &str) -> Interface {
    let source = "fn word() -> str:\n    return \"a\"\nfn pick(n):\n    if n:\n        return \"a\" \
                  + \"b\"\n    return [1]\nfn f(s: str):\n    ? s\nexport word\nexport pick\nexport f\n";
    let unit = translate_module_with_ownership(&parsed(source), module_name, source)
        .expect("the unit translates");
    let entry = |name: &str| {
        let function = unit
            .module
            .functions
            .iter()
            .find(|function| function.name.as_str() == name)
            .expect("an exported function");
        Entry {
            name: name.to_owned(),
            params: function
                .params
                .iter()
                .map(|param| param.ty.clone())
                .collect(),
            result: function.result.clone(),
            declared: None,
        }
    };
    Interface {
        module_name: module_name.to_owned(),
        entries: vec![entry("word"), entry("pick"), entry("f")],
    }
}

/// The imports of an entry that imports `word`, `pick` and `f` from the unit
/// `util` by their names.
fn words_name() -> Imports {
    let interface = words_interface("util");
    Imports {
        entry: true,
        modules: BTreeMap::new(),
        names: BTreeMap::from([
            ("word".to_owned(), interface.clone()),
            ("pick".to_owned(), interface.clone()),
            ("f".to_owned(), interface),
        ]),
        bodies: Vec::new(),
    }
}

/// The imports of an entry that imports the unit `util` as a module.
fn words_module() -> Imports {
    Imports {
        entry: true,
        modules: BTreeMap::from([("util".to_owned(), words_interface("util"))]),
        names: BTreeMap::new(),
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

/// A dynamic concatenation of a module (AZ-0343): the box the kind test reads
/// and the result of the concatenation of the string arm.
#[derive(Debug)]
struct DynamicConcatenation {
    tested: ValueId,
    result: ValueId,
}

/// The dynamic concatenations of `module`: each `br` whose other edge reaches
/// a block ending with `raise.type AZOP_ADD` and whose string edge reaches a
/// block holding the `dyn.binop AZOP_ADD` on the parameter the edge passes.
fn dynamic_concatenations(module: &TranslatedModule) -> Vec<DynamicConcatenation> {
    let mut found = Vec::new();
    for function in &module.module.functions {
        for block in &function.blocks {
            let Terminator::Br {
                cond,
                then_edge,
                else_edge,
                ..
            } = &block.term
            else {
                continue;
            };
            let arm = function
                .blocks
                .iter()
                .find(|other| other.label == then_edge.target)
                .expect("the string arm is a block of the function");
            let raises = function
                .blocks
                .iter()
                .find(|other| other.label == else_edge.target)
                .is_some_and(|other| {
                    matches!(
                        &other.term,
                        Terminator::RaiseType {
                            op: azro_ir::OperatorCode::Add,
                            ..
                        }
                    )
                });
            if !raises {
                continue;
            }
            let [param] = arm.params.as_slice() else {
                panic!("the string arm takes the tested box alone: {arm:?}");
            };
            assert_eq!(then_edge.args.len(), 1, "{then_edge:?}");
            let result = arm
                .instrs
                .iter()
                .find_map(|instruction| match &instruction.op {
                    Op::DynBinop {
                        op: azro_ir::OperatorCode::Add,
                        lhs,
                        rhs,
                    } if lhs == &param.name || rhs == &param.name => instruction.result.clone(),
                    _ => None,
                })
                .expect("the concatenation of the string arm");
            // The condition reads the kind byte of the tested box twice:
            // `AZVK_STR_STATIC` and `AZVK_STR`, joined by `bor`.
            let or = function
                .blocks
                .iter()
                .flat_map(|other| &other.instrs)
                .find(|instruction| instruction.result.as_ref() == Some(cond))
                .expect("the condition is defined");
            let Op::Binary {
                op: azro_ir::BinaryOp::BOr,
                lhs,
                rhs,
            } = &or.op
            else {
                panic!("the condition is a `bor`: {or:?}");
            };
            let kinds: Vec<azro_ir::Kind> = [lhs, rhs]
                .into_iter()
                .map(|side| {
                    let test = function
                        .blocks
                        .iter()
                        .flat_map(|other| &other.instrs)
                        .find(|instruction| instruction.result.as_ref() == Some(side))
                        .expect("a kind test");
                    let Op::KindTest { operand, kind } = &test.op else {
                        panic!("a side of the condition is a kind test: {test:?}");
                    };
                    assert_eq!(operand, &then_edge.args[0], "{test:?}");
                    *kind
                })
                .collect();
            assert!(
                kinds.contains(&azro_ir::Kind::StrStatic)
                    && kinds.contains(&azro_ir::Kind::Str)
                    && kinds.len() == 2,
                "{or:?}"
            );
            found.push(DynamicConcatenation {
                tested: then_edge.args[0].clone(),
                result,
            });
        }
    }
    found
}

/// The program `source` translates, holds exactly one dynamic concatenation,
/// passes the verifier of the Typed IR, and the plan of the module makes the
/// result of the concatenation a concatenation that may carry a handle (D4).
fn one_dynamic_concatenation(source: &str) -> TranslatedModule {
    let module = admitted(source);
    let found = dynamic_concatenations(&module);
    assert_eq!(found.len(), 1, "{source:?}: {found:?}");
    verify_module(&module.module)
        .unwrap_or_else(|error| panic!("{source:?}: the verifier refuses it: {error}"));
    let plans = azro_ir::strings::ModuleStrings::new(&module.module);
    let (function, result) = module
        .module
        .functions
        .iter()
        .find_map(|function| {
            function
                .blocks
                .iter()
                .flat_map(|block| &block.instrs)
                .any(|instruction| instruction.result.as_ref() == Some(&found[0].result))
                .then(|| (function, found[0].result.clone()))
        })
        .expect("the function of the concatenation");
    let plan = plans.plan(function);
    assert!(plan.concatenations.contains(result.as_str()), "{plan:?}");
    assert!(plan.managed.contains(result.as_str()), "{plan:?}");
    assert!(plan.is_string_box(&result), "{plan:?}");
    module
}

/// The concatenation of a string literal with an element read from a list is
/// the dynamic concatenation (AZ-0343): the translation admits it, in the
/// function that holds it and in the module body, the block of the `+` tests
/// the kind byte of the element, the string arm concatenates and the other
/// arm raises. Before AZ-0343 the translation refused it by name at the `+`
/// (AZ-0324), and before AZ-0324 the lowering alone refused it.
#[test]
fn a_concatenation_with_an_element_read_from_a_list_is_dynamic() {
    let module = one_dynamic_concatenation(
        "fn joined() -> int:\n    xs = [\"a\"]\n    ? \"x\" + xs[0]\n    return 1
? joined()
",
    );
    assert!(
        module
            .module
            .functions
            .iter()
            .any(|function| function.name.as_str() == "joined"),
        "{:?}",
        module.module
    );
    let module = one_dynamic_concatenation("xs = [\"a\"]\n? \"x\" + xs[0]\n");
    let tested = &dynamic_concatenations(&module)[0].tested;
    assert!(
        module
            .module
            .functions
            .iter()
            .flat_map(|function| &function.blocks)
            .flat_map(|block| &block.instrs)
            .any(|instruction| {
                instruction.result.as_ref() == Some(tested)
                    && matches!(instruction.op, Op::ListGet { .. })
            }),
        "the tested box is the element read"
    );
}

/// The operand on the other side takes the dynamic form as the right one,
/// and a value read from a dict, an element of a destructuring and a tuple as
/// well: each is the box the kind test reads.
#[test]
fn the_left_operand_and_every_other_unproved_box_take_the_dynamic_form() {
    let module = one_dynamic_concatenation("xs = [\"a\"]\n? xs[0] + \"x\"\n");
    let tested = &dynamic_concatenations(&module)[0].tested;
    let defined_by = |module: &TranslatedModule, tested: &ValueId, row: fn(&Op) -> bool| {
        module
            .module
            .functions
            .iter()
            .flat_map(|function| &function.blocks)
            .flat_map(|block| &block.instrs)
            .any(|instruction| instruction.result.as_ref() == Some(tested) && row(&instruction.op))
    };
    assert!(defined_by(&module, tested, is_list_get));
    for source in [
        "d = {\"k\": 1}\n? \"x\" + d[\"k\"]\n",
        "d = {\"k\": 1}\n? d[\"k\"] + \"x\"\n",
    ] {
        let module = one_dynamic_concatenation(source);
        let tested = &dynamic_concatenations(&module)[0].tested;
        assert!(
            defined_by(&module, tested, |op| matches!(op, Op::DictGet { .. })),
            "{source:?}"
        );
    }
    one_dynamic_concatenation("xs = [1]\nlet [a] = xs\n? \"x\" + a\n");
    let module = one_dynamic_concatenation("p = (1, 2)\n? \"x\" + p\n");
    let tested = &dynamic_concatenations(&module)[0].tested;
    assert!(
        defined_by(&module, tested, |op| matches!(op, Op::TupleNew { .. })),
        "{:?}",
        module.module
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

/// A value two paths merge takes the dynamic form when a path gives it an
/// unproved box, although another gives it a built string: the kind test
/// decides at run time. A value a loop carries takes it the same way when a
/// back edge gives it an unproved box. The same value as an argument of a
/// parameter annotated `str` stays refused, with the text naming the block
/// whose parameter it is and the block whose edge reaches it with a value
/// that is not a string box.
#[test]
fn a_merged_value_a_path_gives_an_unproved_box_is_dynamic_and_stays_refused_as_an_argument() {
    one_dynamic_concatenation("s = \"a\" + \"b\"\nxs = [1]\nif 1:\n    s = xs[0]\n? \"x\" + s\n");
    one_dynamic_concatenation(
        "s = \"a\"\nxs = [1]\nn = 0\nwhile n < 2:\n    n = n + 1\n    s = xs[0]\n? s + \"c\"\n",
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

/// Whether `module` holds a `value.text` row: a part an interpolation spells
/// instead of joining the box of a value.
fn spells_a_value(module: &TranslatedModule) -> bool {
    module
        .module
        .functions
        .iter()
        .flat_map(|function| &function.blocks)
        .flat_map(|block| &block.instrs)
        .any(|instruction| matches!(instruction.op, Op::ValueText { .. }))
}

fn is_err_take(op: &Op) -> bool {
    matches!(op, Op::ErrTake)
}

/// The text a `catch` takes is a string box that carries a handle (AZ-0338,
/// the decision (B-47)): the concatenation with it, the interpolation of it,
/// its comparison with a string and its passage to a parameter annotated
/// `str` are admitted by the translation, at the top level and inside a
/// function, and pass the verifier of the Typed IR. The interpolation joins
/// the box of the take as it is: the concatenation reads it and no
/// `value.text` spells it. Before, the translation took the text for a built
/// string but the string analysis of the Typed IR proved nothing of
/// `err.take`, so the pass of AZ-0324 refused the two forms by name.
#[test]
fn the_text_a_catch_takes_is_admitted_in_a_concatenation_and_an_interpolation() {
    for source in [
        "try\n    ? 1 // 0\ncatch e\n    ? \"x\" + e\n",
        "try\n    ? 1 // 0\ncatch e\n    ? e + \"x\"\n",
        "try\n    ? 1 // 0\ncatch e\n    ? $\"Error: $e\"\nfinally\n    ? \"Cleanup always runs\"\n",
        "try\n    ? 1 // 0\ncatch e\n    ? e == \"x\"\n",
        "fn f(s: str)\n    ? s\ntry\n    ? 1 // 0\ncatch e\n    f(e)\n",
        "fn boom()\n    ? 1 // 0\nfn f() -> int\n    try\n        boom()\n    catch e\n        \
         ? \"x\" + e\n        ? $\"Error: $e\"\n    return 0\n? f()\n",
    ] {
        let module = admitted(source);
        verify_module(&module.module)
            .unwrap_or_else(|error| panic!("{source:?}: the verifier refuses it: {error}"));
    }
    let module = admitted("try\n    ? 1 // 0\ncatch e\n    ? $\"Error: $e\"\n");
    assert!(
        concatenates_a_box_defined_by(&module, is_err_take),
        "{:?}",
        module.module
    );
    assert!(!spells_a_value(&module), "{:?}", module.module);
    // The admission rests on the rule of the string analysis: the plan of
    // the module proves the result of the take a string box.
    let plans = azro_ir::strings::ModuleStrings::new(&module.module);
    let (function, taken) = module
        .module
        .functions
        .iter()
        .find_map(|function| {
            function
                .blocks
                .iter()
                .flat_map(|block| &block.instrs)
                .find(|instruction| matches!(instruction.op, Op::ErrTake))
                .and_then(|instruction| Some((function, instruction.result.clone()?)))
        })
        .expect("the module takes the error");
    assert!(
        plans.plan(function).is_string_box(&taken),
        "{:?}",
        plans.plan(function)
    );
}

/// A callee whose result is a box that is a string on one exit and a list on
/// the other: a call of it is a box the module does not prove a string box.
const PICK: &str = "fn pick(n):\n    if n:\n        return \"a\" + \"b\"\n    return [1]\n";

/// A call result the module does not prove a string box is refused by the
/// translation, by name and at the call (AZ-0336): whether the callee returns
/// a string box on every exit is a fact of the module, which the pass over the
/// module holds once every function is translated, as the verifier and the
/// lowering do. The diagnostic stands at the call whose result is the box, in
/// the function that holds the form, and its text is that of the two refusals
/// of AZ-0324, naming the call at its position: the right and the left operand
/// of `+`, an argument of a parameter annotated `str`, at the top level and
/// inside a function. Before AZ-0336 the translation admitted the four and the
/// lowering refused them alone, without a position.
#[test]
fn a_call_result_the_callee_does_not_prove_a_string_box_is_refused_at_the_call() {
    let diagnostic = refused_in(&format!("{PICK}? \"x\" + pick(1)\n"), "module");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (5, 9),
        "{diagnostic:?}"
    );
    assert!(
        diagnostic.message.starts_with(
            "the concatenation with `+` of a string and of a value the string analysis does not \
             prove a string box on every edge of the function: the right operand of `+`, defined \
             by `call` at 5:9, is not a string on every path"
        ),
        "{}",
        diagnostic.message
    );

    let diagnostic = refused_in(&format!("{PICK}? pick(1) + \"x\"\n"), "module");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (5, 3),
        "{diagnostic:?}"
    );
    assert!(
        diagnostic.message.contains(
            "the left operand of `+`, defined by `call` at 5:3, is not a string on every path"
        ),
        "{}",
        diagnostic.message
    );

    let source = format!("{PICK}{STR_CALLEE}? f(pick(1))\n");
    let diagnostic = refused_in(&source, "module");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (7, 5),
        "{diagnostic:?}"
    );
    assert!(
        diagnostic.message.starts_with(
            "argument 1 of `f`, a `dynamic` value for a parameter annotated `str`: defined by \
             `call` at 7:5, which is not a string on every path of the function"
        ),
        "{}",
        diagnostic.message
    );

    let source = format!("{PICK}fn h():\n    ? \"x\" + pick(1)\n    return 1\n? h()\n");
    let diagnostic = refused_in(&source, "h");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (6, 13),
        "{diagnostic:?}"
    );
    assert!(
        diagnostic.message.contains(
            "the right operand of `+`, defined by `call` at 6:13, is not a string on every path"
        ),
        "{}",
        diagnostic.message
    );
}

/// The refusal names what to do instead: a call of a function that returns a
/// string on every exit, which the pass over the module proves, is among the
/// strings the analysis proves.
#[test]
fn the_refusal_of_a_call_result_names_a_callee_that_returns_a_string_on_every_exit() {
    let diagnostic = refused_in(&format!("{PICK}? \"x\" + pick(1)\n"), "module");
    assert!(
        diagnostic.message.ends_with(
            "concatenate two strings the analysis proves (a `str` value, a built string, or a \
             value every path into its block gives a string, or a call of a function that returns \
             a string on every exit)"
        ),
        "{}",
        diagnostic.message
    );
}

/// A callee that returns a string box on every exit is admitted, as an
/// operand of a concatenation and as an argument of a parameter annotated
/// `str`, and passes the verifier of the Typed IR: a built string on every
/// exit; a built string on one exit and a `str` on the other; the result of
/// its own call of such a callee; its own result on a recursive exit beside a
/// built string, which the greatest fixpoint of the rule 6 proves. The
/// concatenation is built on the box the call gives.
#[test]
fn a_callee_returning_a_string_box_on_every_exit_is_admitted() {
    for source in [
        "fn g():\n    return \"a\" + \"b\"\nfn f(x: str):\n    ? x\n? \"x\" + g()\n? g() + \"x\"\n? f(g())\n",
        "fn g(n):\n    if n:\n        return \"a\" + \"b\"\n    return \"c\"\nfn f(x: str):\n    ? x\n\
         ? \"x\" + g(1)\n? f(g(1))\n",
        "fn h():\n    return \"a\" + \"b\"\nfn g():\n    return h()\nfn f(x: str):\n    ? x\n\
         ? \"x\" + g()\n? f(g())\n",
        "fn g(n):\n    if n:\n        return g(n - 1)\n    return \"a\" + \"b\"\nfn f(x: str):\n    ? x\n\
         ? \"x\" + g(2)\n? f(g(2))\n",
    ] {
        let module = admitted(source);
        assert!(
            concatenates_a_box_defined_by(&module, is_call),
            "{source:?}: the concatenation takes the box of the call"
        );
        verify_module(&module.module)
            .unwrap_or_else(|error| panic!("{source:?}: the verifier refuses it: {error}"));
    }
}

/// A callee of another unit is a declaration, whose body the translation does
/// not read: its declared result decides, as the interface does. A `str`
/// result is a `str` value, which the concatenation boxes and the parameter
/// receives; a `dynamic` result is a string box on no exit, so the call is
/// refused at its position, through a `from` import and through the module
/// binding, as an operand and as an argument. The argument of a function of
/// another unit is named as one: the Typed IR holds the symbol of the callee,
/// not the name the source gives the call.
#[test]
fn a_callee_of_another_unit_is_decided_by_its_declared_result() {
    for (source, imports) in [
        (
            "from util import word\nfrom util import f\n? \"x\" + word()\n? f(word())\n",
            words_name(),
        ),
        (
            "import util\n? \"x\" + util.word()\n? util.f(util.word())\n",
            words_module(),
        ),
    ] {
        let unit = translate_unit(&parsed(source), "main", source, &imports)
            .unwrap_or_else(|error| panic!("{source:?}: refused: {error:?}"));
        verify_module(&unit.module)
            .expect("the `str` result of a callee of another unit is admitted");
    }

    let source = "from util import pick\n? \"x\" + pick(1)\n";
    let diagnostic = refused_unit(source, &words_name(), "module");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (2, 9),
        "{diagnostic:?}"
    );
    assert!(
        diagnostic.message.contains(
            "the right operand of `+`, defined by `call` at 2:9, is not a string on every path"
        ),
        "{}",
        diagnostic.message
    );

    let source = "import util\n? util.pick(1) + \"x\"\n";
    let diagnostic = refused_unit(source, &words_module(), "module");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (2, 3),
        "{diagnostic:?}"
    );
    assert!(
        diagnostic.message.contains(
            "the left operand of `+`, defined by `call` at 2:3, is not a string on every path"
        ),
        "{}",
        diagnostic.message
    );

    let source = "from util import f\nfrom util import pick\n? f(pick(1))\n";
    let diagnostic = refused_unit(source, &words_name(), "module");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (3, 5),
        "{diagnostic:?}"
    );
    assert!(
        diagnostic.message.starts_with(
            "argument 1 of a function of another unit, a `dynamic` value for a parameter annotated `str`: defined by \
             `call` at 3:5, which is not a string on every path of the function"
        ),
        "{}",
        diagnostic.message
    );

    let source = "import util\n? util.f(util.pick(1))\n";
    let diagnostic = refused_unit(source, &words_module(), "module");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (2, 10),
        "{diagnostic:?}"
    );
    assert!(
        diagnostic.message.starts_with(
            "argument 1 of a function of another unit, a `dynamic` value for a parameter annotated \
             `str`: defined by `call` at 2:10, which is not a string on every path of the function"
        ),
        "{}",
        diagnostic.message
    );
}

/// The pass over the module reads the Typed IR of every function of it, the
/// functions lifted from a nested function, a lambda and the body of a `try`
/// included: the same form inside one of them is refused at the call, in the
/// lifted function.
#[test]
fn a_call_result_inside_a_lifted_function_is_refused_at_the_call() {
    let nested = format!(
        "{PICK}fn outer():\n    fn inner():\n        return \"x\" + pick(1)\n    return inner()\n? outer()\n"
    );
    let diagnostics = refusals(&nested);
    let nested: Vec<_> = diagnostics
        .iter()
        .filter(|diagnostic| diagnostic.function.starts_with("<fn inner"))
        .collect();
    assert_eq!(nested.len(), 1, "{diagnostics:?}");
    assert_eq!(
        (nested[0].line, nested[0].column),
        (7, 22),
        "{diagnostics:?}"
    );
    assert!(
        nested[0].message.contains(
            "the right operand of `+`, defined by `call` at 7:22, is not a string on every path"
        ),
        "{diagnostics:?}"
    );

    let lambda = format!("{PICK}k = () => \"x\" + pick(1)\n");
    let diagnostics = refusals(&lambda);
    assert!(
        diagnostics.iter().any(|diagnostic| {
            diagnostic
            .function
            .starts_with("<lambda")
            && (diagnostic.line, diagnostic.column) == (5, 17)
            && diagnostic.message.contains(
                "the right operand of `+`, defined by `call` at 5:17, is not a string on every path"
            )
        }),
        "{diagnostics:?}"
    );
}

/// A call result that reaches its use through a merge or a loop parameter is
/// not decided by the pass over the module, which decides a call result at
/// its use alone: the translation admits it and the verifier of the Typed IR,
/// which holds the whole fact, refuses the forms it decides (an argument, a
/// comparison); the lowering refuses the others. A value a loop carries from
/// an element read on a back edge takes the dynamic form for the `+` inside
/// the loop (AZ-0343), and the comparison after the loop is refused by the
/// verifier, which admits a box only when the analysis proves it.
#[test]
fn a_call_result_through_a_merge_or_a_loop_parameter_stays_with_the_verifier() {
    let call = "fn f(n):\n    if n:\n        return 1\n    return \"x\"\n\
                s = \"a\" + \"b\"\nn = 0\nwhile n < 2:\n    n = n + 1\n    if n > 1:\n        s = f(n)\n    \
                else:\n        s = s + \"c\"\n? s == \"ab\"\n";
    let module = admitted(call);
    // Since AZ-0359 the comparison after the loop takes a string kind test
    // on its parameter, so the verifier admits it.
    verify_module(&module.module).expect("the verifier admits the loop comparison");
    assert!(!concatenates_a_box_defined_by(&module, is_list_get));

    let merged = "fn f(n):\n    if n:\n        return 1\n    return \"x\"\nfn g(s: str):\n    ? s\n\
                  s = \"a\" + \"b\"\nif 1:\n    s = f(1)\n? g(s)\n";
    let module = admitted(merged);
    let report =
        verify_module(&module.module).expect_err("the verifier refuses the merged argument");
    assert!(
        report.to_string().contains(
            "a dynamic argument of a parameter annotated `str` must be a string box on every edge"
        ),
        "{report}"
    );

    let element = "s = \"a\" + \"b\"\nxs = [1]\nn = 0\nwhile n < 2:\n    n = n + 1\n    \
                   if n > 1:\n        s = xs[0]\n    else:\n        s = s + \"c\"\n? s == \"ab\"\n";
    let module = admitted(element);
    assert_eq!(
        dynamic_concatenations(&module).len(),
        1,
        "the `+` inside the loop takes the dynamic form: {:?}",
        module.module
    );
    verify_module(&module.module)
        .expect("the verifier admits the comparison through its kind test");
    assert!(
        module
            .module
            .functions
            .iter()
            .flat_map(|function| &function.blocks)
            .flat_map(|block| &block.instrs)
            .any(|instruction| matches!(instruction.op, Op::KindTest { .. })),
        "a string kind test on the comparison after the loop"
    );
}

/// The parameter of a function is never a string box for the analysis: a box
/// parameter of a lambda concatenated with a string takes the dynamic form,
/// inside the lifted function; the concatenation of two such parameters is
/// refused, since the analysis proves neither operand.
#[test]
fn a_parameter_of_a_lambda_takes_the_dynamic_form_as_an_operand() {
    let source = "g = (x) => x + \"!\"\n? g(\"a\")\n";
    let module = admitted(source);
    let found = dynamic_concatenations(&module);
    assert_eq!(found.len(), 1, "{found:?}");
    verify_module(&module.module).expect("the verifier admits the lifted function");
    let lifted = module
        .module
        .functions
        .iter()
        .find(|function| function.name.as_str().starts_with("<lambda"))
        .expect("the lifted function");
    assert!(
        lifted.blocks.iter().any(|block| {
            matches!(
                &block.term,
                Terminator::RaiseType {
                    op: azro_ir::OperatorCode::Add,
                    ..
                }
            )
        }),
        "{lifted:?}"
    );
}

/// Two boxes neither of which the analysis proves a string box make no
/// dynamic concatenation (D5 of the plan of the dynamic values): `+` on two
/// boxes the translation does not know to be strings is the arithmetic on two
/// boxes, a `dyn.binop AZOP_ADD` through R12 since AZ-0354 (before, two
/// unboxes through R16), and no kind test and no `raise.type` is built for it.
/// The translation refuses by name a concatenation it noted with two unproved
/// operands, a form no source reaches today; a chain of dynamic results is
/// the admitted form: each result is a string box, so the `+` that reads one
/// is a concatenation R18 lowers with no kind test of its own.
#[test]
fn unproven_both_is_the_dynamic_arithmetic() {
    let module = admitted("xs = [\"a\"]\n? xs[0] + xs[1]\n");
    assert!(
        dynamic_concatenations(&module).is_empty(),
        "{:?}",
        module.module
    );
    assert!(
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
                        op: OperatorCode::Add,
                        ..
                    }
                )
            })
            .count()
            == 1,
        "one dynamic addition through R12: {:?}",
        module.module
    );
    assert!(
        module
            .module
            .functions
            .iter()
            .flat_map(|function| &function.blocks)
            .all(|block| !matches!(block.term, Terminator::RaiseType { .. })),
        "{:?}",
        module.module
    );
    // A chain: one kind test on the unproved leaf, then the concatenations
    // of its result with the literals.
    let module = one_dynamic_concatenation("d = {\"k\": 1}\n? \"a\" + d[\"k\"] + \"b\"\n");
    let additions = module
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
        .count();
    assert_eq!(
        additions, 2,
        "two concatenations, the first one alone dynamic"
    );
}

/// The argument of a parameter annotated `str` that the analysis does not
/// prove stays refused (D5; AZ-0324): the callee reads the parameter as a
/// string box without a test, so the dynamic concatenation admits nothing
/// for it.
#[test]
fn unproven_argument_stays_refused() {
    let source = format!(
        "{STR_CALLEE}fn g():\n    d = {{\"k\": 1}}\n    f(d[\"k\"])\n    \
                         ? \"x\" + d[\"k\"]\n    return 1\n? g()\n"
    );
    let diagnostic = refused_in(&source, "g");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (5, 7),
        "{diagnostic:?}"
    );
    assert!(
        diagnostic.message.starts_with(
            "argument 1 of `f`, a `dynamic` value for a parameter annotated `str`: defined by \
             `dict.get` at 5:7, which is not a string on every path of the function"
        ),
        "{}",
        diagnostic.message
    );
    // Without the argument, the same function translates: the concatenation
    // is dynamic.
    one_dynamic_concatenation(
        "fn g():\n    d = {\"k\": 1}\n    ? \"x\" + d[\"k\"]\n    return 1\n? g()\n",
    );
}

/// The concatenation inside a `mem explicit` function stays refused with
/// E-MEM-MANAGED (D5): it creates a managed object, which the call path of
/// such a function holds none of, so no kind test and no service of the
/// concatenation enters it. A box operand is refused there before the `+` (a
/// managed read, or a parameter annotated `str`), so the rule is read on two
/// literals.
#[test]
fn unproven_explicit_stays_refused() {
    let source = "fn f() mem explicit:\n    ? \"a\" + \"b\"\n";
    let diagnostic = refused_in(source, "f");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (2, 7),
        "{diagnostic:?}"
    );
    for part in [
        "the concatenation of two strings with `+` or `+=`, which creates a managed object",
        "a `mem explicit` function creates no managed object",
        "E-MEM-MANAGED",
    ] {
        assert!(
            diagnostic.message.contains(part),
            "{:?} does not name {part:?}",
            diagnostic.message
        );
    }
}

/// A refused program builds no `dyn.binop AZOP_ADD` for the form the refusal
/// names: the Typed IR the lowering refuses is never built. The argument is
/// refused; the concatenation with one unproved box builds its addition on
/// the string arm of its kind test.
#[test]
fn no_refused_program_builds_its_addition_of_two_boxes() {
    let source = format!("{STR_CALLEE}? f([1])\n");
    assert!(
        translated(&source).is_err(),
        "the translation refuses the argument"
    );
    one_dynamic_concatenation("xs = [\"a\"]\n? \"x\" + xs[0]\n");
    one_dynamic_concatenation("d = {\"k\": 1}\n? d[\"k\"] + \"x\"\n");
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
