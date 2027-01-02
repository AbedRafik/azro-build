//! The unary operators and the conditions on a box the translation does not
//! prove (AZ-0360; the slice 4c of the plan of the dynamic values, the
//! decision (B-79)): the services R11 `azro_dy_unop` and R15 `azro_dy_truthy`
//! decide at run time by the kind of the box, so the translation emits the
//! dynamic rows the Typed IR holds for them, `dyn.unop` and `dyn.truthy`, with
//! no kind test and no unboxing through R16. Before the slice `-x` and `~x`
//! on such a box were refused by name ("the unary operator `-` on a boxed
//! value") and a condition on it too ("a condition that is a boxed value");
//! `not x` and the operands of `and` / `or` take the condition, so they were
//! refused with it.
//!
//! What the translation proves stays static: an `int` takes `ineg`, `bnot`
//! and `truthy`; a `bool` is its own condition; a `str` its length. Around the
//! dynamic rows stay refused, by name: an operand of a known kind the
//! operator takes no (`-true`, `-"a"`, `~1.0`), a `float` and a function as a
//! condition, the forms inside a `mem explicit` function (the decision
//! (B-77): the dynamic rule applies to the ordinary domain alone), a verified
//! file, and a nullable binding (AZ-0208).

use azro_ir::verify::verify_module as verify_typed_ir;
use azro_ir::{Op, Type};
use azro_verify_pipeline::{
    MODULE_BODY, TranslateError, TranslatedModule, TranslationDiagnostic,
    translate_module_with_ownership, verify_module,
};

fn parsed(source: &str) -> azro_ast::Module {
    azro_parser::parse(source).expect("the source parses")
}

fn translated(source: &str) -> Result<TranslatedModule, TranslateError> {
    translate_module_with_ownership(&parsed(source), "program", source)
}

/// The translation of `source`, which the native entry admits and the
/// verifier of the Typed IR accepts.
fn admitted(source: &str) -> TranslatedModule {
    let module =
        translated(source).unwrap_or_else(|error| panic!("{source:?}: refused: {error:?}"));
    let verdict = verify_typed_ir(&module.module);
    assert!(
        verdict.is_ok(),
        "{source:?}: the verifier of the Typed IR refuses the module: {:?}",
        verdict
    );
    module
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

/// The one diagnostic of the refusal of `source` in `function`.
fn refused_in(source: &str, function: &str) -> TranslationDiagnostic {
    let diagnostics = refusals(source);
    let found: Vec<_> = diagnostics
        .iter()
        .filter(|diagnostic| diagnostic.function == function)
        .collect();
    assert_eq!(found.len(), 1, "{source:?}: {diagnostics:?}");
    found[0].clone()
}

/// The instructions of `function` of the module, in the textual form of the
/// Typed IR.
fn lines_of(module: &TranslatedModule, function: &str) -> Vec<String> {
    module
        .module
        .functions
        .iter()
        .filter(|f| f.name.as_str() == function)
        .flat_map(|f| f.blocks.iter())
        .flat_map(|block| block.instrs.iter())
        .map(azro_ir::printer::print_instruction)
        .collect()
}

/// The instructions of the module body, in the textual form of the Typed IR.
fn body_lines(module: &TranslatedModule) -> Vec<String> {
    lines_of(module, MODULE_BODY)
}

/// The `dyn.unop` codes of the lines, in order.
fn unops(lines: &[String]) -> Vec<String> {
    lines
        .iter()
        .filter(|line| line.contains("dyn.unop "))
        .map(|line| {
            line.split("dyn.unop ")
                .nth(1)
                .and_then(|rest| rest.split(' ').next())
                .unwrap_or_default()
                .to_owned()
        })
        .collect()
}

/// The source `d = {"k": 1, "j": 2}` then the statement `statement`: `d["k"]`
/// is a box the translation proves nothing of.
fn with_a_box(statement: &str) -> String {
    format!("d = {{\"k\": 1, \"j\": 2}}\n{statement}\n")
}

/// `-x` and `~x` on a box the translation does not prove are `dyn.unop` with
/// the code of the operator (`AZOP_NEG`, `AZOP_BITNOT`), on the box as it
/// is: no `unbox` through R16, no refusal.
#[test]
fn the_unary_operators_on_an_unproved_box_are_dynamic() {
    for (statement, code) in [
        ("? -d[\"k\"]\n", "AZOP_NEG"),
        ("? ~d[\"k\"]\n", "AZOP_BITNOT"),
    ] {
        let module = admitted(&with_a_box(statement));
        let lines = body_lines(&module);
        assert_eq!(
            unops(&lines),
            [code],
            "{statement:?}:\n{}",
            lines.join("\n")
        );
        assert!(
            lines.iter().all(|line| !line.contains("unbox")),
            "{statement:?}: nothing is unboxed:\n{}",
            lines.join("\n")
        );
        assert!(
            lines.iter().all(|line| !line.contains("kind.test")),
            "{statement:?}: no kind test:\n{}",
            lines.join("\n")
        );
    }
}

/// `not x` on a box the translation does not prove is `dyn.truthy` negated:
/// the condition goes through R15, and no `truthy` row is built on the box.
#[test]
fn the_negation_of_an_unproved_box_is_dyn_truthy() {
    let module = admitted(&with_a_box("? not d[\"k\"]\n"));
    let lines = body_lines(&module);
    assert_eq!(
        lines
            .iter()
            .filter(|line| line.contains("dyn.truthy"))
            .count(),
        1,
        "{}",
        lines.join("\n")
    );
    assert!(
        lines.iter().all(|line| !line.contains(" truthy ")),
        "no static truthiness on a box:\n{}",
        lines.join("\n")
    );
}

/// The conditions of `if` and `not`, the left operand of `and` / `or` and the
/// condition of a `while` on a box the translation does not prove are
/// `dyn.truthy`: one per condition. `a and b` tests `a` alone and gives `b`
/// as it is, as the short-circuit does; a `while` whose condition is `a and
/// b` on two boxes tests the box `and` returns too, so it holds two. The
/// value of `and` / `or` on a box beside a scalar stays refused by the rule
/// of their common type ("a logical operator on a boxed value"), which is
/// about the value of the expression, not its condition.
#[test]
fn the_conditions_on_an_unproved_box_are_dyn_truthy() {
    for (statement, count) in [
        ("if d[\"k\"]\n    ? 1\n", 1),
        (
            "let n = 0\nwhile d[\"k\"] and d[\"j\"]\n    n = n + 1\n? n\n",
            2,
        ),
        ("? d[\"k\"] or d[\"j\"]\n", 1),
        ("? d[\"k\"] and d[\"j\"]\n", 1),
    ] {
        let module = admitted(&with_a_box(statement));
        let lines = body_lines(&module);
        assert_eq!(
            lines
                .iter()
                .filter(|line| line.contains("dyn.truthy"))
                .count(),
            count,
            "{statement:?}:\n{}",
            lines.join("\n")
        );
    }
}

/// The finding F3 of LANG-B23 lifted: `x = "a"` then `x = 1` is a binding of
/// two kinds a function reads as a box; `if x` is `dyn.truthy` on its load,
/// where the base refused "a condition that is a boxed value".
#[test]
fn a_condition_on_a_two_kind_binding_is_dyn_truthy() {
    let module = admitted("x = \"a\"\nx = 1\nfn f()\n    if x\n        ? 1\n    return 0\n? f()\n");
    let lines = lines_of(&module, "f");
    assert_eq!(
        lines
            .iter()
            .filter(|line| line.contains("dyn.truthy"))
            .count(),
        1,
        "{}",
        lines.join("\n")
    );
    let load = lines
        .iter()
        .position(|line| line.contains("load.global"))
        .expect("the load of `x`");
    let truth = lines
        .iter()
        .position(|line| line.contains("dyn.truthy"))
        .expect("the truthiness");
    assert!(
        load < truth,
        "the condition follows the load:\n{}",
        lines.join("\n")
    );
}

/// A value of a union type is a box every kind of which R15 tests: the
/// value of `x or ""`, `union(int, str)`, is a
/// condition through `dyn.truthy` on its box, where the base refused the
/// condition by name ("a condition that is a value of several possible
/// types"). The verifier of the Typed IR admits the row on the union operand.
#[test]
fn a_condition_on_a_union_value_is_dyn_truthy() {
    let module =
        admitted("fn f(x)\n    y = x or \"\"\n    if y\n        ? 1\n    return 0\n? f(0)\n");
    let lines = lines_of(&module, "f");
    assert_eq!(
        lines
            .iter()
            .filter(|line| line.contains("dyn.truthy"))
            .count(),
        1,
        "{}",
        lines.join("\n")
    );
    let f = module
        .module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "f")
        .expect("`f`");
    let tested = f
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .find_map(|instruction| match &instruction.op {
            Op::DynTruthy { operand } => Some(operand.clone()),
            _ => None,
        })
        .expect("the `dyn.truthy` of the condition");
    let union = f
        .blocks
        .iter()
        .find_map(|block| {
            block
                .params
                .iter()
                .find(|param| param.name == tested)
                .map(|param| param.ty.clone())
        })
        .unwrap_or_else(|| {
            panic!(
                "the operand of `dyn.truthy` is a parameter of a block:\n{}",
                lines.join("\n")
            )
        });
    assert_eq!(
        union,
        Type::Union(vec![Type::Int, Type::Str]),
        "{}",
        lines.join("\n")
    );
}

/// The principal outcome of the card translates: `x = "a"` at the top level,
/// a function reading `if x` prints `yes`; the module passes the verifier of
/// the Typed IR, and the function holds one `dyn.truthy` and its `err` block
/// (R15 returns a status).
#[test]
fn a_function_reading_a_string_binding_tests_it_through_dyn_truthy() {
    let module = admitted("x = \"a\"\nfn f()\n    if x\n        ? \"yes\"\n    return 0\n? f()\n");
    let f = module
        .module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "f")
        .expect("`f`");
    let lines = lines_of(&module, "f");
    assert_eq!(
        lines
            .iter()
            .filter(|line| line.contains("dyn.truthy"))
            .count(),
        1,
        "{}",
        lines.join("\n")
    );
    assert!(
        f.blocks.iter().any(|block| block.label.as_str() == "err"),
        "the function has its `err` block: {:?}",
        f.blocks
            .iter()
            .map(|block| block.label.as_str())
            .collect::<Vec<_>>()
    );
}

/// A built string is a box typed `dynamic`: its condition is `dyn.truthy`
/// too (the base refused it by name, AZ-0213), decided at run time by its
/// length.
#[test]
fn a_built_string_is_a_condition_through_dyn_truthy() {
    let module = admitted("? not \"\" + \"a\"\n");
    let lines = body_lines(&module);
    assert_eq!(
        lines
            .iter()
            .filter(|line| line.contains("dyn.truthy"))
            .count(),
        1,
        "{}",
        lines.join("\n")
    );
}

/// What the translation proves stays static: `x = 2` then `? -x` is `ineg`,
/// `? ~x` is `bnot`, `? not 0` is `truthy`, `x = "a"` then `? not x` reads
/// the length of the local. A guard green on the base.
#[test]
fn the_proved_scalars_keep_their_rows() {
    let module = admitted("x = 2\n? -x\n? ~x\n? not 0\n");
    let lines = body_lines(&module);
    for row in ["ineg", "bnot", " truthy "] {
        assert!(
            lines.iter().any(|line| line.contains(row)),
            "{row}: {}",
            lines.join("\n")
        );
    }
    assert!(unops(&lines).is_empty(), "{}", lines.join("\n"));
    assert!(
        lines.iter().all(|line| !line.contains("dyn.truthy")),
        "{}",
        lines.join("\n")
    );
    let text = admitted("s = \"a\"\n? not s\n");
    let lines = body_lines(&text);
    assert!(
        lines.iter().all(|line| !line.contains("dyn.")),
        "a `str` the body holds is not dynamic:\n{}",
        lines.join("\n")
    );
}

/// An operand of a known kind the unary operators take no instruction for
/// stays refused by name (AZ-0163): a `bool`, a `str`, the null value and a
/// function under `-`; a `float`, a `str` and the null value under `~`. A
/// guard green on the base.
#[test]
fn the_unary_operators_on_a_known_kind_stay_refused_by_name() {
    for (source, construct) in [
        ("x = -true\n", "the unary operator `-` on a `bool`"),
        ("x = -\"a\"\n", "the unary operator `-` on a `str`"),
        ("x = -null\n", "the unary operator `-` on the null value"),
        ("x = ~1.0\n", "the operator `~` on a `float`"),
        ("x = ~\"a\"\n", "the operator `~` on a `str`"),
        ("x = ~null\n", "the operator `~` on the null value"),
    ] {
        let diagnostics = refusals(source);
        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.message.contains(construct)),
            "{source:?}: {diagnostics:?}"
        );
    }
}

/// A `float`, a function and a nullable binding stay refused as a condition,
/// by name: a `float` is a scalar the native entry has no truthiness for, a
/// function a value of a known kind, and a binding annotated `T?` narrows by
/// a test before it decides (AZ-0208). A guard green on the base.
#[test]
fn a_float_a_function_and_a_nullable_binding_stay_refused_as_a_condition() {
    for (source, construct) in [
        ("? not 1.0\n", "a condition that is a `float`"),
        (
            "fn f()\n    return 1\n? not f\n",
            "a condition that is a function",
        ),
        (
            "fn show(maybe: int?)\n    if maybe\n        ? 1\n    done = 1\n",
            "of type `int?`, which may be null",
        ),
    ] {
        let diagnostics = refusals(source);
        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.message.contains(construct)),
            "{source:?}: {diagnostics:?}"
        );
    }
}

/// Inside a `mem explicit` function no box exists: a dict literal is refused
/// by name there (E-MEM-MANAGED), so a condition or a unary operator on a box
/// of the function is refused with it, and the dynamic rows are never built
/// in the explicit domain (the decision (B-77)). A guard green on the base.
#[test]
fn the_dynamic_rows_stay_out_of_a_mem_explicit_function() {
    for source in [
        "fn f() mem explicit:\n    d = {\"k\": 1}\n    if d[\"k\"]\n        return 1\n    return 0\n? f()\n",
        "fn f() mem explicit:\n    d = {\"k\": 1}\n    ? -d[\"k\"]\n    return 0\n? f()\n",
    ] {
        let diagnostic = refused_in(source, "f");
        assert!(
            diagnostic.message.contains("E-MEM-MANAGED"),
            "{source:?}: {diagnostic:?}"
        );
    }
}

/// The forms of a verified file stay refused: its gate translates in the mode
/// of the verification, where no dynamic form exists. A guard green on the
/// base.
#[test]
fn the_forms_of_a_verified_file_stay_refused() {
    let source = "@verify all\nfn small(n)\n    return n + 1\n? small(3)\nd = {\"k\": 1}\n? -d[\"k\"]\nif d[\"k\"]\n    ? 1\n";
    let report = verify_module(&parsed(source), &Default::default(), source);
    assert!(!report.artifact_permitted, "{:?}", report.diagnostics);
}

/// The result of a `dyn.unop` is a box the verifier types `dynamic`: it
/// flows to a print, to a binding of the module body and to the condition of
/// an `if`, which is a second dynamic row on it.
#[test]
fn the_result_of_a_dyn_unop_flows_as_a_box() {
    let module = admitted("d = {\"k\": 2}\nlet y = -d[\"k\"]\n? y\nif y\n    ? \"neg\"\n");
    let lines = body_lines(&module);
    assert_eq!(unops(&lines), ["AZOP_NEG"], "{}", lines.join("\n"));
    assert_eq!(
        lines
            .iter()
            .filter(|line| line.contains("dyn.truthy"))
            .count(),
        1,
        "{}",
        lines.join("\n")
    );
    let result = module
        .module
        .functions
        .iter()
        .flat_map(|f| f.blocks.iter())
        .flat_map(|block| block.instrs.iter())
        .find_map(|instruction| match &instruction.op {
            Op::DynUnop { .. } => instruction.ty.clone(),
            _ => None,
        });
    assert_eq!(result, Some(Type::Dynamic));
}
