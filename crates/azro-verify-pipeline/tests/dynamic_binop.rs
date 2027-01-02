//! The arithmetic, `in` and `is` on two operands the translation does not
//! prove (AZ-0354; the slice 4a of the plan of the dynamic values, the
//! decision (B-64)): the service R12 `azro_dy_binop` decides at run time, so
//! the translation emits a `dyn.binop` on two boxes with no kind test. An
//! operand that is a box (a value read from a dict or a list, the result of a
//! call, a merged value) beside a scalar, or beside another box, under an
//! arithmetic operator takes the dynamic form: the scalar is boxed, nothing
//! is unboxed through R16 (before this slice the arithmetic unboxed each
//! box to an `int`, so a `float` or a `bool` element failed with the text of
//! R16 and the arithmetic of two `int`s never reached a service). `x in y`
//! with a right operand the translation knows to be neither a dict, a list,
//! a tuple nor a proved string takes the dynamic form too; `x is y` already
//! did (AZ-0099, slice 4e, through R34).
//!
//! What the translation proves stays static: two scalars take the rows of
//! the Typed IR. Around the dynamic forms stay refused, by name: the
//! arithmetic inside a `mem explicit` function (E-MEM-MANAGED), the
//! arithmetic of a verified file (the verifier of its fragment admits no box
//! as an operand of a row), a `dynamic` argument of a parameter annotated
//! `str` (AZ-0324), and the arithmetic on two operands of known types with
//! no row for them (`1 + "a"`, a static error of the contract).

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

/// The instructions of the module body, in the textual form of the Typed IR.
fn body_lines(module: &TranslatedModule) -> Vec<String> {
    module
        .module
        .functions
        .iter()
        .filter(|function| function.name.as_str() == MODULE_BODY)
        .flat_map(|function| function.blocks.iter())
        .flat_map(|block| block.instrs.iter())
        .map(azro_ir::printer::print_instruction)
        .collect()
}

/// The `dyn.binop` instructions of the module body, with the texts of their
/// two operands as the body defines them.
fn dynamic_operations(module: &TranslatedModule) -> Vec<(String, String, String)> {
    let lines = body_lines(module);
    let defined = |value: &str| -> String {
        lines
            .iter()
            .find(|line| line.starts_with(&format!("%{value} = ")))
            .cloned()
            .unwrap_or_else(|| format!("%{value} is a parameter or a constant"))
    };
    module
        .module
        .functions
        .iter()
        .filter(|function| function.name.as_str() == MODULE_BODY)
        .flat_map(|function| function.blocks.iter())
        .flat_map(|block| block.instrs.iter())
        .filter_map(|instruction| match &instruction.op {
            Op::DynBinop { op, lhs, rhs } => Some((
                format!("{op:?}"),
                defined(lhs.as_str()),
                defined(rhs.as_str()),
            )),
            _ => None,
        })
        .collect()
}

/// The source `d = {"k": 1, "j": 2}` then the statement `statement`: `d["k"]`
/// and `d["j"]` are two boxes the translation proves nothing of.
fn with_two_boxes(statement: &str) -> String {
    format!("d = {{\"k\": 1, \"j\": 2}}\n{statement}\n")
}

/// `1 + x` and `x * 3`, with `x` a box the translation does not prove: one
/// `dyn.binop` on two boxes, the scalar boxed; no `unbox`.
#[test]
fn a_box_beside_a_scalar_under_an_arithmetic_operator_is_dynamic() {
    for statement in ["? 4 + d[\"k\"]\n", "? d[\"k\"] * 3\n"] {
        let module = admitted(&with_two_boxes(statement));
        let lines = body_lines(&module);
        assert_eq!(
            lines
                .iter()
                .filter(|line| line.contains("dyn.binop"))
                .count(),
            1,
            "{statement:?}: one dynamic operation:\n{}",
            lines.join("\n")
        );
        // The dict literal boxes its four constants and the read of `d["k"]`
        // its key: the scalar beside the box is the sixth box of a constant,
        // and nothing is unboxed (before the slice the scalar stayed a scalar
        // and the box was unboxed: five).
        let boxed_constants = lines
            .iter()
            .filter(|line| line.contains(" = box %k"))
            .count();
        assert_eq!(boxed_constants, 6, "{statement:?}:\n{}", lines.join("\n"));
        assert!(
            lines.iter().all(|line| !line.contains("unbox")),
            "{statement:?}: nothing is unboxed:\n{}",
            lines.join("\n")
        );
    }
}

/// Every arithmetic operator on an unproved box and a scalar, and on two
/// unproved boxes, gives the `dyn.binop` of its code: the ten codes of 6.1
/// the service R12 serves.
#[test]
fn every_arithmetic_operator_takes_the_dynamic_form_on_an_unproved_box() {
    for (operator, code) in [
        ("+", "Add"),
        ("-", "Sub"),
        ("*", "Mul"),
        ("/", "Div"),
        ("//", "FloorDiv"),
        ("%", "Mod"),
        ("**", "Pow"),
        ("&", "BitAnd"),
        ("|", "BitOr"),
        ("^", "BitXor"),
        ("<<", "Shl"),
        (">>", "Shr"),
    ] {
        for statement in [
            format!("? d[\"k\"] {operator} 3\n"),
            format!("? 3 {operator} d[\"k\"]\n"),
            format!("? d[\"k\"] {operator} d[\"j\"]\n"),
        ] {
            let source = with_two_boxes(&statement);
            let module = admitted(&source);
            let operations = dynamic_operations(&module);
            assert_eq!(operations.len(), 1, "{source:?}: {operations:?}");
            assert_eq!(operations[0].0, code, "{source:?}");
            assert!(
                body_lines(&module)
                    .iter()
                    .all(|line| !line.contains("unbox")),
                "{source:?}"
            );
        }
    }
}

/// `x in y` and `x not in y` with a right operand the translation knows to be
/// none of a dict, a list, a tuple or a proved string: `dyn.binop` with the
/// code `AZOP_IN` or `AZOP_NOTIN` on the two boxes, each scalar boxed. The
/// forms the translation knows keep their service: `dict.has` for a dict,
/// R33 for a list, R36 for a string the plan proves.
#[test]
fn the_membership_of_an_unproved_box_is_dynamic() {
    for (statement, code) in [
        ("? d[\"k\"] in d[\"j\"]\n", "In"),
        ("? d[\"k\"] not in d[\"j\"]\n", "NotIn"),
        ("? 1 in d[\"j\"]\n", "In"),
    ] {
        let module = admitted(&with_two_boxes(statement));
        let operations = dynamic_operations(&module);
        assert_eq!(operations.len(), 1, "{statement:?}: {operations:?}");
        assert_eq!(operations[0].0, code, "{statement:?}");
    }
    // A list the translation knows: R33 through `dyn.binop AZOP_IN`; a dict:
    // `dict.has`, no `dyn.binop`; a string the plan proves: R36.
    let list = admitted("xs = [1, 2]\n? 1 in xs\n");
    assert_eq!(dynamic_operations(&list)[0].0, "In");
    let dict = admitted("d = {\"k\": 1}\n? \"k\" in d\n");
    assert!(dynamic_operations(&dict).is_empty());
    assert!(
        body_lines(&dict)
            .iter()
            .any(|line| line.contains("dict.has")),
        "the membership in a dict stays `dict.has`"
    );
    let text = admitted("s = \"abc\"\n? \"b\" in s\n");
    assert_eq!(dynamic_operations(&text)[0].0, "In");
}

/// `x is y` on two unproved boxes is `dyn.binop AZOP_IS` with no kind test
/// (AZ-0099, slice 4e): the lowering calls R34, as before the slice. A guard
/// green on the base.
#[test]
fn the_identity_of_two_unproved_boxes_stays_dynamic() {
    let module = admitted(&with_two_boxes("? d[\"k\"] is d[\"j\"]\n"));
    assert_eq!(dynamic_operations(&module)[0].0, "Is");
    let module = admitted(&with_two_boxes("? d[\"k\"] is not d[\"j\"]\n"));
    assert_eq!(dynamic_operations(&module)[0].0, "IsNot");
}

/// What the translation proves stays static: a module-level binding read in
/// the body of the module is a local `int`, so `x * 3` is `imul` and the
/// program prints `6` with no service. A guard green on the base.
#[test]
fn two_proved_scalars_stay_static() {
    let module = admitted("x = 2\n? x * 3\n");
    let lines = body_lines(&module);
    assert!(
        lines.iter().any(|line| line.contains("imul")),
        "{}",
        lines.join("\n")
    );
    assert!(dynamic_operations(&module).is_empty());
}

/// The comparisons with an unproved box keep their form of the slice 4e and
/// of AZ-0099 (a box beside a scalar is unboxed through R16; `==` and `!=`
/// on two boxes go through R35): the comparisons are the slice 4b of the
/// plan. A guard green on the base.
#[test]
fn the_comparisons_with_an_unproved_box_stay_as_before() {
    let module = admitted(&with_two_boxes("? d[\"k\"] < 3\n"));
    assert!(dynamic_operations(&module).is_empty());
    assert!(
        body_lines(&module)
            .iter()
            .any(|line| line.contains("unbox")),
        "a comparison unboxes the box through R16"
    );
    let module = admitted(&with_two_boxes("? d[\"k\"] == d[\"j\"]\n"));
    assert_eq!(dynamic_operations(&module)[0].0, "Eq");
}

/// The arithmetic inside a `mem explicit` function stays refused: the boxes
/// come from a managed object, which the function creates none of
/// (E-MEM-MANAGED), and a dynamic operation is a call of a service of the
/// runtime. A guard green on the base.
#[test]
fn the_arithmetic_on_unproved_boxes_stays_refused_in_a_mem_explicit_function() {
    let diagnostic = refused_in(
        "fn f() mem explicit:\n    d = {\"k\": 1, \"j\": 2}\n    ? d[\"k\"] * d[\"j\"]\nf()\n",
        "f",
    );
    assert!(
        diagnostic.message.contains("E-MEM-MANAGED"),
        "{diagnostic:?}"
    );
}

/// The arithmetic of a verified file stays refused: its gate translates in
/// the mode of the verification, where no dynamic form exists, and the
/// verifier of the fragment admits no box as an operand of a row. A guard
/// green on the base.
#[test]
fn the_arithmetic_on_unproved_boxes_stays_refused_in_a_verified_file() {
    let source = "@verify all\nfn small(n)\n    return n + 1\n? small(3)\nlet d = {\"k\": 1, \"j\": 2}\n? d[\"k\"] * d[\"j\"]\n";
    let report = verify_module(&parsed(source), &Default::default(), source);
    assert!(!report.artifact_permitted, "{:?}", report.diagnostics);
    assert!(
        translated(source).is_err(),
        "the native entry refuses it too"
    );
}

/// A `dynamic` argument of a parameter annotated `str` that the string
/// analysis does not prove stays refused (AZ-0324): the callee reads the
/// parameter as a string box without a test. A guard green on the base.
#[test]
fn an_unproved_argument_of_a_str_parameter_stays_refused() {
    let diagnostic = refused_in("fn f(s: str):\n    ? s\nxs = [1]\nf(xs[0])\n", MODULE_BODY);
    assert!(
        diagnostic
            .message
            .starts_with("argument 1 of `f`, a `dynamic` value for a parameter annotated `str`"),
        "{diagnostic:?}"
    );
}

/// The arithmetic on two operands of known types with no row for them stays
/// a static error of the contract (`1 + "a"`: no conversion joins an `int`
/// and a `str`), refused by name before the program runs. A guard green on
/// the base.
#[test]
fn the_arithmetic_on_two_known_types_without_a_row_stays_a_static_error() {
    for (source, construct) in [
        ("? 1 + \"a\"\n", "the operator `+` on a `str`"),
        ("x = 2\n? x + \"a\"\n", "the operator `+` on a `str`"),
        ("? \"a\" - \"b\"\n", "the operator `-` on a `str`"),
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

/// The result of an arithmetic `dyn.binop` is a box the verifier types
/// `dynamic`, which the print takes as it is: the module passes the verifier
/// of the Typed IR with the result used by a print, a binding of the module
/// body and a function that returns it.
#[test]
fn the_result_of_a_dynamic_operation_flows_as_a_box() {
    let module = admitted("d = {\"k\": 2, \"j\": 5}\n? d[\"k\"] * 3\n? d[\"j\"] + 1\n");
    let operations: Vec<_> = module
        .module
        .functions
        .iter()
        .flat_map(|function| function.blocks.iter())
        .flat_map(|block| block.instrs.iter())
        .filter_map(|instruction| match &instruction.op {
            Op::DynBinop { op, .. } => Some(format!("{op:?}")),
            _ => None,
        })
        .collect();
    assert_eq!(operations, ["Mul", "Add"], "{operations:?}");
}

/// (B-73) The accumulator: `let total = 0` ... `for x in [1, 2, 3]` ...
/// `total = total + d[x]` translates and passes the verifier of the Typed
/// IR: the result of the addition is a box, so the parameter of the header
/// for `total` is `dynamic`, the header unboxes it once per iteration to the
/// name the body reads, the entry edge boxes the `0`, and the back edge
/// passes the box. A program admitted before the slice stays admitted.
#[test]
fn a_local_fed_by_a_dynamic_operation_in_a_loop_is_carried_as_a_box() {
    let source = "fn run()\n    let d = {1: 10, 2: 20, 3: 30}\n    let total = 0\n    \
                  for x in [1, 2, 3]\n        let v = d[x]\n        total = total + v\n    \
                  return total\n? run()\n";
    let module = admitted(source);
    let run = module
        .module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "run")
        .expect("`run`");
    let blocks = run.blocks.iter().collect::<Vec<_>>();
    let header = blocks
        .iter()
        .find(|block| {
            block
                .params
                .iter()
                .any(|param| param.name.as_str().starts_with("total.") && param.ty == Type::Dynamic)
        })
        .unwrap_or_else(|| panic!("a `dynamic` parameter for `total`: {blocks:?}"));
    assert!(
        matches!(header.instrs.first().map(|i| &i.op), Some(Op::Unbox { .. })),
        "the header unboxes the parameter: {:?}",
        header.instrs
    );
    let instructions = blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .collect::<Vec<_>>();
    assert!(
        instructions.iter().any(|i| matches!(
            &i.op,
            Op::DynBinop {
                op: azro_ir::OperatorCode::Add,
                ..
            }
        )),
        "the addition is dynamic"
    );
    assert!(
        instructions.iter().any(|i| matches!(&i.op, Op::Box { .. })),
        "the entry edge boxes the initial value"
    );
}
