//! A `match` statement with literal arms and an optional `else` (AZ-0169,
//! the decision (566)): it lowers as a chain of comparisons on ONE evaluated
//! subject by one function that shares its join with the `if`. The subject
//! is evaluated once, in the block the statement starts in; each arm compares
//! it with its literal pattern through `==`, the first equal arm runs its
//! block and the statement ends; `else` runs when no arm does; every level
//! joins its two paths as an `if` does. Every refusal is by name at its
//! position.

use azro_analysis::Edition;
use azro_ir::printer::{print_function, print_module};
use azro_ir::verify::verify_module;
use azro_ir::{BinaryOp, Function, Op, Terminator, Type, UnaryOp, ValueId};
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
    print_module(&translated(source))
}

/// The function `name` of the module `source`.
fn function(source: &str, name: &str) -> Function {
    translated(source)
        .functions
        .iter()
        .find(|function| function.name.as_str() == name)
        .cloned()
        .unwrap_or_else(|| panic!("{name} is not a function of the module"))
}

/// The function of the module `source` whose name starts with `prefix`
/// (a lifted function: a nested function or the body of a `try`).
fn lifted(source: &str, prefix: &str) -> Function {
    translated(source)
        .functions
        .iter()
        .find(|function| function.name.as_str().starts_with(prefix))
        .cloned()
        .unwrap_or_else(|| panic!("no function of the module starts with {prefix}"))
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

/// The shape of `function`: one row per block, in the order of the blocks,
/// `label: terminator` — `br b1, b2` names the two targets of a branch,
/// `jump b3` the target of a jump, `ret` a return. The block `err`, which
/// a `print` alone requires, is left out: no edge of a statement reaches it.
fn shape(function: &Function) -> Vec<String> {
    function
        .blocks
        .iter()
        .filter(|block| block.label.as_str() != "err")
        .map(|block| {
            let label = block.label.as_str();
            match &block.term {
                Terminator::Br {
                    then_edge,
                    else_edge,
                    ..
                } => format!(
                    "{label}: br {}, {}",
                    then_edge.target.as_str(),
                    else_edge.target.as_str()
                ),
                Terminator::Jump { target, .. } => {
                    format!("{label}: jump {}", target.as_str())
                }
                Terminator::Ret { .. } => format!("{label}: ret"),
                other => format!("{label}: {other:?}"),
            }
        })
        .collect()
}

/// The rows `op` of `function` that compare two values, with their operands,
/// in order.
fn binary(function: &Function, op: BinaryOp) -> Vec<(ValueId, ValueId)> {
    function
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .filter_map(|instruction| match &instruction.op {
            Op::Binary { op: row, lhs, rhs } if *row == op => Some((lhs.clone(), rhs.clone())),
            _ => None,
        })
        .collect()
}

/// The comparisons `==` of `function`: the two operands of each `ieq` row.
fn comparisons(function: &Function) -> Vec<(ValueId, ValueId)> {
    binary(function, BinaryOp::IEq)
}

/// The instruction of `function` whose result is `value`.
fn defining<'a>(function: &'a Function, value: &ValueId) -> Option<&'a azro_ir::Instruction> {
    function
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .find(|instruction| instruction.result.as_ref() == Some(value))
}

/// The op of `function` that defines `value`.
fn defined_in<'a>(function: &'a Function, value: &ValueId) -> Option<&'a Op> {
    defining(function, value).map(|instruction| &instruction.op)
}

/// The one element of `rows`: the list holds exactly one.
fn only<T>(rows: Vec<T>) -> T {
    let mut rows = rows;
    assert_eq!(rows.len(), 1, "exactly one row");
    rows.pop().expect("one row")
}

/// The labels of the blocks of `function` that take parameters, with the
/// number of their parameters.
fn parameters_of(function: &Function) -> Vec<(String, usize)> {
    function
        .blocks
        .iter()
        .filter(|block| !block.params.is_empty())
        .map(|block| (block.label.as_str().to_owned(), block.params.len()))
        .collect()
}

fn jumps_to(function: &Function, target: &str) -> usize {
    function
        .blocks
        .iter()
        .filter(|block| {
            matches!(&block.term, Terminator::Jump { target: to, .. } if to.as_str() == target)
        })
        .count()
}

const CASE: &str = include_str!("../../azro-cli/tests/compat/L0/syntax_match_literal.az");

/// The corpus case: every arm returns, so no merge block at all — the two
/// comparisons read the parameter, the subject, once, and three blocks end
/// with `ret`: `one`, `two` on the true edges, `many` on the last false one.
#[test]
fn the_corpus_case_is_a_chain_of_two_comparisons_with_no_merge() {
    let module = translated(CASE);
    let name = function(CASE, "name");
    assert_eq!(name.result, Type::Str);
    assert_eq!(
        shape(&name),
        [
            "entry: br b1, b2",
            "b1: ret",
            "b2: br b7, b8",
            "b7: ret",
            "b8: ret"
        ],
        "{}",
        print_module(&module)
    );
    let subject = name.params[0].name.clone();
    let rows = comparisons(&name);
    assert_eq!(rows.len(), 2, "two `ieq`: {rows:?}");
    for (lhs, _) in &rows {
        assert_eq!(lhs, &subject, "the subject is the parameter, read once");
    }
    assert_eq!(
        defined_in(&name, &rows[0].1),
        Some(&Op::ConstInt(1)),
        "the pattern of the first arm"
    );
    assert_eq!(
        defined_in(&name, &rows[1].1),
        Some(&Op::ConstInt(2)),
        "the pattern of the second arm"
    );
    let printed = print_module(&module);
    assert!(printed.contains("const.str \"many\""), "{printed}");
    assert_eq!(name.blocks.len(), 5, "{printed}");
}

/// The statement form: the body of each arm on the true edge, the next
/// comparison on the false edge, the `else` body the last false edge, and
/// the nested joins of an `if` chain — the inner merge of the second arm
/// with the `else`, the outer merge of the first arm with the rest.
#[test]
fn the_statement_joins_its_arms_as_an_if_chain_does() {
    let source = "fn f(n)\n    match n:\n        1:\n            ? \"one\"\n        2:\n            \
                  ? \"two\"\n        else:\n            ? \"many\"\n    ? \"after\"\n? f(9)\n";
    let f = function(source, "f");
    assert_eq!(
        shape(&f),
        [
            "entry: br b1, b2",
            "b2: br b6, b7",
            "b6: jump b8",
            "b7: jump b8",
            "b1: jump b3",
            "b8: jump b3",
            "b3: ret",
        ],
        "{}",
        text(source)
    );
    // Both merges take no parameter: no name is bound differently by the arms.
    assert!(parameters_of(&f).is_empty(), "{:?}", parameters_of(&f));
    let printed = text(source);
    for literal in ["one", "two", "many", "after"] {
        assert!(
            printed.contains(&format!("const.str \"{literal}\"")),
            "{printed}"
        );
    }
}

/// `else` is optional: without it the last false edge is an empty path to
/// the inner merge, and the statement ends with nothing done.
#[test]
fn else_is_optional() {
    let source = "fn f(n)\n    match n:\n        1:\n            ? \"one\"\n        2:\n            \
                  ? \"two\"\n    ? \"after\"\n? f(3)\n";
    let f = function(source, "f");
    assert_eq!(
        shape(&f),
        [
            "entry: br b1, b2",
            "b2: br b6, b7",
            "b6: jump b8",
            "b7: jump b8",
            "b1: jump b3",
            "b8: jump b3",
            "b3: ret",
        ],
        "{}",
        text(source)
    );
    // The empty path holds nothing: the block `b7` is the jump alone.
    let empty = f
        .blocks
        .iter()
        .find(|block| block.label.as_str() == "b7")
        .expect("the empty path");
    assert!(empty.instrs.is_empty(), "{empty:?}");
    assert!(empty.params.is_empty(), "{empty:?}");
}

/// A local the arms bind to different values crosses the join as a block
/// parameter, as for an `if`.
#[test]
fn a_local_rebound_by_an_arm_is_a_parameter_of_the_join() {
    let source = "fn f(n)\n    let m = 1\n    match n:\n        1:\n            m = 2\n            \
                  ? m\n        else:\n            ? m\n    ? m\n? f(1)\n? f(9)\n";
    let f = function(source, "f");
    assert_eq!(
        parameters_of(&f),
        [("b3".to_owned(), 1)],
        "{}",
        text(source)
    );
    let one = f
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .find(|instruction| instruction.op == Op::ConstInt(1))
        .map(|instruction| instruction.result.clone().unwrap())
        .expect("`1`");
    let two = f
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .find(|instruction| instruction.op == Op::ConstInt(2))
        .map(|instruction| instruction.result.clone().unwrap())
        .expect("`2`");
    let edges: Vec<Vec<ValueId>> = f
        .blocks
        .iter()
        .filter_map(|block| match &block.term {
            Terminator::Jump { target, args, .. } if target.as_str() == "b3" => Some(args.clone()),
            _ => None,
        })
        .collect();
    assert_eq!(edges, vec![vec![two], vec![one]], "{}", text(source));
}

/// The subject is evaluated once: one call, and every comparison reads its
/// result.
#[test]
fn a_call_subject_is_evaluated_once() {
    let source = "fn tick()\n    return 2\nfn f()\n    match tick():\n        1:\n            \
                  ? \"one\"\n        2:\n            ? \"two\"\n        else:\n            ? \"other\"\n\
                  ?f()\n";
    let f = function(source, "f");
    let called = f
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .find(|instruction| matches!(instruction.op, Op::Call { .. }))
        .map(|instruction| instruction.result.clone().unwrap())
        .unwrap_or_else(|| panic!("one `call` in `f`: {}", text(source)));
    let calls = f
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .filter(|instruction| matches!(instruction.op, Op::Call { .. }))
        .count();
    assert_eq!(calls, 1, "{}", text(source));
    let rows = comparisons(&f);
    assert_eq!(
        rows.len(),
        2,
        "two `ieq`, one per arm: the `else` compares nothing: {rows:?}"
    );
    for (lhs, _) in &rows {
        assert_eq!(lhs, &called, "every comparison reads the one call");
    }
}

/// A `str` subject compares through `seq`: two `str` values, then a built
/// string beside the literal boxed (R22 at run time).
#[test]
fn a_str_subject_compares_through_seq() {
    let source = "fn name(s: str)\n    match s:\n        \"a\":\n            return \"first\"\n\
                  \n        \"b\":\n            return \"second\"\n        else:\n            \
                  return \"other\"\n? name(\"a\")\n? name(\"b\")\n? name(\"z\")\n";
    let name = function(source, "name");
    let subject = name.params[0].name.clone();
    let rows = binary(&name, BinaryOp::SEq);
    assert_eq!(rows.len(), 2, "{}", text(source));
    let patterns: Vec<&Op> = rows
        .iter()
        .filter_map(|(lhs, rhs)| {
            assert_eq!(lhs, &subject, "the subject is the parameter");
            defined_in(&name, rhs)
        })
        .collect();
    assert!(
        patterns.contains(&&Op::ConstStr("a".to_owned())),
        "{patterns:?}"
    );
    assert!(
        patterns.contains(&&Op::ConstStr("b".to_owned())),
        "{patterns:?}"
    );

    let built = "fn name(a: str, b: str)\n    let s = a + b\n    match s:\n        \"ab\":\n\
                 \n            return \"both\"\n        else:\n            return \"other\"\n\
                 ? name(\"a\", \"b\")\n? name(\"x\", \"y\")\n";
    let name = function(built, "name");
    let (lhs, rhs) = only(binary(&name, BinaryOp::SEq));
    assert!(
        matches!(defined_in(&name, &lhs), Some(Op::DynBinop { .. })),
        "the built string",
    );
    let Some(Op::Box { operand }) = defined_in(&name, &rhs) else {
        panic!("the literal boxed: {}", text(built))
    };
    assert_eq!(
        defined_in(&name, operand),
        Some(&Op::ConstStr("ab".to_owned()))
    );
}

/// An element of a list is unboxed to the type of the literal before the
/// comparison: R16 checks its kind at run time.
#[test]
fn an_element_subject_is_unboxed_before_the_comparison() {
    let source = "fn f(i)\n    let xs = [1, 2, 3]\n    match xs[i]:\n        2:\n            \
                  ? \"two\"\n        else:\n            ? \"other\"\n? f(1)\n? f(0)\n";
    let f = function(source, "f");
    let rows = comparisons(&f);
    let (lhs, rhs) = only(rows);
    assert_eq!(defined_in(&f, &rhs), Some(&Op::ConstInt(2)));
    let Some(Op::Unbox { operand }) = defined_in(&f, &lhs) else {
        panic!("the element unboxed: {}", text(source))
    };
    assert!(
        matches!(defined_in(&f, operand), Some(Op::ListGet { .. })),
        "{}",
        text(source)
    );
}

/// A float literal beside an `int` subject: the subject becomes a float,
/// the comparison is `feq`; a negative number is a constant.
#[test]
fn a_float_literal_beside_an_int_subject_and_negative_literals() {
    let source = "fn f(n)\n    match n:\n        1.5:\n            ? \"one and a half\"\n\
                  \n        else:\n            ? \"other\"\n?f(1)\n";
    let f = function(source, "f");
    let (lhs, rhs) = only(binary(&f, BinaryOp::FEq));
    assert_eq!(defined_in(&f, &rhs), Some(&Op::ConstFloat(1.5)));
    assert!(
        matches!(
            defined_in(&f, &lhs),
            Some(Op::Unary {
                op: UnaryOp::I2F,
                ..
            })
        ),
        "{}",
        text(source)
    );

    let negative = "fn f(n)\n    match n:\n        -1:\n            ? \"minus one\"\n\
                    \n        else:\n            ? \"other\"\n?f(-1)\n?f(0)\n";
    let f = function(negative, "f");
    let rows = comparisons(&f);
    assert_eq!(defined_in(&f, &rows[0].1), Some(&Op::ConstInt(-1)));

    let negative_float = "fn f(n)\n    match n:\n        -1.5:\n            ? \"minus\"\n\
                          \n        else:\n            ? \"other\"\n?f(0)\n";
    let printed = text(negative_float);
    assert!(printed.contains("const.float -1.5"), "{printed}");
}

/// A loop around a `match` carries what its arms assign, as it carries what
/// the arms of an `if` assign: two names on the header and on the exit; the
/// inner join of the `match` takes the name the arm and the `else` bind
/// differently.
#[test]
fn a_loop_around_a_match_carries_what_its_arms_assign() {
    let source = "fn f(n)\n    let s = 0\n    let i = 0\n    while i < n\n        match i:\n\
                  \n            1:\n                s = s + 10\n            else:\n                \
                  s = s + 1\n        i = i + 1\n    return s\n? f(3)\n";
    let f = function(source, "f");
    assert_eq!(
        parameters_of(&f),
        [
            ("b1".to_owned(), 2),
            ("b8".to_owned(), 1),
            ("b3".to_owned(), 2)
        ],
        "{}",
        text(source)
    );
}

/// `break` and `continue` in an arm leave the loop as in the arm of an
/// `if`: the `continue` and the end of the body jump to the header with
/// the entry edge, the `break` alone jumps to the exit, and the function
/// verifies.
#[test]
fn break_and_continue_in_an_arm_leave_the_loop() {
    let source = "fn f(n)\n    let i = 0\n    while i < n\n        match i:\n            1:\n\
                 \n                i += 1\n                continue\n            2:\n                \
                 break\n            else:\n                ? i\n        i += 1\n    ? \"done\"\n\
                 ?f(4)\n";
    let f = function(source, "f");
    let header = "b1";
    let exit = "b3";
    assert_eq!(jumps_to(&f, header), 3, "{}", text(source));
    assert_eq!(jumps_to(&f, exit), 1, "{}", text(source));
}

/// A nested function defines its own chain; the body of a `try` too, in its
/// lifted function.
#[test]
fn a_match_in_a_nested_function_and_in_a_try_body() {
    let nested = "fn outer(n)\n    fn inner(m)\n        match m:\n            1:\n                \
                  return \"one\"\n            else:\n                return \"other\"\n\
                  \n    return inner(n)\n? outer(1)\n? outer(9)\n";
    let inner = lifted(nested, "<fn inner");
    assert_eq!(comparisons(&inner).len(), 1, "{}", text(nested));
    assert_eq!(
        shape(&inner),
        ["entry: br b1, b2", "b1: ret", "b2: ret"],
        "{}",
        print_function(&inner)
    );

    let trying = "fn f(n)\n    try\n        match n:\n            1:\n                ? \"one\"\n\
                 \n            else:\n                ? \"many\"\n    catch e\n        ? e\n?f(1)\n";
    let body = lifted(trying, "<try");
    assert_eq!(comparisons(&body).len(), 1, "{}", text(trying));
}

/// A `return` in every arm of a function that returns an `int`: no merge
/// block, the two blocks end with `ret`, the function returns `int`.
#[test]
fn a_return_in_every_arm_ends_the_chain_without_a_merge() {
    let source = "fn f(n)\n    match n:\n        1:\n            return 10\n        else:\n\
                  \n            return 20\n?f(1)\n";
    let f = function(source, "f");
    assert_eq!(f.result, Type::Int);
    assert_eq!(shape(&f), ["entry: br b1, b2", "b1: ret", "b2: ret"]);
}

/// `else` alone is a `match` with no arm: refused by name at the statement.
#[test]
fn else_alone_is_refused_by_name() {
    refused_at(
        "fn f(n)\n    match n:\n        else:\n            ? \"many\"\n",
        "f",
        "a `match` statement with no arm",
        2,
        5,
    );
}

/// A pattern that is not a literal is refused by name where it stands: a
/// name, an operator, a call, a collection literal, a conditional expression
/// (between parentheses: a bare one is the parse error of a guard, AZ-0217).
#[test]
fn a_pattern_that_is_not_a_literal_is_refused_by_name() {
    refused_at(
        "fn f(n)\n    let m = 2\n    match n:\n        m:\n            ? \"m\"\n",
        "f",
        "a pattern that is not a literal: a name",
        4,
        9,
    );
    for (pattern, named) in [
        ("n + 1", "the operator `+`"),
        ("f(1)", "a call"),
        ("[1, 2]", "a list literal"),
        ("(1, 2)", "a tuple literal"),
        ("{1: 2}", "a dict literal"),
    ] {
        let source = format!("fn f(n)\n    match n:\n        {pattern}:\n            ? \"x\"\n");
        let diagnostic = refused(&source);
        assert!(
            diagnostic.message.contains(named),
            "{pattern}: {:?}",
            diagnostic.message
        );
        refused_at(&source, "f", "a pattern that is not a literal", 3, 9);
    }
    // A conditional expression between parentheses is a pattern; its span is
    // the expression alone, not the parentheses.
    refused_at(
        "fn f(n)\n    match n:\n        (1 if n else 2):\n            ? \"x\"\n",
        "f",
        "a pattern that is not a literal: a conditional expression",
        3,
        10,
    );
    // Nothing of the `match` translates once a pattern is refused: the
    // diagnostic names the arm at its position, after a valid arm.
    refused_at(
        "fn f(n)\n    match n:\n        1:\n            ? \"one\"\n        m:\n            ? \"m\"\n",
        "f",
        "a pattern that is not a literal: a name",
        5,
        9,
    );
}

/// A `bool` pattern is refused through `==`, as today; a `null` pattern is
/// the comparison of the subject with the box of the null through R35
/// (AZ-0212): at run time the service refuses a null operand with the
/// recorded type error, whatever the kind of the subject.
#[test]
fn a_bool_pattern_is_refused_and_a_null_pattern_compares_through_r35() {
    refused_at(
        "fn f(n)\n    match n:\n        true:\n            ? \"yes\"\n",
        "f",
        "the operator `==` on a `bool`",
        3,
        9,
    );
    let source = "fn f(n)\n    match n:\n        null:\n            ? \"nothing\"\n";
    let f = function(source, "f");
    let tests: Vec<_> = f
        .blocks
        .iter()
        .flat_map(|block| &block.instrs)
        .filter(|instruction| {
            matches!(
                &instruction.op,
                Op::DynBinop {
                    op: azro_ir::OperatorCode::Eq,
                    ..
                }
            )
        })
        .collect();
    assert_eq!(tests.len(), 1, "{f:?}");
    assert_eq!(
        tests[0].loc,
        azro_ir::SourceLoc::new(3, 9),
        "the comparison stands at the pattern"
    );
    let module = translated(source);
    let none = module
        .functions
        .iter()
        .flat_map(|function| function.blocks.iter().flat_map(|block| &block.instrs))
        .filter(|instruction| matches!(&instruction.op, Op::ConstNone))
        .count();
    assert_eq!(none, 1, "the null of the pattern is its constant");
}

/// A subject that names nothing is refused by the read of the name.
#[test]
fn a_subject_that_names_nothing_is_refused_by_name() {
    refused_at(
        "fn f()\n    match y:\n        1:\n            ? 1\n",
        "f",
        "`y`, which is neither a parameter nor a local of the function",
        2,
        11,
    );
}

/// A local bound in one arm only is refused at the statement; a
/// destructuring `let` inside an arm names the `match` too.
#[test]
fn a_local_of_one_arm_and_a_destructuring_let_in_an_arm_are_refused() {
    refused_at(
        "fn f(n)\n    match n:\n        1:\n            let x = 1\n            ? x\n        else:\n\
          \n            ? 0\n    ? x\n",
        "f",
        "defined in one arm of a `match` only",
        2,
        5,
    );
    refused_at(
        "fn f(n, xs)\n    match n:\n        1:\n            let [a] = xs\n            ? a\n\
          \n        else:\n            ? 0\n?f(1, [2])\n",
        "f",
        "a destructuring `let` inside an arm of an `if` or of a `match`",
        4,
        13,
    );
}

/// A `match` inside a `mem explicit` function is refused by name; a `return`
/// in an arm inside the body of a `try` is a signal that leaves the body.
#[test]
fn a_match_in_a_mem_explicit_function_and_a_signal_in_an_arm_are_refused() {
    refused_at(
        "fn f(n) mem explicit\n    match n:\n        1:\n            ? \"one\"\n        else:\n\
          \n            ? \"many\"\n?f(1)\n",
        "f",
        "a `match` statement, which the first slice refuses inside a `mem explicit` function",
        2,
        5,
    );
    refused_at(
        "fn f(n)\n    try\n        match n:\n            1:\n                return \"one\"\n\
          \n            else:\n                return \"many\"\n    catch e\n        ? e\n?f(1)\n",
        "f",
        "a `return` inside the body of a `try`",
        5,
        17,
    );
}

/// The verification keeps its fragment: a `match` is refused by name at its
/// position, and a verified file that holds one is refused by the gate.
#[test]
fn the_verification_refuses_a_match_by_name() {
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
    assert!(
        named.contains(&("name", "a `match` statement", 4, 5)),
        "{named:?}"
    );
    assert!(!report.artifact_permitted);
}

/// The top level keeps the refusal of the gate.
#[test]
fn the_top_level_keeps_the_refusal_of_the_gate() {
    refused_at(
        "let n = 2\nmatch n:\n    1:\n        ? \"one\"\n    else:\n        ? \"many\"\n",
        "module",
        "a `match` statement",
        2,
        1,
    );
}

// ------------------------------------------------------------------------
// The three missing forms of a `match` (AZ-0217, the decision (577)): a
// guard on an arm, several patterns in an arm and the wildcard `_`. The
// blocks are named as the translation numbers them, in the order it closes
// them: a guarded arm closes its comparison block first (the join of the
// guard opens there), then the two paths of the guard, then the false edge
// of the comparison, where the next arms start.
// ------------------------------------------------------------------------

/// The number of edges into the block `target`: one per edge of a `br` and
/// per `jump` that names it.
fn edges_into(function: &Function, target: &str) -> usize {
    function
        .blocks
        .iter()
        .map(|block| match &block.term {
            Terminator::Br {
                then_edge,
                else_edge,
                ..
            } => {
                usize::from(then_edge.target.as_str() == target)
                    + usize::from(else_edge.target.as_str() == target)
            }
            Terminator::Jump { target: to, .. } => usize::from(to.as_str() == target),
            _ => 0,
        })
        .sum()
}

/// The label of the block that defines `value`.
fn block_of<'a>(function: &'a Function, value: &ValueId) -> &'a str {
    function
        .blocks
        .iter()
        .find(|block| {
            block
                .instrs
                .iter()
                .any(|instruction| instruction.result.as_ref() == Some(value))
        })
        .map(|block| block.label.as_str())
        .unwrap_or_else(|| panic!("no block of the function defines {value:?}"))
}

/// The targets of the two edges of the first `br` of `function`: its true
/// edge and its false one.
fn first_branch(function: &Function) -> (String, String) {
    function
        .blocks
        .iter()
        .find_map(|block| match &block.term {
            Terminator::Br {
                then_edge,
                else_edge,
                ..
            } => Some((
                then_edge.target.as_str().to_owned(),
                else_edge.target.as_str().to_owned(),
            )),
            _ => None,
        })
        .unwrap_or_else(|| panic!("the function does not branch: {}", print_function(function)))
}

/// The rows `op` of `function` with their results: `(result, lhs, rhs)`.
fn binary_rows(function: &Function, op: BinaryOp) -> Vec<(ValueId, ValueId, ValueId)> {
    function
        .blocks
        .iter()
        .flat_map(|block| &block.instrs)
        .filter_map(|instruction| match (&instruction.result, &instruction.op) {
            (Some(result), Op::Binary { op: row, lhs, rhs }) if *row == op => {
                Some((result.clone(), lhs.clone(), rhs.clone()))
            }
            _ => None,
        })
        .collect()
}

/// The results of the instructions of `function` whose op `keep` keeps.
fn results_where(function: &Function, keep: impl Fn(&Op) -> bool) -> Vec<ValueId> {
    function
        .blocks
        .iter()
        .flat_map(|block| &block.instrs)
        .filter(|instruction| keep(&instruction.op))
        .filter_map(|instruction| instruction.result.clone())
        .collect()
}

/// The names of the block parameters of `function` that start with `prefix`.
fn params_starting_with(function: &Function, prefix: &str) -> Vec<String> {
    function
        .blocks
        .iter()
        .flat_map(|block| &block.params)
        .map(|param| param.name.as_str())
        .filter(|name| name.starts_with(prefix))
        .map(str::to_owned)
        .collect()
}

/// A guard on an arm is an `if` nested in the arm: the comparison of the
/// pattern opens the join of the arm, its true path holds the join of the
/// guard (the condition of the guard, the body on its true edge, an empty
/// path on its false one), the next arms continue on the false edge of the
/// comparison, and the join of the guard reaches the join of the arm.
#[test]
fn a_guard_runs_only_when_its_pattern_matched() {
    let source = "fn f(a, b)\n    match a:\n        1 if b > 0:\n            ? \"guarded\"\n        \
                  1:\n            ? \"plain\"\n        else:\n            ? \"other\"\n    ? \"after\"\n\
                  ?f(1, 1)\n? f(1, -1)\n? f(2, 5)\n";
    let f = function(source, "f");
    assert_eq!(
        shape(&f),
        [
            "entry: br b1, b2",
            "b1: br b5, b6",
            "b5: jump b7",
            "b6: jump b7",
            "b7: jump b3",
            "b2: jump b3",
            "b3: br b13, b14",
            "b13: jump b15",
            "b14: jump b15",
            "b15: ret",
        ],
        "{}",
        text(source)
    );
    // The two comparisons read the subject against the literal of their arm;
    // the second stands on the false edge of the first.
    let subject = f.params[0].name.clone();
    let rows = binary_rows(&f, BinaryOp::IEq);
    assert_eq!(rows.len(), 2, "{rows:?}");
    for (_, lhs, rhs) in &rows {
        assert_eq!(lhs, &subject);
        assert_eq!(defined_in(&f, rhs), Some(&Op::ConstInt(1)));
    }
    let (then, _) = first_branch(&f);
    // The next arm continues in the block of the join, which the false edge
    // of the comparison and the false edge of the guard both reach: a
    // pattern that did not match and a guard that failed are alike.
    assert_eq!(block_of(&f, &rows[1].0), "b3");
    assert_eq!(jumps_to(&f, "b3"), 2, "{}", text(source));
    assert_eq!(edges_into(&f, "b3"), 2, "{}", text(source));
    // The guard compares the other parameter with `0`, in the true block of
    // the first comparison alone, and its `br` reads that comparison.
    let (guard, lhs, _) = only(binary_rows(&f, BinaryOp::IGt));
    assert_eq!(lhs, f.params[1].name);
    assert_eq!(block_of(&f, &guard), then.as_str(), "{}", text(source));
    let Terminator::Br { cond, .. } = &f
        .blocks
        .iter()
        .find(|block| block.label.as_str() == then)
        .expect("the block of the guard")
        .term
    else {
        panic!("the guard branches");
    };
    assert_eq!(cond, &guard);
    let empty = f
        .blocks
        .iter()
        .find(|block| block.label.as_str() == "b6")
        .expect("the empty path of the guard");
    assert!(empty.instrs.is_empty(), "{empty:?}");
    assert!(parameters_of(&f).is_empty(), "{:?}", parameters_of(&f));
}

/// A guard is evaluated once, in the true block of the comparison of its
/// arm: a guard through a call holds one `call` there, none elsewhere.
#[test]
fn a_guard_is_evaluated_once_after_the_match() {
    let source = "fn g(b)\n    ? \"guard\"\n    return b > 0\nfn f(a, b)\n    match a:\n        \
                  1 if g(b):\n            ? \"guarded\"\n        1:\n            ? \"plain\"\n        \
                  else:\n            ? \"other\"\n?f(1, 1)\n? f(1, -1)\n? f(2, 5)\n";
    let f = function(source, "f");
    let calls = results_where(&f, |op| matches!(op, Op::Call { .. }));
    assert_eq!(calls.len(), 1, "{}", text(source));
    let (then, _) = first_branch(&f);
    assert_eq!(
        block_of(&f, &calls[0]),
        then.as_str(),
        "the call of the guard: {}",
        text(source)
    );
    let rows = binary_rows(&f, BinaryOp::IEq);
    assert_eq!(rows.len(), 2, "{rows:?}");
    assert_eq!(
        block_of(&f, &rows[1].0),
        "b3",
        "the next arm runs after the join, for a failed guard too"
    );
}

/// Several patterns in an arm are a disjunction on the one evaluated
/// subject: each comparison branches to the block of decision with its own
/// result, the last one jumps to it, and the block takes one `bool` parameter
/// and holds the `br` of the arm; the body is built once.
#[test]
fn several_patterns_join_before_the_body() {
    let source = "fn f(n)\n    match n:\n        1 | 2:\n            ? \"one or two\"\n        \
                  else:\n            ? \"other\"\n    ? \"after\"\n?f(1)\n? f(2)\n? f(9)\n";
    let f = function(source, "f");
    assert_eq!(
        shape(&f),
        [
            "entry: br b1, b2",
            "b2: jump b1",
            "b1: br b5, b6",
            "b5: jump b7",
            "b6: jump b7",
            "b7: ret",
        ],
        "{}",
        text(source)
    );
    assert_eq!(parameters_of(&f), [("b1".to_owned(), 1)]);
    let decision = f
        .blocks
        .iter()
        .find(|block| block.label.as_str() == "b1")
        .expect("the block of decision");
    assert_eq!(decision.params[0].ty, Type::Bool);
    assert_eq!(edges_into(&f, "b1"), 2, "one edge per pattern");
    let rows = binary_rows(&f, BinaryOp::IEq);
    assert_eq!(rows.len(), 2, "{rows:?}");
    let subject = f.params[0].name.clone();
    assert_eq!(rows[0].1, subject);
    assert_eq!(defined_in(&f, &rows[0].2), Some(&Op::ConstInt(1)));
    assert_eq!(block_of(&f, &rows[0].0), "entry");
    assert_eq!(rows[1].1, subject);
    assert_eq!(defined_in(&f, &rows[1].2), Some(&Op::ConstInt(2)));
    assert_eq!(block_of(&f, &rows[1].0), "b2");
    // The two edges into the block of decision carry the comparisons.
    let carried: Vec<Vec<ValueId>> = f
        .blocks
        .iter()
        .filter_map(|block| match &block.term {
            Terminator::Jump { target, args, .. } if target.as_str() == "b1" => Some(args.clone()),
            _ => None,
        })
        .collect();
    assert_eq!(carried, vec![vec![rows[1].0.clone()]]);
    let printed = text(source);
    assert_eq!(
        printed.matches("const.str \"one or two\"").count(),
        1,
        "{printed}"
    );
    assert_eq!(
        printed.matches("const.str \"other\"").count(),
        1,
        "{printed}"
    );
}

/// The subject of an alternation is evaluated once: one `call`, read by
/// every comparison.
#[test]
fn several_patterns_read_one_evaluated_subject() {
    let source = "fn tick()\n    ? \"evaluated\"\n    return 1\nfn f()\n    match tick():\n        \
                  1 | 2:\n            ? \"one or two\"\n        else:\n            ? \"other\"\n?f()\n";
    let f = function(source, "f");
    let calls = results_where(&f, |op| matches!(op, Op::Call { .. }));
    assert_eq!(calls.len(), 1, "{}", text(source));
    let rows = binary_rows(&f, BinaryOp::IEq);
    assert_eq!(rows.len(), 2, "{rows:?}");
    for (_, lhs, _) in &rows {
        assert_eq!(lhs, &calls[0], "every comparison reads the one call");
    }
    assert_eq!(block_of(&f, &calls[0]), "entry");
}

/// Several patterns and a guard: the block of decision holds the comparison
/// of the arm, its true path the join of the guard, its false one the `else`.
#[test]
fn several_patterns_and_a_guard() {
    let source = "fn f(a, b)\n    match a:\n        1 | 2 if b > 0:\n            ? \"guarded\"\n        \
                  else:\n            ? \"other\"\n    ? \"after\"\n?f(1, 1)\n? f(1, -1)\n? f(3, 1)\n";
    let f = function(source, "f");
    assert_eq!(
        shape(&f),
        [
            "entry: br b1, b2",
            "b2: jump b1",
            "b1: br b5, b6",
            "b5: br b9, b10",
            "b9: jump b11",
            "b10: jump b11",
            "b11: jump b7",
            "b6: jump b7",
            "b7: ret",
        ],
        "{}",
        text(source)
    );
    assert_eq!(parameters_of(&f), [("b1".to_owned(), 1)]);
    assert_eq!(binary(&f, BinaryOp::IEq).len(), 2);
    let (guard, lhs, _) = only(binary_rows(&f, BinaryOp::IGt));
    assert_eq!(lhs, f.params[1].name);
    assert_eq!(block_of(&f, &guard), "b5", "{}", text(source));
}

/// The wildcard without a guard lowers as `else`: no comparison, no branch,
/// its body on the false edge of the arm before it.
#[test]
fn the_wildcard_translates_its_body_in_place() {
    let source = "fn f(n)\n    match n:\n        1:\n            ? \"one\"\n        _:\
                  \n            ? \"anything\"\n    ? \"after\"\n?f(1)\n? f(9)\n";
    let f = function(source, "f");
    assert_eq!(
        shape(&f),
        ["entry: br b1, b2", "b1: jump b3", "b2: jump b3", "b3: ret",],
        "{}",
        text(source)
    );
    assert_eq!(comparisons(&f).len(), 1, "the comparison of `1` alone");
    let wildcard = f
        .blocks
        .iter()
        .find(|block| block.label.as_str() == "b2")
        .expect("the block of the wildcard");
    assert!(
        wildcard
            .instrs
            .iter()
            .any(|instruction| instruction.op == Op::ConstStr("anything".to_owned())),
        "{wildcard:?}"
    );
}

/// The wildcard with a guard is the join of the guard alone: one `br` that
/// reads the condition of the guard, no comparison, the next arms on its
/// false edge.
#[test]
fn the_wildcard_with_a_guard_is_the_join_of_its_guard() {
    let source = "fn f(a, b)\n    match a:\n        _ if b > 0:\n            ? \"positive b\"\n        \
                  else:\n            ? \"other\"\n    ? \"after\"\n?f(1, 1)\n? f(1, -1)\n";
    let f = function(source, "f");
    assert_eq!(
        shape(&f),
        ["entry: br b1, b2", "b1: jump b3", "b2: jump b3", "b3: ret",],
        "{}",
        text(source)
    );
    assert!(comparisons(&f).is_empty(), "the wildcard compares nothing");
    let (guard, lhs, _) = only(binary_rows(&f, BinaryOp::IGt));
    assert_eq!(lhs, f.params[1].name);
    assert_eq!(block_of(&f, &guard), "entry");
    let Terminator::Br { cond, .. } = &f.blocks[0].term else {
        panic!("the entry branches on the guard");
    };
    assert_eq!(cond, &guard);
}

/// A wildcard among several patterns matches anything: refused by name at
/// the `_`, the other patterns never being reached.
#[test]
fn a_wildcard_among_patterns_is_refused_at_the_wildcard() {
    for (pattern, column) in [("1 | _", 13), ("_ | 1", 9), ("1 | 2 | _", 17)] {
        let source = format!("fn f(n)\n    match n:\n        {pattern}:\n            ? \"x\"\n");
        refused_at(
            &source,
            "f",
            "the pattern `_` among several patterns: it matches anything; write it alone",
            3,
            column,
        );
    }
}

/// A wildcard without a guard is the last arm: an arm or an `else` after it
/// never runs; refused by name at the `_`.
#[test]
fn a_wildcard_followed_by_an_arm_or_an_else_is_refused() {
    refused_at(
        "fn f(n)\n    match n:\n        _:\n            ? \"any\"\n        2:\n            ? \"two\"\n",
        "f",
        "the pattern `_`, which matches anything: an arm or an `else` after it never runs",
        3,
        9,
    );
    refused_at(
        "fn f(n)\n    match n:\n        1:\n            ? \"one\"\n        _:\n            ? \"any\"\n        \
         else:\n            ? \"other\"\n",
        "f",
        "the pattern `_`, which matches anything: an arm or an `else` after it never runs",
        5,
        9,
    );
    // The wildcard with a guard may stand anywhere: a later arm runs when the
    // guard is false.
    let source = "fn f(a, b)\n    match a:\n        _ if b > 0:\n            ? \"positive b\"\n        \
                  1:\n            ? \"one\"\n        else:\n            ? \"other\"\n?f(1, -1)\n";
    let f = function(source, "f");
    assert_eq!(comparisons(&f).len(), 1, "{}", text(source));
}

/// A leaf that is not a literal of an alternation is refused at the leaf,
/// with the text that names it; the check runs before anything is built.
#[test]
fn a_leaf_that_is_not_a_literal_is_refused_at_the_leaf() {
    for (pattern, column, named) in [
        ("1 | n + 1", 13, "the operator `+`"),
        ("1 | f(1)", 13, "a call"),
        ("1 | m", 13, "a name"),
        ("1 | [1]", 13, "a list literal"),
        ("1 | (2 if n else 3)", 14, "a conditional expression"),
        ("1 | 2 | n * 3", 17, "the operator `*`"),
    ] {
        let source = format!(
            "fn f(n)\n    let m = 2\n    match n:\n        {pattern}:\n            ? \"x\"\n"
        );
        refused_at(&source, "f", named, 4, column);
    }
    // Nothing of the `match` translates once a leaf is refused: the diagnostic
    // names the leaf after a valid arm.
    refused_at(
        "fn f(n)\n    match n:\n        1:\n            ? \"one\"\n        1 | 2 | m:\n            ? \"m\"\n",
        "f",
        "a pattern that is not a literal: a name",
        5,
        17,
    );
}

/// A guard that is not a condition is refused by the rule of the conditions;
/// a `str` guard takes the path of a `str` condition (AZ-0213).
#[test]
fn a_guard_that_is_no_condition_is_refused_and_a_str_guard_is_a_condition() {
    let source = "fn f(n)\n    match n:\n        1 if 1.5:\n            ? \"x\"\n";
    refused_at(source, "f", "a condition that is", 3, 14);
    refused_at(
        source,
        "f",
        "where a condition is an `int`, a `bool` or a `str`",
        3,
        14,
    );
    // A `str` parameter is its box: its length against `0`, in the true
    // block of the comparison; a `str` literal is its truthiness.
    let parameter = "fn f(s: str, n)\n    match n:\n        1 if s:\n            ? \"nonempty\"\n        \
                     else:\n            ? \"empty\"\n?f(\"a\", 1)\n? f(\"\", 1)\n";
    let f = function(parameter, "f");
    let lengths = results_where(&f, |op| matches!(op, Op::StrLen { .. }));
    assert_eq!(lengths.len(), 1, "{}", text(parameter));
    let (then, _) = first_branch(&f);
    assert_eq!(block_of(&f, &lengths[0]), then.as_str());
    assert_eq!(binary(&f, BinaryOp::INe).len(), 1);
    let literal = "fn f(n)\n    match n:\n        1 if \"s\":\n            ? \"x\"\n        else:\n            \
                   ? \"y\"\n?f(1)\n";
    let f = function(literal, "f");
    assert_eq!(
        results_where(&f, |op| matches!(op, Op::Truthy { .. })).len(),
        1,
        "{}",
        text(literal)
    );
}

/// A null test in a guard narrows the name it tests in the body of its arm:
/// the body reads the scalar through one `unbox`, and the name crosses the
/// join of the guard and the join of the arm as a block parameter of its
/// declared union. The `match` is not the last statement of the function on
/// purpose: the implicit `return` would then end the body of each arm, and a
/// join of a dead arm carries no parameter (AZ-0218).
#[test]
fn a_null_test_in_a_guard_narrows_its_name() {
    let source = "fn f(x: int?, n)\n    let done = 0\n    match n:\n        1 if x is not null:\n            \
                  ? x + 1\n        else:\n            ? \"other\"\n    done = 1\n?f(1, 1)\n";
    let f = function(source, "f");
    assert_eq!(
        results_where(&f, |op| matches!(op, Op::KindTest { .. })).len(),
        1,
        "{}",
        text(source)
    );
    let unboxed = results_where(&f, |op| matches!(op, Op::Unbox { .. }));
    assert_eq!(unboxed.len(), 1);
    let Some(Op::Unbox { operand }) = defined_in(&f, &unboxed[0]) else {
        panic!("an `unbox`: {}", text(source))
    };
    assert_eq!(operand, &f.params[0].name);
    let (lhs, _) = only(binary(&f, BinaryOp::IAdd));
    assert_eq!(lhs, unboxed[0], "the body reads the scalar");
    let crossed: Vec<Type> = f
        .blocks
        .iter()
        .flat_map(|block| &block.params)
        .filter(|param| param.name.as_str().starts_with("x."))
        .map(|param| param.ty.clone())
        .collect();
    assert_eq!(crossed.len(), 2, "{}", text(source));
    for ty in crossed {
        assert_eq!(ty, Type::Union(vec![Type::Int, Type::None]));
    }
}

/// A local bound in the body of a guarded arm alone is refused at the
/// statement; a parameter rebound there crosses the two joins as a block
/// parameter.
#[test]
fn the_locals_of_a_guarded_arm() {
    refused_at(
        "fn f(a, b)\n    match a:\n        1 if b > 0:\n            let y = 1\n            ? y\n",
        "f",
        "the local `y`, defined in one arm of a `match` only",
        2,
        5,
    );
    refused_at(
        "fn f(a, b, xs)\n    match a:\n        1 if b > 0:\n            let [y] = xs\n            ? y\n\
         \n?f(1, 1, [2])\n",
        "f",
        "a destructuring `let` inside an arm of an `if` or of a `match`",
        4,
        13,
    );
    let source = "fn f(a, b)\n    match a:\n        1 if b > 0:\n            b = 5\n            ? b\n        \
                  else:\n            ? \"other\"\n    ? b\n?f(1, 1)\n";
    let f = function(source, "f");
    assert_eq!(
        params_starting_with(&f, "b.").len(),
        2,
        "the join of the guard and the join of the arm: {}",
        text(source)
    );
    // The wildcard without a guard is an arm too.
    refused_at(
        "fn f(n, xs)\n    match n:\n        1:\n            ? \"one\"\n        _:\n            let [y] = xs\n\
         \n            ? y\n?f(1, [2])\n",
        "f",
        "a destructuring `let` inside an arm of an `if` or of a `match`",
        6,
        13,
    );
}

/// The `else` of a `match` with a guarded arm runs after the join, where a
/// failed guard and a pattern that did not match both arrive: with a
/// `return` in the body and in the `else` every path returns a `str`. Without
/// an `else`, the paths that reach the join fall off the function: its result
/// is `dynamic`, as for an `if` without `else`.
#[test]
fn the_else_after_a_guarded_arm_runs_where_the_failed_guard_arrives() {
    let source = "fn f(a, b)\n    match a:\n        1 if b > 0:\n            return \"guarded\"\n        \
                  else:\n            return \"other\"\n?f(1, 1)\n";
    let f = function(source, "f");
    assert_eq!(
        shape(&f),
        [
            "entry: br b1, b2",
            "b1: br b5, b6",
            "b5: ret",
            "b6: jump b7",
            "b7: jump b3",
            "b2: jump b3",
            "b3: ret",
        ],
        "{}",
        text(source)
    );
    assert_eq!(f.result, Type::Str, "{}", text(source));

    let falling =
        "fn f(a, b)\n    match a:\n        1 if b > 0:\n            return \"guarded\"\n?f(1, 1)\n";
    let f = function(falling, "f");
    assert_eq!(
        shape(&f),
        [
            "entry: br b1, b2",
            "b1: br b5, b6",
            "b5: ret",
            "b6: jump b7",
            "b7: jump b3",
            "b2: jump b3",
            "b3: ret",
        ],
        "{}",
        text(falling)
    );
    assert_eq!(f.result, Type::Dynamic, "{}", text(falling));
}

/// `break` and `continue` in the body of a guarded arm leave the loop as in
/// any arm: the `continue` and the end of the body jump to the header with
/// the entry edge, the `break` alone jumps to the exit.
#[test]
fn break_and_continue_in_a_guarded_arm_leave_the_loop() {
    let source = "fn f(n)\n    let i = 0\n    while i < n\n        i += 1\n        match i:\n            \
                  1 if n > 0:\n                continue\n            2:\n                break\n            \
                  else:\n                ? i\n        i += 1\n    ? \"done\"\n?f(4)\n";
    let f = function(source, "f");
    assert_eq!(jumps_to(&f, "b1"), 3, "the header: {}", text(source));
    assert_eq!(jumps_to(&f, "b3"), 1, "the exit: {}", text(source));
}

/// A `bool` leaf beside an `int` subject is refused through `==`; a `null`
/// leaf is the comparison of the subject with the box of the null (AZ-0212),
/// at its position in the alternation.
#[test]
fn bool_and_null_leaves_of_an_alternation() {
    refused_at(
        "fn f(n)\n    match n:\n        1 | true:\n            ? \"x\"\n",
        "f",
        "the operator `==` on a `bool`",
        3,
        13,
    );
    let source = "fn f(n)\n    match n:\n        1 | null:\n            ? \"one or nothing\"\n";
    let f = function(source, "f");
    let tests: Vec<_> = f
        .blocks
        .iter()
        .flat_map(|block| &block.instrs)
        .filter(|instruction| {
            matches!(
                &instruction.op,
                Op::DynBinop {
                    op: azro_ir::OperatorCode::Eq,
                    ..
                }
            )
        })
        .collect();
    assert_eq!(tests.len(), 1, "{f:?}");
    assert_eq!(
        tests[0].loc,
        azro_ir::SourceLoc::new(3, 13),
        "the null leaf stands at its position"
    );
    assert_eq!(comparisons(&f).len(), 1);
}

/// The wildcard is a pattern, never a value: a `_` subject names nothing.
#[test]
fn a_wildcard_subject_is_refused_by_name() {
    refused_at(
        "fn f()\n    match _:\n        1:\n            ? 1\n",
        "f",
        "`_`, which is neither a parameter nor a local of the function",
        2,
        11,
    );
}

/// A parameter the guard calls is a function value: the walk of the names a
/// body calls reads the guard.
#[test]
fn a_parameter_called_in_a_guard_is_a_function_value() {
    let source = "fn f(p, n)\n    match n:\n        1 if p(n) == 1:\n            return \"called\"\n    \
                  return \"not called\"\n";
    let f = function(source, "f");
    assert_eq!(f.params[0].ty, Type::Function, "{}", text(source));
    assert!(
        print_function(&f).contains("dyn.call %p.p,"),
        "{}",
        text(source)
    );
}

/// An `await` in a guard keeps the module one that uses `async`/`await`.
#[test]
fn an_await_in_a_guard_keeps_the_module_async() {
    let source = "fn g()\n    return 1\nfn f(n)\n    match n:\n        1 if await g() > 0:\
                  \n            ? 1\n        else:\n            ? 0\n";
    let module = azro_parser::parse(source).expect("the source parses");
    assert!(azro_ast::uses_async_await(&module));
}
