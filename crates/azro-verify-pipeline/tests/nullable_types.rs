//! The narrowing of a union that holds `None` (AZ-0208, the decision (568)):
//! `T?` is `union(T, none)`; a null test of an `if` rebinds the tested name
//! in each arm (the null in one, an `unbox` to `T` in the other); `??` takes
//! the type of its right operand when the left is `T?`; a declared result
//! decides what a function returns; an un-narrowed use is refused by name.

use azro_ir::printer::print_module;
use azro_ir::verify::verify_module;
use azro_ir::{BinaryOp, Op, Type};
use azro_verify_pipeline::TranslationDiagnostic;

/// The module `source` translates to, which must pass the verifier of the
/// Typed IR.
fn translated(source: &str) -> azro_ir::Module {
    let ast = azro_parser::parse(source).expect("the source parses");
    let module = azro_verify_pipeline::translate_module(&ast, "program", source)
        .unwrap_or_else(|diagnostics| panic!("refused: {diagnostics:?}"));
    verify_module(&module).expect("the module passes the verifier");
    module
}

/// The first diagnostic of the refusal of `source`, which must be refused;
/// the Typed IR is printed when the program is admitted.
fn refused(source: &str) -> TranslationDiagnostic {
    let ast = azro_parser::parse(source).expect("the source parses");
    match azro_verify_pipeline::translate_module(&ast, "program", source) {
        Ok(module) => panic!("{source}is admitted:\n{}", print_module(&module)),
        Err(mut diagnostics) => diagnostics.remove(0),
    }
}

/// The Typed IR of `source`, printed.
fn ir_text(source: &str) -> String {
    print_module(&translated(source))
}

/// How many operations of the module answer `yes`.
fn count(source: &str, yes: impl Fn(&Op) -> bool) -> usize {
    translated(source)
        .functions
        .iter()
        .flat_map(|function| function.blocks.iter().flat_map(|block| &block.instrs))
        .map(|instruction| &instruction.op)
        .filter(|op| yes(op))
        .count()
}

/// The types of the block parameters of the function `name`.
fn parameter_types(source: &str, name: &str) -> Vec<Type> {
    translated(source)
        .functions
        .into_iter()
        .find(|function| function.name.as_str() == name)
        .unwrap_or_else(|| panic!("no function `{name}`"))
        .blocks
        .into_iter()
        .flat_map(|block| {
            block
                .params
                .iter()
                .map(|param| param.ty.clone())
                .collect::<Vec<_>>()
        })
        .collect()
}

fn nullable() -> Type {
    Type::Union(vec![Type::Int, Type::None])
}

#[test]
fn the_annotation_gives_the_union_to_a_let_a_parameter_and_a_result() {
    let source = "let maybe: int? = null\nfn f(x: int?) -> int?\n    return x\n";
    let module = translated(source);
    let f = module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "f")
        .expect("the function `f`");
    assert_eq!(f.result, nullable(), "{}", print_module(&module));
    // The parameter of the function is the union.
    assert_eq!(
        f.blocks[0]
            .params
            .iter()
            .map(|param| &param.ty)
            .collect::<Vec<_>>(),
        vec![&nullable()],
        "{}",
        print_module(&module)
    );
    // The annotation `string` on a `let` is admitted.
    assert!(ir_text("let name: string = \"Ada\"\n? name\n").contains("const.str"));
    // `float?` and `bool?` are unions too.
    let text = ir_text("fn g(a: float?, b: bool?)\n    return a ?? 0.0\n");
    assert!(
        text.contains("union(float, none)") && text.contains("union(bool, none)"),
        "{text}"
    );
}

#[test]
fn the_coalesce_of_a_binding_known_to_be_the_null_is_its_right_operand_typed() {
    let source = "let maybe: int? = null\n? maybe ?? 0\n";
    let text = ir_text(source);
    // The null is certain on the path: no test, no box, an `int` printed.
    assert_eq!(
        count(source, |op| matches!(op, Op::KindTest { .. })),
        0,
        "{text}"
    );
    assert_eq!(
        count(source, |op| matches!(op, Op::Box { .. })),
        0,
        "{text}"
    );
    let module = translated(source);
    let module_body = module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "module")
        .expect("the module body");
    let printed = module_body
        .blocks
        .iter()
        .flat_map(|block| &block.instrs)
        .filter_map(|instruction| match &instruction.op {
            Op::Print { operand } => Some(operand),
            _ => None,
        })
        .map(|operand| {
            module_body
                .blocks
                .iter()
                .flat_map(|block| &block.instrs)
                .find(|other| other.result.as_ref() == Some(operand))
                .map(|other| other.op.clone())
        })
        .collect::<Option<Vec<_>>>()
        .expect("the printed value is defined by an instruction");
    assert_eq!(printed, vec![Op::ConstInt(0)], "{text}");
}

#[test]
fn the_coalesce_of_a_nullable_value_narrows_on_the_path_that_is_not_the_null() {
    let source = "fn f(maybe: int?) -> int\n    return maybe ?? 0\n";
    let text = ir_text(source);
    // One test on the box, one `unbox` to `int` on the other path, no box:
    // the end block takes an `int`.
    assert_eq!(
        count(source, |op| matches!(op, Op::KindTest { .. })),
        1,
        "{text}"
    );
    assert_eq!(
        count(source, |op| matches!(op, Op::Unbox { .. })),
        1,
        "{text}"
    );
    assert_eq!(
        count(source, |op| matches!(op, Op::Box { .. })),
        0,
        "{text}"
    );
    assert_eq!(parameter_types(source, "f"), vec![Type::Int], "{text}");
    // A right operand of another type keeps the `dynamic` of the first slice.
    let text = ir_text("fn g(maybe: int?)\n    ? maybe ?? \"n\"\n");
    assert!(text.contains("-> dynamic"), "{text}");
}

/// The arms of a null test: the null in the arm where the test holds, one
/// `unbox` to `int` in the other; the join takes the declared union, the
/// scalar side boxed.
#[test]
fn the_null_test_of_an_if_rebinds_the_name_in_each_arm() {
    let source = "fn show(maybe: int?)\n    if maybe is null\n        ? maybe\n    else\n        ? maybe + 1\n";
    let text = ir_text(source);
    assert_eq!(
        count(source, |op| matches!(op, Op::Unbox { .. })),
        1,
        "{text}"
    );
    assert_eq!(
        count(source, |op| matches!(
            op,
            Op::Binary {
                op: BinaryOp::IAdd,
                ..
            }
        )),
        1,
        "{text}"
    );
    // The scalar of the else arm is boxed for the join, whose parameter is
    // the declared union; the null needs no box.
    assert_eq!(
        count(source, |op| matches!(op, Op::Box { .. })),
        1,
        "{text}"
    );
    assert!(
        text.contains("box %") && text.contains("union(int, none)"),
        "{text}"
    );
    assert_eq!(parameter_types(source, "show"), vec![nullable()], "{text}");
    // The operand of `+` is the `unbox`, an `int`.
    let module = translated(source);
    let show = module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "show")
        .expect("the function `show`");
    let add = show
        .blocks
        .iter()
        .flat_map(|block| &block.instrs)
        .find_map(|instruction| match &instruction.op {
            Op::Binary {
                op: BinaryOp::IAdd,
                lhs,
                ..
            } => Some(lhs.clone()),
            _ => None,
        })
        .expect("the addition");
    let unbox = show
        .blocks
        .iter()
        .flat_map(|block| &block.instrs)
        .find(|instruction| matches!(instruction.op, Op::Unbox { .. }))
        .expect("the unbox");
    assert_eq!(
        unbox.result.as_ref(),
        Some(&add),
        "{}",
        print_module(&module)
    );
    assert_eq!(unbox.ty, Some(Type::Int), "{}", print_module(&module));
}

#[test]
fn is_not_null_and_unless_swap_the_arms() {
    for source in [
        "fn show(maybe: int?)\n    if maybe is not null\n        ? maybe\n    else\n        ? maybe + 1\n",
        "fn show(maybe: int?)\n    unless maybe is null\n        ? maybe\n    else\n        ? maybe + 1\n",
    ] {
        let text = ir_text(source);
        // The arm that adds is the one where the name is not the null.
        assert_eq!(
            count(source, |op| matches!(op, Op::Unbox { .. })),
            1,
            "{text}"
        );
        let module = translated(source);
        let show = module
            .functions
            .iter()
            .find(|function| function.name.as_str() == "show")
            .expect("the function `show`");
        let unbox_block = show
            .blocks
            .iter()
            .find(|block| {
                block
                    .instrs
                    .iter()
                    .any(|instruction| matches!(instruction.op, Op::Unbox { .. }))
            })
            .expect("the block of the unbox");
        assert!(
            unbox_block.instrs.iter().any(|instruction| matches!(
                instruction.op,
                Op::Binary {
                    op: BinaryOp::IAdd,
                    ..
                }
            )),
            "the unbox and the addition stand in one arm:\n{}",
            print_module(&module)
        );
    }
}

#[test]
fn a_store_clears_the_narrowing_and_the_flow_type_follows_the_value() {
    // A store of the null after the join: the coalesce is the right operand.
    let source = "fn show(maybe: int?)\n    if maybe is null\n        ? maybe\n    else\n        ? maybe\n    maybe = null\n    ? maybe ?? 0\n";
    let text = ir_text(source);
    assert_eq!(
        count(source, |op| matches!(op, Op::KindTest { .. })),
        1,
        "{text}"
    );
    assert_eq!(
        count(source, |op| matches!(op, Op::ConstInt(0))),
        1,
        "{text}"
    );
    // `let v: int? = 5`: the flow type of the initializer is `int` on the path.
    let text = ir_text("let v: int? = 5\n? v + 1\n");
    assert!(!text.contains("unbox") && !text.contains("box %"), "{text}");
}

#[test]
fn an_unnarrowed_use_is_refused_by_name() {
    let refusal = "which may be null: test it with `is null` or give it a default with `??`";
    // An operator.
    let diagnostic = refused("fn show(maybe: int?)\n    ? maybe + 1\n");
    assert!(
        diagnostic
            .message
            .contains("the value `maybe`, of type `int?`")
            && diagnostic.message.contains(refusal),
        "{}",
        diagnostic.message
    );
    assert_eq!((diagnostic.line, diagnostic.column), (2, 7));
    // A condition.
    let diagnostic = refused("fn show(maybe: int?)\n    if maybe\n        ? 1\n");
    assert!(
        diagnostic.message.contains("int?") && diagnostic.message.contains(refusal),
        "{}",
        diagnostic.message
    );
    // An index and a range operand.
    for source in [
        "fn show(maybe: int?)\n    xs = [1, 2]\n    ? xs[maybe]\n",
        "fn show(maybe: int?)\n    for i in maybe..3\n        ? i\n",
    ] {
        let diagnostic = refused(source);
        assert!(diagnostic.message.contains(refusal), "{diagnostic:?}");
    }
    // A store of another type into a declared nullable name.
    let diagnostic = refused("fn show(maybe: int?)\n    maybe = \"s\"\n");
    assert!(
        diagnostic
            .message
            .contains("a value of type `str` assigned to `maybe`, declared `int?`"),
        "{}",
        diagnostic.message
    );
    let diagnostic = refused("let maybe: int? = \"s\"\n");
    assert!(
        diagnostic.message.contains("declared `int?`"),
        "{}",
        diagnostic.message
    );
    // `str?`, a nested `int??`, and `T?` on a module-level binding.
    for (source, expected) in [
        ("let s: str? = null\n", "`str?`"),
        ("let n: int?? = null\n", "`int??`"),
        (
            "let maybe: int? = null\n",
            "a module-level binding annotated `int?`: a function reads it without a narrowing",
        ),
    ] {
        let diagnostic = refused(source);
        assert!(
            diagnostic.message.contains(expected),
            "{source}{diagnostic:?}"
        );
    }
}

#[test]
fn a_function_declared_nullable_returns_a_null_on_purpose() {
    let source = "fn f() -> int?\n    return null\nfn g(c: int) -> int?\n    if c\n        return null\n    return 5\n? f()\n";
    let text = ir_text(source);
    let module = translated(source);
    for name in ["f", "g"] {
        let function = module
            .functions
            .iter()
            .find(|function| function.name.as_str() == name)
            .unwrap_or_else(|| panic!("no function `{name}`"));
        assert_eq!(function.result, nullable(), "{name}:\n{text}");
    }
    // The `ret` of the null keeps its value; the scalar returned by `g` is
    // boxed at its `ret`.
    assert!(
        text.contains("ret %") && text.contains("const.none"),
        "{text}"
    );
    assert_eq!(
        count(source, |op| matches!(op, Op::Box { .. })),
        1,
        "{text}"
    );
    // The call is typed the union.
    assert!(text.contains("call @f() -> union(int, none)"), "{text}");
    // A declared result that is not nullable refuses the null by name, as the
    // `-> str` rule words it.
    for (source, expected) in [
        (
            "fn f() -> int\n    return null\n",
            "`return` of the null value in `f`, a function annotated `-> int`",
        ),
        (
            "fn f() -> int\n    return g()\nfn g() -> int?\n    return null\n",
            "`return` of an `int?` in `f`, a function annotated `-> int`",
        ),
        (
            "fn f() -> int?\n    return \"s\"\n",
            "a function annotated `-> int?`",
        ),
    ] {
        let diagnostic = refused(source);
        assert!(
            diagnostic.message.contains(expected),
            "{source}{}",
            diagnostic.message
        );
    }
}

#[test]
fn the_helper_of_a_default_null_is_declared_nullable() {
    let source = "fn f(x: int? = null)\n    ? x ?? 1\nf()\nf(5)\n";
    let module = translated(source);
    let helper = module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "<default of x in f>")
        .expect("the helper of the default");
    assert_eq!(helper.result, nullable(), "{}", print_module(&module));
    let f = module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "f")
        .expect("the function `f`");
    assert_eq!(
        f.blocks[0]
            .params
            .iter()
            .map(|param| &param.ty)
            .collect::<Vec<_>>(),
        vec![&nullable()],
        "{}",
        print_module(&module)
    );
}

#[test]
fn the_chain_of_coalesces_and_the_elif_narrow_once() {
    // `a ?? null ?? "last"` with `a` known to be the null: folded twice.
    let text = ir_text("let a: int? = null\n? a ?? null ?? \"last\"\n");
    assert_eq!(
        count(
            "let a: int? = null\n? a ?? null ?? \"last\"\n",
            |op| matches!(op, Op::KindTest { .. })
        ),
        0,
        "{text}"
    );
    // An `elif` chain narrows each tested name in its own arm.
    let source = "fn show(a: int?, b: int?)\n    if a is null\n        ? a\n    elif b is null\n        ? b\n    else\n        ? a + b\n";
    let text = ir_text(source);
    assert_eq!(
        count(source, |op| matches!(op, Op::Unbox { .. })),
        2,
        "{text}"
    );
}
