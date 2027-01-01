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

fn nullable() -> Type {
    Type::Union(vec![Type::Int, Type::None])
}

fn instructions(source: &str) -> Vec<(Op, Option<Type>)> {
    translated(source)
        .functions
        .iter()
        .flat_map(|function| function.blocks.iter().flat_map(|block| &block.instrs))
        .map(|instruction| (instruction.op.clone(), instruction.ty.clone()))
        .collect()
}

/// How many operations of the module answer `yes`.
fn count(source: &str, yes: impl Fn(&Op) -> bool) -> usize {
    instructions(source)
        .iter()
        .filter(|(op, _)| yes(op))
        .count()
}

/// How many boxes of the module are written the type `ty`.
fn boxes_written(source: &str, ty: &Type) -> usize {
    instructions(source)
        .iter()
        .filter(|(op, written)| matches!(op, Op::Box { .. }) && written.as_ref() == Some(ty))
        .count()
}

/// The types of the block parameters of the function `name`.
fn parameter_types(source: &str, name: &str) -> Vec<Type> {
    translated(source)
        .functions
        .iter()
        .find(|function| function.name.as_str() == name)
        .unwrap_or_else(|| panic!("no function `{name}`"))
        .blocks
        .iter()
        .flat_map(|block| block.params.iter().map(|param| param.ty.clone()))
        .collect()
}

/// The types of the parameters of the function `name`.
fn parameters(source: &str, name: &str) -> Vec<Type> {
    translated(source)
        .functions
        .iter()
        .find(|function| function.name.as_str() == name)
        .unwrap_or_else(|| panic!("no function `{name}`"))
        .params
        .iter()
        .map(|param| param.ty.clone())
        .collect()
}

fn result_of(source: &str, name: &str) -> Type {
    translated(source)
        .functions
        .iter()
        .find(|function| function.name.as_str() == name)
        .unwrap_or_else(|| panic!("no function `{name}`"))
        .result
        .clone()
}

#[test]
fn the_annotation_gives_the_union_to_a_let_a_parameter_and_a_result() {
    let source = "fn f(x: int?) -> int?\n    return x\nfn g(maybe: int?)\n    let other: int? = null\n    ? other\n    done = 1\n";
    assert_eq!(result_of(source, "f"), nullable(), "{source}");
    assert_eq!(parameters(source, "f"), vec![nullable()], "{source}");
    // The binding of the null in `g` and the type of its parameter.
    assert!(ir_text(source).contains("const.none"), "{source}");
    assert_eq!(result_of(source, "g"), Type::None);
    // The annotation `string` on a top-level `let` is admitted.
    assert!(ir_text("let name: string = \"Ada\"\n? name\n").contains("const.str"));
    // `float?` and `bool?` are unions too.
    let unions = ir_text("fn h(a: float?, b: bool?)\n    return a ?? 0.0\n");
    assert!(
        unions.contains("union(float, none)") && unions.contains("union(bool, none)"),
        "{unions}"
    );
}

#[test]
fn the_coalesce_of_a_binding_known_to_be_the_null_is_its_right_operand_typed() {
    let source = "fn show()\n    let maybe: int? = null\n    ? maybe ?? 0\n    done = 1\n";
    let text = ir_text(source);
    // The null is certain on the path: no test, no box, an `int` printed.
    assert_eq!(
        count(source, |op| matches!(op, Op::KindTest { .. })),
        0,
        "{text}"
    );
    assert_eq!(
        count(source, |op| matches!(op, Op::Box { .. })),
        1,
        "{text}"
    );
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
    let other = ir_text("fn g(maybe: int?)\n    ? maybe ?? \"n\"\n    done = 1\n");
    assert!(other.contains("-> dynamic"), "{other}");
}

/// The arms of a null test: the null in the arm where the test holds, one
/// `unbox` to `int` in the other; the join takes the declared union, the
/// scalar side boxed.
#[test]
fn the_null_test_of_an_if_rebinds_the_name_in_each_arm() {
    let source = "fn show(maybe: int?)\n    if maybe is null\n        ? maybe\n    else\n        ? maybe + 1\n    done = 1\n";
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
    // the declared union; the null is its box already.
    assert_eq!(boxes_written(source, &nullable()), 1, "{text}");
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
        "fn show(maybe: int?)\n    if maybe is not null\n        ? maybe + 1\n    else\n        ? maybe\n    done = 1\n",
        "fn show(maybe: int?)\n    unless maybe is null\n        ? maybe + 1\n    else\n        ? maybe\n    done = 1\n",
    ] {
        // The arm that adds is the one where the name is not the null.
        assert_eq!(
            count(source, |op| matches!(op, Op::Unbox { .. })),
            1,
            "{source}"
        );
        let module = translated(source);
        let show = module
            .functions
            .iter()
            .find(|function| function.name.as_str() == "show")
            .expect("the function `show`");
        assert!(
            show.blocks.iter().any(|block| {
                let ops = block
                    .instrs
                    .iter()
                    .filter_map(|instruction| match instruction.op {
                        Op::Unbox { .. } => Some(true),
                        Op::Binary {
                            op: BinaryOp::IAdd, ..
                        } => Some(false),
                        _ => None,
                    })
                    .collect::<Vec<_>>();
                ops == vec![true, false]
            }),
            "the unbox and the addition stand in one arm, in that order:\n{}",
            print_module(&module)
        );
    }
}

#[test]
fn a_store_clears_the_narrowing_and_the_flow_type_follows_the_value() {
    // A store of the null after the join: the coalesce is the right operand.
    let source = "fn show(maybe: int?)\n    if maybe is null\n        ? maybe\n    else\n        ? maybe\n    maybe = null\n    ? maybe ?? 0\n    done = 1\n";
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
    let source = "fn flow()\n    let v: int? = 5\n    ? v + 1\n    done = 1\n";
    assert_eq!(
        count(source, |op| matches!(op, Op::Unbox { .. })),
        0,
        "{source}"
    );
    assert_eq!(boxes_written(source, &nullable()), 0, "{source}");
}

#[test]
fn an_unnarrowed_use_is_refused_by_name() {
    let refusal = "which may be null: test it with `is null` or give it a default with `??`";
    // An operator.
    let diagnostic = refused("fn show(maybe: int?)\n    ? maybe + 1\n    done = 1\n");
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
    let diagnostic = refused("fn show(maybe: int?)\n    if maybe\n        ? 1\n    done = 1\n");
    assert!(
        diagnostic.message.contains("int?") && diagnostic.message.contains(refusal),
        "{}",
        diagnostic.message
    );
    // The operand of a range.
    let diagnostic =
        refused("fn show(maybe: int?)\n    for i in maybe..3\n        ? i\n    done = 1\n");
    assert!(
        diagnostic.message.contains(refusal),
        "{}",
        diagnostic.message
    );
    // A store of another type into a declared nullable name.
    let diagnostic = refused("fn show(maybe: int?)\n    maybe = \"s\"\n    done = 1\n");
    assert!(
        diagnostic
            .message
            .contains("a value of type `str` assigned to `maybe`, declared `int?`"),
        "{}",
        diagnostic.message
    );
    let diagnostic = refused("fn show()\n    let maybe: int? = \"s\"\n    done = 1\n");
    assert!(
        diagnostic.message.contains("declared `int?`"),
        "{}",
        diagnostic.message
    );
    // An un-narrowed use in the module body and in a function is refused by
    // name (AZ-0216): the binding annotated `T?` at the top level is read
    // as `int?` everywhere.
    for (source, expected) in [
        (
            "fn f() -> int?\n    return null\nlet maybe: int? = f()\n? maybe + 1\n",
            "the value `maybe`, of type `int?`",
        ),
        (
            "fn f() -> int?\n    return null\nlet maybe: int? = f()\nif maybe\n    ? 1\n",
            refusal,
        ),
        (
            "fn f() -> int?\n    return null\nlet maybe: int? = f()\nfor i in maybe..3\n    ? i\n",
            refusal,
        ),
        (
            "let maybe: int? = null\nfn use()\n    return maybe + 1\n",
            "the value `maybe`, of type `int?`",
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
fn a_function_declared_nullable_returns_a_null_on_purpose() {
    let source = "fn f() -> int?\n    return null\nfn g(c: int) -> int?\n    if c\n        return null\n    return 5\n? f()\n";
    let text = ir_text(source);
    for name in ["f", "g"] {
        assert_eq!(result_of(source, name), nullable(), "{name}:\n{text}");
    }
    // The `ret` of the null keeps its value; the scalar returned by `g` is
    // boxed at its `ret`.
    assert!(
        text.contains("ret %") && text.contains("const.none"),
        "{text}"
    );
    assert_eq!(boxes_written(source, &nullable()), 1, "{text}");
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
    assert_eq!(
        result_of(source, "<default of x in f>"),
        nullable(),
        "{source}"
    );
    assert_eq!(parameters(source, "f"), vec![nullable()], "{source}");
}

#[test]
fn the_chain_of_coalesces_and_the_elif_narrow_once() {
    // `a ?? null ?? "last"` with `a` known to be the null: folded twice.
    let source = "fn chain()\n    let a: int? = null\n    ? a ?? null ?? \"last\"\n    done = 1\n";
    assert_eq!(
        count(source, |op| matches!(op, Op::KindTest { .. })),
        0,
        "{source}"
    );
    // An `elif` chain narrows each tested name in its own arm.
    let source = "fn show(a: int?, b: int?)\n    if a is null\n        ? a\n    elif b is null\n        ? b\n    else\n        ? a + b\n    done = 1\n";
    assert_eq!(
        count(source, |op| matches!(op, Op::Unbox { .. })),
        2,
        "{source}"
    );
}

/// A module-level binding annotated `T?` (AZ-0216, the decision (574)): every
/// function that reads it reads the declared union, and the forms of AZ-0208
/// narrow it there; the module body follows the flow of its own value.
/// The narrowing holds inside the arm of the test: at the join the name is
/// the union again, even when the other arm returned (the rule of a join).
#[test]
fn a_module_level_binding_annotated_nullable_reaches_every_function_as_the_declared_union() {
    let source = "let maybe: int? = null\nfn value()\n    return maybe ?? 0\nfn test()\n    if maybe is null\n        return 1\n    else\n        return maybe + 1\n";
    let text = ir_text(source);
    assert_eq!(result_of(source, "value"), Type::Int, "{text}");
    assert_eq!(result_of(source, "test"), Type::Int, "{text}");
    // One test and one `unbox` in each function; the read keeps its row
    // `-> dynamic`, the slot holding the box of the null.
    assert_eq!(
        count(source, |op| matches!(op, Op::KindTest { .. })),
        2,
        "{text}"
    );
    assert_eq!(
        count(source, |op| matches!(op, Op::Unbox { .. })),
        2,
        "{text}"
    );
    // The test of `test` reads the binding, and its arm reads it again.
    assert_eq!(
        text.matches("load.global $global.maybe -> dynamic").count(),
        3,
        "{text}"
    );
    assert_eq!(text.matches("store.box $global.maybe").count(), 1, "{text}");
    // The module body follows the flow of its own value: the null certain
    // there makes `??` the right operand, without a test.
    let source = "let maybe: int? = null\n? maybe ?? 0\nfn f()\n    return maybe ?? 0\n";
    assert_eq!(
        count(source, |op| matches!(op, Op::KindTest { .. })),
        1,
        "{source}"
    );
}

/// A store to a module-level binding annotated `T?` inside a function is a
/// rebinding of the name in that function (the flow type of the value): the
/// other functions still read the declared union, and no function writes the
/// slot.
#[test]
fn a_store_of_a_module_level_nullable_binding_rebinds_the_name_in_its_function_alone() {
    let source = "let maybe: int? = null\nfn f()\n    maybe = 5\n    return maybe + 1\nfn g()\n    return maybe ?? 0\n";
    let text = ir_text(source);
    assert_eq!(result_of(source, "f"), Type::Int, "{text}");
    assert_eq!(result_of(source, "g"), Type::Int, "{text}");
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
    assert_eq!(text.matches("store.box $global.maybe").count(), 1, "{text}");
    // After a read the name is declared in the function: a store of another
    // type is refused by name.
    let diagnostic =
        refused("let maybe: int? = null\nfn f()\n    ? maybe ?? 0\n    maybe = \"s\"\n");
    assert!(
        diagnostic
            .message
            .contains("a value of type `str` assigned to `maybe`, declared `int?`"),
        "{}",
        diagnostic.message
    );
}

/// A dead path binds nothing at the join (AZ-0218, the decision (576)): after
/// `if x is null { return … }` the name keeps the narrowing of the live path,
/// the `int` of one `unbox`, with no union and no second test.
#[test]
fn a_dead_arm_keeps_the_narrowing_of_the_live_path() {
    let source =
        "fn f(maybe: int?) -> int\n    if maybe is null\n        return 0\n    return maybe + 1\n";
    let text = ir_text(source);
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
    // No block parameter: the join is the binding of the live path.
    assert!(parameter_types(source, "f").is_empty(), "{text}");
    assert_eq!(result_of(source, "f"), Type::Int, "{text}");
    // The mirror: the dead arm is the one where the name is not the null.
    let mirror = "fn g(maybe: int?) -> int\n    if maybe is not null\n        return maybe + 1\n    return 5\n";
    let text = ir_text(mirror);
    assert_eq!(
        count(mirror, |op| matches!(op, Op::KindTest { .. })),
        1,
        "{text}"
    );
    assert_eq!(
        count(mirror, |op| matches!(op, Op::Unbox { .. })),
        1,
        "{text}"
    );
    assert!(parameter_types(mirror, "g").is_empty(), "{text}");
    assert_eq!(result_of(mirror, "g"), Type::Int, "{text}");
    // The live path kept the null: the name is the null after the join, and
    // the one `unbox` is the one of the dead arm.
    let kept =
        "fn h(maybe: int?)\n    if maybe is not null\n        return\n    ? maybe\n    done = 1\n";
    let unboxes = count(kept, |op| matches!(op, Op::Unbox { .. }));
    let tests = count(kept, |op| matches!(op, Op::KindTest { .. }));
    let text = ir_text(kept);
    assert!(text.contains("const.none"), "{text}");
    assert_eq!(unboxes, 1, "{text}");
    assert_eq!(tests, 1, "{text}");
}

#[test]
fn a_module_level_binding_keeps_the_narrowing_after_a_dead_arm() {
    let source = "let maybe: int? = null\nfn f() -> int\n    if maybe is null\n        return 0\n    return maybe + 1\n";
    let text = ir_text(source);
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
    assert!(parameter_types(source, "f").is_empty(), "{text}");
    assert_eq!(result_of(source, "f"), Type::Int, "{text}");
}

/// An `elif` chain narrows once at its join: the path of an `is null` that
/// returns knows the name is not the null, and the `elif` arms read the
/// `int` of one `unbox`.
#[test]
fn an_elif_chain_narrows_once_at_its_join() {
    let source = "fn f(maybe: int?) -> int\n    if maybe is null\n        return 0\n    elif c(maybe)\n        return maybe + 1\n    return maybe + 2\nfn c(x: int) -> int\n    return x\n";
    let text = ir_text(source);
    assert_eq!(
        count(source, |op| matches!(op, Op::Unbox { .. })),
        1,
        "{text}"
    );
    assert_eq!(result_of(source, "f"), Type::Int, "{text}");
    // `raise`, `break` and `continue` leave the join too.
    for source in [
        "fn f(maybe: int?) -> int\n    if maybe is null\n        raise 1\n    return maybe + 1\n",
        "fn f(maybe: int?) -> int\n    n = 0\n    while n < 2\n        if maybe is null\n            break\n        n = maybe + 1\n    return n\n",
        "fn f(maybe: int?) -> int\n    n = 0\n    while n < 2\n        if maybe is null\n            continue\n        n = maybe + n\n    return n\n",
    ] {
        let text = ir_text(source);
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
        assert_eq!(result_of(source, "f"), Type::Int, "{text}");
    }
}

/// A narrowing in the body of a loop does not reach the header: the body
/// narrows and the next iteration tests again; no block parameter carries
/// the union out of the body.
#[test]
fn a_loop_tests_again_at_each_iteration() {
    let source = "fn f(maybe: int?) -> int\n    n = 0\n    while n < 2\n        if maybe is null\n            n = n + 1\n        else\n            n = maybe + n\n    return n\n";
    let text = ir_text(source);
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
    assert_eq!(result_of(source, "f"), Type::Int, "{text}");
    // The header carries `n` alone, typed `int`: the name is read anew at
    // each iteration. The union is the join of the `if` inside the body,
    // where the scalar is boxed once.
    let parameters = parameter_types(source, "f");
    assert_eq!(
        parameters.iter().filter(|ty| **ty == nullable()).count(),
        1,
        "{text}"
    );
    assert!(
        parameters
            .iter()
            .all(|ty| *ty == Type::Int || *ty == nullable()),
        "{text}"
    );
    assert_eq!(boxes_written(source, &nullable()), 1, "{text}");
}

/// A name declared `T?` keeps its declared type at a join — never `dynamic`
/// (AZ-0311, the decision (B-9)). After an `if` whose arm returned on one of
/// its paths, a parameter annotated `int?` the other path did not narrow
/// crosses the join as the declared union: the null the live path of the arm
/// kept (AZ-0218) joins the box of the name as the union, and so does the
/// `int` of the mirror, boxed once on its edge. The test of the null is the
/// only one, and the `unbox` the one of the arm.
#[test]
fn a_parameter_declared_nullable_keeps_its_declared_union_at_a_join() {
    let source = "fn f(maybe: int?, n) -> int?\n    if n > 0\n        if maybe is not null\n            ? maybe + 1\n            return null\n    return maybe\n";
    let text = ir_text(source);
    assert_eq!(parameter_types(source, "f"), vec![nullable()], "{text}");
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
    // The null is its box already: nothing is boxed for the join.
    assert_eq!(boxes_written(source, &nullable()), 0, "{text}");
    assert_eq!(result_of(source, "f"), nullable(), "{text}");
    // The mirror: the arm that returned is the one where the name is the
    // null; the live path of the inner `if` kept the `int`, boxed once where
    // it crosses the join.
    let mirror = "fn g(maybe: int?, n) -> int?\n    if n > 0\n        if maybe is null\n            return maybe\n    return maybe\n";
    let text = ir_text(mirror);
    assert_eq!(parameter_types(mirror, "g"), vec![nullable()], "{text}");
    assert_eq!(
        count(mirror, |op| matches!(op, Op::KindTest { .. })),
        1,
        "{text}"
    );
    assert_eq!(
        count(mirror, |op| matches!(op, Op::Unbox { .. })),
        1,
        "{text}"
    );
    assert_eq!(boxes_written(mirror, &nullable()), 1, "{text}");
    // A local no annotation declares holds the declared union at the entry
    // of the branches: it takes it at the join too.
    let local = "fn h(maybe: int?, n) -> int?\n    let m = maybe\n    if n > 0\n        if m is not null\n            return m + 1\n    return m\n";
    let text = ir_text(local);
    assert_eq!(parameter_types(local, "h"), vec![nullable()], "{text}");
    assert_eq!(
        count(local, |op| matches!(op, Op::KindTest { .. })),
        1,
        "{text}"
    );
}

/// The same form for a module-level binding annotated `T?`: no block
/// parameter can carry the box of its slot (its row is `dynamic`), so the
/// narrowing of the one path is left at the join and the name is read anew
/// after it, as the declared union — never `dynamic`, and never refused as a
/// local of one path, whether the other path is live or returned. A store is
/// never left that way: it rebinds the name in the function.
#[test]
fn a_module_level_binding_declared_nullable_is_read_anew_after_a_join() {
    let source = "let maybe: int? = 1\nfn f(n) -> int\n    if n > 0\n        if maybe is not null\n            return maybe + 1\n    return maybe ?? 0\n";
    let text = ir_text(source);
    // No parameter carries the name: the one parameter is the `int` of the
    // `??`, and nothing is typed `dynamic`.
    assert_eq!(parameter_types(source, "f"), vec![Type::Int], "{text}");
    assert!(!text.contains(": dynamic)"), "{text}");
    // The test of the guard and the test of the `??` after the join: the name
    // is the declared union there again.
    assert_eq!(
        count(source, |op| matches!(op, Op::KindTest { .. })),
        2,
        "{text}"
    );
    assert_eq!(
        count(source, |op| matches!(op, Op::Unbox { .. })),
        2,
        "{text}"
    );
    assert_eq!(result_of(source, "f"), Type::Int, "{text}");
    // The arm that read the binding returned: the join merges nothing.
    let returned = "let maybe: int? = 1\nfn g(n) -> int\n    if n > 0\n        if maybe is null\n            return 0\n        return maybe + 1\n    return 5\n";
    let text = ir_text(returned);
    assert!(parameter_types(returned, "g").is_empty(), "{text}");
    assert_eq!(
        count(returned, |op| matches!(op, Op::KindTest { .. })),
        1,
        "{text}"
    );
    assert_eq!(
        count(returned, |op| matches!(op, Op::Unbox { .. })),
        1,
        "{text}"
    );
    assert_eq!(result_of(returned, "g"), Type::Int, "{text}");
    // A store is kept: its join with the slot is refused as before.
    let diagnostic = refused(
        "let maybe: int? = 1\nfn h(n) -> int?\n    if n > 0\n        maybe = 5\n    return maybe\n",
    );
    assert!(
        diagnostic
            .message
            .contains("defined in one arm of an `if` only"),
        "{}",
        diagnostic.message
    );
}
