//! The translation of the concatenation of two strings (AZ-0099, slice 3):
//! `+` on two `str` values, on a `str` and the result of a concatenation, and
//! the augmented assignment `+=` on a `str` binding build, each, two boxes
//! and one `dyn.binop AZOP_ADD`, which the backend lowers through the
//! concatenation service of the managed heap. The result is a `dynamic`
//! value the translation knows to be a string: the print takes it as the
//! box it is, and it concatenates again. Any other operator on a string, and `+` on a string
//! and a value of another type, stay refused.

use std::collections::BTreeSet;

use azro_ir::verify::verify_module;
use azro_ir::{BinaryOp, Op, Terminator, Type, ValueId};
use azro_verify_pipeline::translate_module;

/// The module `source` translates to, which must pass the verifier of the
/// Typed IR.
fn translated(source: &str) -> azro_ir::Module {
    let ast = azro_parser::parse(source).expect("the source parses");
    let module = translate_module(&ast, "program", source)
        .unwrap_or_else(|diagnostics| panic!("refused: {diagnostics:?}"));
    azro_ir::verify::verify_module(&module).expect("the module passes the verifier");
    module
}

/// The ops of the module body, as names, with the operator of a `dyn.binop`.
fn ops(module: &azro_ir::Module) -> Vec<String> {
    module.functions[0].blocks[0]
        .instrs
        .iter()
        .map(|instruction| match &instruction.op {
            Op::DynBinop { op, .. } => format!("dyn.binop {op}"),
            Op::Box { .. } => "box".to_owned(),
            Op::Print { .. } => "print".to_owned(),
            Op::ConstStr(text) => format!("const.str {text:?}"),
            _ => "other".to_owned(),
        })
        .collect()
}

#[test]
fn two_literals_concatenate_into_a_box_the_translation_knows_is_a_string() {
    let module = translated("? \"a\" + \"b\"\n");
    assert_eq!(
        ops(&module),
        [
            "const.str \"a\"",
            "const.str \"b\"",
            "box",
            "box",
            "dyn.binop AZOP_ADD",
            "print",
        ]
    );
    // The result is a `dynamic` value, a box already: the print takes it as
    // it is, and the backend sees the box `AZVK_STR` the service returns.
    assert_eq!(
        module.functions[0].blocks[0].instrs[4].ty,
        Some(Type::Dynamic)
    );
}

#[test]
fn a_chain_and_the_augmented_assignment_concatenate_again() {
    let module = translated("? \"a\" + \"b\" + \"c\"\n");
    assert_eq!(
        ops(&module),
        [
            "const.str \"a\"",
            "const.str \"b\"",
            "box",
            "box",
            "dyn.binop AZOP_ADD",
            "const.str \"c\"",
            "box",
            "dyn.binop AZOP_ADD",
            "print",
        ]
    );
    let module = translated("s = \"ab\"\ns += \"cd\"\n? s\n");
    assert_eq!(
        ops(&module),
        [
            "const.str \"ab\"",
            "const.str \"cd\"",
            "box",
            "box",
            "dyn.binop AZOP_ADD",
            "print",
        ]
    );
}

#[test]
fn a_mixed_addition_stays_refused() {
    // The repetition with `*` translates since AZ-0164 (`string_services.rs`).
    for (source, construct) in [
        ("? \"a\" + 1\n", "the operator `+` on a `str`"),
        ("? 1 + \"a\"\n", "the operator `+` on a `str`"),
    ] {
        let ast = azro_parser::parse(source).expect("the source parses");
        let diagnostics =
            translate_module(&ast, "program", source).expect_err("the construct is refused");
        assert!(
            diagnostics[0].message.contains(construct),
            "{source:?}: {:?} does not name {construct:?}",
            diagnostics[0].message
        );
    }
}

/// A built string that crosses a block edge is a string the translation
/// knows (AZ-0140): the parameter of the merge of an `if`, of a conditional
/// expression and of the header and the exit of a loop that carries one is
/// marked, so the comparison on it is a row `seq` to `sge` the verifier
/// admits (every edge into the block passes a string box), and the body of
/// the loop concatenates its own parameter.
#[test]
fn a_built_string_across_a_block_edge_compares_and_concatenates() {
    for source in [
        "s = \"a\" + \"b\"\nt = \"a\" + \"bc\"\nd = s if 1 else t\n? d == \"ab\"\n? d < t\n",
        "s = \"a\" + \"b\"\nt = \"a\" + \"bc\"\nif 1:\n    d = s\nelse:\n    d = t\n? d == \"ab\"\n",
        "s = \"a\" + \"b\"\nn = 0\nwhile n < 2:\n    s = s + \"c\"\n    n = n + 1\n? s == \"abcc\"\n",
        "s = \"a\" + \"b\"\nif 1:\n    d = s\nelse:\n    d = \"xyz\"\n? d == \"ab\"\n",
    ] {
        let module = translated(source);
        assert!(
            module
                .functions
                .iter()
                .flat_map(|function| &function.blocks)
                .flat_map(|block| &block.instrs)
                .any(|instruction| matches!(
                    instruction.op,
                    Op::Binary {
                        op: BinaryOp::SEq,
                        ..
                    }
                )),
            "{source:?}: no comparison of strings on the parameter of a block"
        );
    }
}

/// The names the instructions of the module body whose op `is` recognizes
/// define.
fn defined_by(module: &azro_ir::Module, is: fn(&Op) -> bool) -> BTreeSet<String> {
    module.functions[0]
        .blocks
        .iter()
        .flat_map(|block| &block.instrs)
        .filter(|instruction| instruction.result.is_some() && is(&instruction.op))
        .map(|instruction| {
            instruction
                .result
                .as_ref()
                .map(ValueId::as_str)
                .unwrap_or("")
        })
        .map(str::to_owned)
        .collect()
}

/// The arguments each edge into the block `label` of the module body passes:
/// one list per edge, in textual order.
fn args_into(module: &azro_ir::Module, label: &str) -> Vec<Vec<String>> {
    let mut edges = Vec::new();
    let names = |args: &[ValueId]| args.iter().map(|arg| arg.as_str().to_owned()).collect();
    for block in &module.functions[0].blocks {
        match &block.term {
            Terminator::Jump { target, args, .. } if target.as_str() == label => {
                edges.push(names(args));
            }
            Terminator::Br {
                then_edge,
                else_edge,
                ..
            } => {
                for edge in [then_edge, else_edge] {
                    if edge.target.as_str() == label {
                        edges.push(names(&edge.args));
                    }
                }
            }
            _ => {}
        }
    }
    edges
}

fn is_concatenation(op: &Op) -> bool {
    matches!(op, Op::DynBinop { .. })
}

fn is_literal(op: &Op) -> bool {
    matches!(op, Op::ConstStr(_))
}

/// Whether the module body compares two strings (`seq`).
fn compares_strings(module: &azro_ir::Module) -> bool {
    module.functions[0]
        .blocks
        .iter()
        .flat_map(|block| &block.instrs)
        .any(|instruction| {
            matches!(
                instruction.op,
                Op::Binary {
                    op: BinaryOp::SEq,
                    ..
                }
            )
        })
}

/// A function of the native entry that holds a concatenation and no other
/// raising instruction (AZ-0140, slice (c); F2 of BACKEND-61): R18 returns a
/// status and its lowering takes the error edge, so the translation gives the
/// function its `err` block, which ends in `ret_err`, and the verifier admits
/// it (V6). The string stays in its function: the function returns a value
/// computed from it (the decision (173)).
#[test]
fn a_function_that_holds_a_concatenation_has_its_err_block() {
    let source = "fn f(n):\n    s = \"a\" + \"b\"\n    if s == \"ab\":\n        n = n + 1\n    return n\n\
                  ? f(0)\n? f(1)\n";
    let module = translated(source);
    let f = &module
        .functions
        .iter()
        .find(|function| function.name.as_str() == "f")
        .expect("the function `f`");
    let err = f
        .blocks
        .iter()
        .find(|block| block.label.as_str() == "err")
        .expect("the function has its `err` block");
    assert!(matches!(err.term, Terminator::RetErr));
    assert!(err.params.is_empty() && err.instrs.is_empty());
    assert!(
        f.blocks
            .iter()
            .flat_map(|block| &block.instrs)
            .any(|instruction| is_concatenation(&instruction.op)),
        "the function holds a concatenation"
    );
}

/// A conditional expression whose arms are a built string and a `str` literal
/// (AZ-0140, slice (c); F3 of BACKEND-61): the merge is a `dynamic`
/// parameter, as the merge of an `if` is; each arm crosses its edge as it is,
/// the literal taking its static box where the lowering passes it (ABI 3.3).
/// The parameter is a string box on every edge, so the comparison and a
/// concatenation on the result are admitted.
#[test]
fn a_conditional_expression_merges_a_built_string_and_a_literal() {
    for source in [
        "s = \"a\" + \"b\"\nd = s if 1 else \"x\"\n? d == \"ab\"\n? d + \"!\"\n",
        "s = \"a\" + \"b\"\nd = \"x\" if 1 else s\n? d == \"ab\"\n",
    ] {
        let module = translated(source);
        let body = &module.functions[0];
        let merges: Vec<&str> = body
            .blocks
            .iter()
            .filter(|block| block.params.len() == 1 && block.params[0].ty == Type::Dynamic)
            .map(|block| block.label.as_str())
            .collect();
        assert_eq!(merges.len(), 1, "{source:?}: the merge of the arms");
        let built = defined_by(&module, is_concatenation);
        let literal = defined_by(&module, is_literal);
        let edges = args_into(&module, merges[0]);
        assert_eq!(edges.len(), 2, "{source:?}: two edges into the merge");
        for edge in &edges {
            assert_eq!(
                edge.len(),
                1,
                "{source:?}: one argument per edge, {edges:?}"
            );
        }
        let args: Vec<&String> = edges.iter().flat_map(|edge| edge.iter()).collect();
        assert!(
            args.iter().any(|arg| built.contains(*arg)),
            "{source:?}: one edge passes the built string, {args:?}"
        );
        assert!(
            args.iter().any(|arg| literal.contains(*arg)),
            "{source:?}: one edge passes the literal, {args:?}"
        );
        assert!(compares_strings(&module), "{source:?}");
    }
}

/// A loop that carries a local holding a `str` literal and assigns a built
/// string to it (AZ-0140, slice (c); F4 of BACKEND-61): the header and the
/// exit take a `dynamic` parameter; the entry edge passes the literal and the
/// back edge the concatenation of the body, so the parameter is a string box
/// on every edge. A body that assigns a literal to the carried string, or
/// leaves by `break` after building one, passes it the same way.
#[test]
fn a_loop_carries_a_local_that_becomes_a_built_string() {
    for source in [
        "s = \"a\"\nn = 0\nwhile n < 2:\n    s = s + \"b\"\n    n = n + 1\n? s == \"abb\"\n",
        "s = \"a\"\nn = 0\nwhile n < 2:\n    n = n + 1\n    s = \"xy\"\n? s == \"xy\"\n",
        "s = \"a\"\nn = 0\nwhile n < 3:\n    n = n + 1\n    if n > 1:\n        break\n    s = s + \"b\"\n\
         ? s + \"!\"\n",
    ] {
        let module = translated(source);
        // The header of the loop: its last parameter is the carried string,
        // `dynamic`; two edges reach it, the entry edge and the back edge.
        let body = &module.functions[0];
        let headers: Vec<&str> = body
            .blocks
            .iter()
            .filter(|block| {
                block.params.len() == 2
                    && block.params[0].ty == Type::Int
                    && block.params[1].ty == Type::Dynamic
                    && matches!(block.term, Terminator::Br { .. })
            })
            .map(|block| block.label.as_str())
            .collect();
        assert_eq!(headers.len(), 1, "{source:?}: one loop header");
        let built = defined_by(&module, is_concatenation);
        let literal = defined_by(&module, is_literal);
        let edges = args_into(&module, headers[0]);
        assert_eq!(
            edges.len(),
            2,
            "{source:?}: the entry edge and the back edge"
        );
        for edge in &edges {
            assert_eq!(
                edge.len(),
                2,
                "{source:?}: the counter and the string, {edges:?}"
            );
        }
        // The first edge in textual order is the entry edge: it passes the
        // literal the local holds where the loop starts.
        assert!(
            literal.contains(&edges[0][1]),
            "{source:?}: the entry edge passes the literal, {edges:?}"
        );
        // The back edge passes a string: the concatenation the body built, or
        // the literal the body assigned.
        assert!(
            built.contains(&edges[1][1]) || literal.contains(&edges[1][1]),
            "{source:?}: the back edge passes a string, {edges:?}"
        );
        assert!(
            compares_strings(&module) || source.contains("? s + \"!\""),
            "{source:?}"
        );
    }
}

/// A merge of an `if` whose string parameter is not the first (VERIFY-37,
/// Q4 and the mutant M3 of the analysis): the names merge in alphabetical
/// order, so a local that keeps an `int` is the first parameter and a local
/// that receives a built string in one arm and a literal in the other is the
/// second; the verifier proves that position alone, and the comparison after
/// the merge is admitted.
#[test]
fn a_merge_whose_string_parameter_is_not_the_first_compares() {
    let source = "s = \"a\" + \"b\"\na = 0\nif 1:\n    a = 1\n    s = s\nelse:\n    a = 2\n    s = \"xyz\"\n\
                  ? a\n? s == \"ab\"\n";
    let module = translated(source);
    let body = &module.functions[0];
    let merges: Vec<&azro_ir::Block> = body
        .blocks
        .iter()
        .filter(|block| block.params.len() == 2)
        .collect();
    assert_eq!(merges.len(), 1, "one merge of two parameters");
    assert_eq!(merges[0].params[0].ty, Type::Int);
    assert_eq!(merges[0].params[1].ty, Type::Dynamic);
    let edges = args_into(&module, merges[0].label.as_str());
    assert_eq!(edges.len(), 2);
    assert!(compares_strings(&module));
}

/// The gate of the verifier decides on the module: a loop whose body assigns
/// to the local it carries a value no analysis proves a string is translated,
/// and since AZ-0359 the comparison after the loop takes a string kind test
/// on its parameter, the row on the string arm and `raise.type` on the other
/// arm; the verifier admits it. Before the slice the verifier refused it.
#[test]
fn a_loop_that_carries_a_value_of_another_kind_compares_through_a_kind_test() {
    let source = "fn f(n):\n    if n:\n        return 1\n    return \"x\"\n\
                  s = \"a\" + \"b\"\nn = 0\nwhile n < 2:\n    n = n + 1\n    if n > 1:\n        s = f(n)\n    else:\n        s = s + \"c\"\n\
                  ? s == \"ab\"\n";
    let ast = azro_parser::parse(source).expect("the source parses");
    let module = translate_module(&ast, "program", source).expect("the source translates");
    verify_module(&module).expect("the verifier admits the dynamic comparison");
    let tests = module
        .functions
        .iter()
        .flat_map(|function| &function.blocks)
        .flat_map(|block| &block.instrs)
        .filter(|instruction| matches!(instruction.op, azro_ir::Op::KindTest { .. }))
        .count();
    assert!(
        tests >= 2,
        "a string kind test of two comparisons: {module:?}"
    );
}

/// A parameter annotated `str` is admitted by the native entry (AZ-0140, the
/// contract of a built string across a function boundary, which closes the
/// decision (173) of the Director): the parameter is of type `str`, the
/// callee concatenates it, compares it, prints it, passes it on and returns
/// it, and the caller passes it a concatenation, a literal, the result of a
/// call that returns a string box on every exit, or its own `str` parameter.
/// Every program passes the verifier of the Typed IR.
#[test]
fn a_parameter_annotated_str_is_admitted_with_a_string_box_on_every_edge() {
    for source in [
        "fn f(x: str):\n    ? x + \"!\"\n? f(\"a\" + \"b\")\n",
        "fn f(x: str):\n    ? x == \"ab\"\n? f(\"a\" + \"b\")\n? f(\"x\")\n",
        "fn f(x: str):\n    ? x\n? f(\"a\" + \"b\")\n",
        "fn f(x: str):\n    return x\n? f(\"a\" + \"b\")\n? f(\"a\" + \"b\") == \"ab\"\n",
        "fn g():\n    return \"a\" + \"b\"\nfn f(x: str):\n    ? x\nfn k():\n    f(g())\n    return 1\n? k()\n",
        "fn f(x: str):\n    ? x\nfn m(x: str):\n    f(x)\n? m(\"a\" + \"b\")\n",
        "fn f(x: str):\n    if 1:\n        t = x\n    else:\n        t = \"y\"\n    ? t == \"a\"\n? f(\"a\" + \"b\")\n",
    ] {
        let module = translated(source);
        let callee = module
            .functions
            .iter()
            .find(|function| function.name.as_str() == "f")
            .expect("the callee");
        assert_eq!(callee.params[0].ty, Type::Str, "{source:?}");
    }
}

/// The same parameter receives a `dynamic` argument that is the result of a
/// call whose callee returns no string box on every exit: whether the callee
/// does is a fact of the module, which a pass over the function alone does not
/// hold. The translation refuses the call by name, at the position of the call
/// whose result is the box, through the pass over the module that runs once
/// every function is translated (the same refusal and its position are bound
/// in `unproven_string_box.rs`; before, the translation admitted the call and
/// the verifier refused it).
#[test]
fn a_dynamic_argument_a_str_parameter_that_is_a_call_result_is_refused_by_the_translation() {
    let source = "fn g(n):\n    if n:\n        return \"a\" + \"b\"\n    return [1]\n\
                  fn f(x: str):\n    return 0\n? f(g(1))\n";
    let ast = azro_parser::parse(source).expect("the source parses");
    let diagnostics = translate_module(&ast, "program", source).expect_err("refused by name");
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.starts_with(
                "argument 1 of `f`, a `dynamic` value for a parameter annotated `str`: \
                 defined by `call` at 7:5"
            ) && diagnostic
                .message
                .contains("which is not a string on every path of the function")),
        "{source:?}: {diagnostics:?}"
    );
}

/// A parameter annotated `str` stays outside two fragments: a `mem
/// explicit` function, where the translation refuses it by name (its
/// argument may be a built string, a managed object), and the verification,
/// where the function is refused with the annotation other than `int`.
#[test]
fn a_parameter_annotated_str_stays_refused_in_mem_explicit_and_in_the_verification() {
    let source = "fn f(x: str) mem explicit -> int:\n    return 1\n? f(\"a\")\n";
    let ast = azro_parser::parse(source).expect("the source parses");
    let diagnostics = translate_module(&ast, "program", source).expect_err("refused");
    assert!(
        diagnostics.iter().any(|diagnostic| diagnostic
            .message
            .contains("a parameter annotated `str` inside a `mem explicit` function")
            && diagnostic.message.contains("E-MEM-MANAGED")),
        "{diagnostics:?}"
    );

    let lines = azro_verify_pipeline::lines::Lines::new(source);
    let defs = ast.functions();
    let callees: Vec<(String, usize)> = defs
        .iter()
        .map(|function| (function.def.name.clone(), function.def.params.len()))
        .collect();
    let source = "fn f(x: str):\n    return 1\n";
    let ast = azro_parser::parse(source).expect("the source parses");
    let def = &ast.functions()[0];
    let params = azro_verify_pipeline::translate::check_signature(def.def, def.span)
        .expect("the signature check admits `str`");
    let Some(refusal) = azro_verify_pipeline::translate::translate_function(
        def.def, def.span, params, &callees, &lines,
    )
    .err() else {
        panic!("the verification refuses the parameter");
    };
    assert!(
        refusal.construct.contains("a parameter annotated `str`")
            && refusal.construct.contains("other than `int`"),
        "{}",
        refusal.construct
    );
}
