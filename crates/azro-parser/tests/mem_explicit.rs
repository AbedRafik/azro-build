//! The modifier `mem explicit` (card AZ-0088, decision D-01): on a function
//! declaration and on a block. Both are carried in the AST with their
//! positions, and the names `mem` and `explicit` stay names elsewhere.

use azro_ast::{
    AssignTarget, BinOp, ExprKind, FnDef, MemExplicitBlock, Module, Span, Spanned, StmtKind,
    TypeExpr, UnaryOp,
};
use azro_parser::parse;

/// The diagnostic of a source that must not parse, as the CLI prints it.
fn diagnostic(source: &str) -> String {
    match parse(source) {
        Ok(_) => panic!("{source:?} must not parse"),
        Err(error) => error.to_string(),
    }
}

/// The span of the first occurrence of `needle` in the source.
fn span_of(source: &str, needle: &str) -> Span {
    let start = source
        .find(needle)
        .unwrap_or_else(|| panic!("{needle:?} is not in the source"));
    Span::new(start, start + needle.len())
}

/// The span of the last occurrence of `needle` in the source.
fn last_span_of(source: &str, needle: &str) -> Span {
    let start = source
        .rfind(needle)
        .unwrap_or_else(|| panic!("{needle:?} is not in the source"));
    Span::new(start, start + needle.len())
}

fn fn_def(module: &Module, index: usize) -> &FnDef {
    match &module.stmts[index].node {
        StmtKind::FnDef(function) => function,
        other => panic!("statement {index} is not a function: {other:?}"),
    }
}

#[test]
fn the_modifier_of_a_function_is_carried_with_its_span_before_or_after_the_return_type() {
    // After the return type.
    let source = "fn parse_fast(src: str) -> Node mem explicit:\n    Node(x)\n";
    let module = parse(source).unwrap();
    let function = fn_def(&module, 0);
    assert_eq!(function.name, "parse_fast");
    assert_eq!(function.mem_explicit, Some(span_of(source, "mem explicit")));
    assert_eq!(function.return_ty, Some(TypeExpr::Name("Node".to_string())));
    assert!(function.contracts.is_empty());
    assert_eq!(function.body.len(), 1);
    assert!(module.mem_explicit_blocks.is_empty());

    // Before the return type, for a plain function and for an asynchronous one.
    for source in [
        "fn give() mem explicit -> int:\n    return 1\n",
        "async fn give() mem explicit -> int:\n    return 1\n",
    ] {
        let module = parse(source).unwrap();
        let function = fn_def(&module, 0);
        assert_eq!(function.mem_explicit, Some(span_of(source, "mem explicit")));
        assert_eq!(function.return_ty, Some(TypeExpr::Name("int".to_string())));
        assert_eq!(function.body.len(), 1);
        assert_eq!(function.is_async, source.starts_with("async"));
    }

    // Without a return type, the modifier is the body's header.
    let source = "fn f() mem explicit\n    pass\n";
    let module = parse(source).unwrap();
    assert_eq!(
        fn_def(&module, 0).mem_explicit,
        Some(span_of(source, "mem explicit"))
    );
    assert_eq!(fn_def(&module, 0).body.len(), 1);

    // The default: a function without the modifier.
    for source in ["fn f() -> int:\n    return 1\n", "fn f():\n    pass\n"] {
        let module = parse(source).unwrap();
        assert_eq!(fn_def(&module, 0).mem_explicit, None, "{source:?}");
    }
}

#[test]
fn the_modifier_written_twice_is_an_error_at_the_second_one() {
    assert_eq!(
        diagnostic("fn f() mem explicit -> int mem explicit:\n    pass\n"),
        "parse error: 1:28: expected the body of the function (`mem explicit` is written once), got Ident(\"mem\")"
    );
    assert_eq!(
        diagnostic("fn f() mem explicit mem explicit:\n    pass\n"),
        "parse error: 1:21: expected the body of the function (`mem explicit` is written once), got Ident(\"mem\")"
    );
}

#[test]
fn a_block_under_the_explicit_policy_is_recorded_with_its_spans_and_keeps_its_statements() {
    // In the body of a function.
    let source = "fn load_all(paths: list[str]) -> int\n    let total = 0\n    mem explicit:\n        let buffer = allocate(1024)\n        total = read(buffer)\n    total\n";
    let module = parse(source).unwrap();
    let keyword = span_of(source, "mem explicit");
    let body = &fn_def(&module, 0).body;
    assert_eq!(module.mem_explicit_blocks.len(), 1);
    let block = &module.mem_explicit_blocks[0];
    assert_eq!(block.keyword, keyword);
    assert_eq!(block.span.start, keyword.start);
    // The block ends with its last statement; the span of a call ends with
    // the end of its line, as for every call of the language.
    assert_eq!(block.span.end, body[2].span.end);
    assert!(block.span.end >= span_of(source, "total = read(buffer)").end);
    // The statements of the block are in the list of the enclosing block, in
    // order, between the statements that surround the construct.
    assert_eq!(body.len(), 4);
    assert_eq!(body[0].span, span_of(source, "let total = 0"));
    assert_eq!(
        body[1].span.start,
        span_of(source, "let buffer = allocate(1024)").start
    );
    assert_eq!(
        body[2].span.start,
        span_of(source, "total = read(buffer)").start
    );
    assert!(matches!(
        &body[2].node,
        StmtKind::Assign {
            target: AssignTarget::Name(name),
            ..
        } if name == "total"
    ));
    let total = source.rfind("total").unwrap();
    assert_eq!(body[3].span, Span::new(total, total + "total".len()));

    // At the top level of a file, without the optional colon.
    let source = "let x = 1\nmem explicit\n    x = x + 1\n? x\n";
    let module = parse(source).unwrap();
    let keyword = span_of(source, "mem explicit");
    assert_eq!(module.mem_explicit_blocks.len(), 1);
    assert_eq!(module.mem_explicit_blocks[0].keyword, keyword);
    assert_eq!(
        module.mem_explicit_blocks[0].span,
        Span::new(keyword.start, span_of(source, "x = x + 1").end)
    );
    assert_eq!(module.stmts.len(), 3);
    assert_eq!(module.stmts[1].span, span_of(source, "x = x + 1"));
    assert!(module.verify.is_none());

    // One block inside another: both are recorded, the inner one after the outer one.
    let source = "mem explicit:\n    pass\n    mem explicit:\n        pass\n    pass\n";
    let module = parse(source).unwrap();
    let outer = span_of(source, "mem explicit");
    let inner = last_span_of(source, "mem explicit");
    let last = last_span_of(source, "pass");
    assert_eq!(
        module.mem_explicit_blocks,
        vec![
            MemExplicitBlock {
                keyword: outer,
                span: Span::new(outer.start, last.end),
            },
            MemExplicitBlock {
                keyword: inner,
                span: Span::new(inner.start, span_of(source, "        pass").end),
            },
        ]
    );
    assert_eq!(module.stmts.len(), 3);
    assert!(matches!(module.stmts[1].node, StmtKind::Pass));

    // In the body of a control structure, where the statements are not spliced
    // into the list of the file.
    let source = "if ready:\n    mem explicit:\n        x = 1\n";
    let module = parse(source).unwrap();
    assert_eq!(module.mem_explicit_blocks.len(), 1);
    assert_eq!(
        module.mem_explicit_blocks[0].keyword,
        span_of(source, "mem explicit")
    );
    assert_eq!(module.stmts.len(), 1);
}

#[test]
fn two_names_without_an_indented_block_are_two_statements() {
    // `mem explicit` is the construct only when its indented block follows.
    let module = parse("mem explicit\n? 1\n").unwrap();
    assert!(module.mem_explicit_blocks.is_empty());
    assert_eq!(module.stmts.len(), 3);
    let name = |word: &str| ExprKind::Name(word.to_string());
    assert!(matches!(
        &module.stmts[..2],
        [Spanned { node: StmtKind::Expr(first), .. }, Spanned { node: StmtKind::Expr(second), .. }]
            if first.node == name("mem") && second.node == name("explicit")
    ));
    assert!(matches!(module.stmts[2].node, StmtKind::Expr(_)));

    let module = parse("mem explicit(x)\n").unwrap();
    assert!(module.mem_explicit_blocks.is_empty());
    assert_eq!(module.stmts.len(), 2);
    assert!(matches!(
        &module.stmts[..],
        [
            Spanned { node: StmtKind::Expr(first), .. },
            Spanned { node: StmtKind::Expr(second), .. },
        ] if first.node == name("mem")
            && matches!(&second.node, ExprKind::Call { callee, .. } if callee.node == name("explicit"))
    ));

    // Blank lines may separate the header from its block.
    let source = "mem explicit:\n\n    pass\n";
    let module = parse(source).unwrap();
    assert_eq!(module.mem_explicit_blocks.len(), 1);
    assert_eq!(
        module.mem_explicit_blocks[0].keyword,
        span_of(source, "mem explicit")
    );
    assert_eq!(module.stmts.len(), 1);
}

#[test]
fn the_names_mem_and_explicit_stay_names_outside_the_construct() {
    let source = "let mem = 1\nlet explicit = 2\nmem = explicit\nmem(explicit)\nmem.explicit(explicit)\nlet x = mem + explicit\n";
    let module = parse(source).unwrap();
    assert!(module.mem_explicit_blocks.is_empty());
    assert_eq!(module.stmts.len(), 6);
    let kind = |index: usize| &module.stmts[index].node;
    let name = |word: &str| ExprKind::Name(word.to_string());
    assert!(matches!(kind(0), StmtKind::Let { name, .. } if name == "mem"));
    assert!(matches!(kind(1), StmtKind::Let { name, .. } if name == "explicit"));
    assert!(matches!(
        kind(2),
        StmtKind::Assign { target: AssignTarget::Name(target), value }
            if target == "mem" && value.node == name("explicit")
    ));
    let expr = |index: usize| match kind(index) {
        StmtKind::Expr(value) => &value.node,
        other => panic!("statement {index} is not an expression: {other:?}"),
    };
    let call = |index: usize| match expr(index) {
        ExprKind::Call {
            callee,
            args,
            kwargs,
        } => (&callee.node, args, kwargs),
        other => panic!("statement {index} is not a call: {other:?}"),
    };
    let (callee, args, kwargs) = call(3);
    assert_eq!(callee, &name("mem"));
    assert_eq!(args.len(), 1);
    assert_eq!(args[0].node, name("explicit"));
    assert!(kwargs.is_empty());
    let (callee, args, _) = call(4);
    assert!(matches!(
        callee,
        ExprKind::Attr { object, field }
            if object.node == name("mem") && field == "explicit"
    ));
    assert_eq!(args.len(), 1);
    assert_eq!(args[0].node, name("explicit"));
    assert!(matches!(kind(5), StmtKind::Let { .. }));

    // A parameter, a return type and a function name.
    let module = parse("fn mem(explicit: int) -> mem:\n    pass\n").unwrap();
    let function = fn_def(&module, 0);
    assert_eq!(function.name, "mem");
    assert_eq!(function.params[0].name, "explicit");
    assert_eq!(function.return_ty, Some(TypeExpr::Name("mem".to_string())));
    assert_eq!(function.mem_explicit, None);
    assert!(module.mem_explicit_blocks.is_empty());
    // After a value on the same line, the two words are not the construct.
    match parse("let x = mem explicit\n") {
        Ok(module) => assert!(module.mem_explicit_blocks.is_empty()),
        Err(error) => panic!("two names are not an error: {error}"),
    }
}

// ----- the surface forms of the explicit domain (AZ-0145, slice 1) -----

/// The body of the first program and of M1 as the plan writes them, in a
/// function under the modifier: the four forms parse, with the shapes and
/// the spans the AST fixes for them.
#[test]
fn the_forms_of_the_explicit_domain_parse_inside_a_function() {
    let source = "fn probe() mem explicit -> int:\n    own o = alloc int(21)\n    let r = &o\n    let d = *o\n    let t = *r\n    return d + t\n";
    let module = parse(source).unwrap();
    let function = fn_def(&module, 0);
    assert_eq!(function.body.len(), 5);

    // `own o = alloc int(21)`.
    match &function.body[0].node {
        StmtKind::OwnAlloc {
            name,
            ty,
            value,
            align,
        } => {
            assert_eq!(name, "o");
            assert_eq!(ty, &TypeExpr::Name("int".to_string()));
            assert_eq!(value.node, ExprKind::Int(21));
            assert_eq!(*align, None);
        }
        other => panic!("the first statement is {other:?}"),
    }
    assert_eq!(
        function.body[0].span,
        Span::new(
            source.find("own").unwrap(),
            source.find("int(21)").unwrap() + 7
        )
    );

    // `let r = &o`: the shared borrow of the place `o`.
    match &function.body[1].node {
        StmtKind::Let { name, ty, value } => {
            assert_eq!(name, "r");
            assert!(ty.is_none());
            assert!(
                matches!(&value.node, ExprKind::Borrow { place } if place.node == ExprKind::Name("o".to_string())),
                "{:?}",
                value.node
            );
            assert_eq!(value.span, span_of(source, "&o"));
        }
        other => panic!("the second statement is {other:?}"),
    }

    // `let d = *o` and `let t = *r`: a read through the owner and through
    // the reference.
    for (index, name, operand) in [(2, "d", "*o"), (3, "t", "*r")] {
        match &function.body[index].node {
            StmtKind::Let {
                name: bound, value, ..
            } => {
                assert_eq!(bound, name);
                assert!(
                    matches!(&value.node, ExprKind::Deref(inner) if matches!(&inner.node, ExprKind::Name(_)))
                );
                assert_eq!(value.span, span_of(source, operand));
            }
            other => panic!("statement {index} is {other:?}"),
        }
    }

    // M1: an owner declared alone, then initialized by an assignment.
    let source = "fn m1(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    let r = &a\n    own o\n    if c != 0\n        o = alloc int(7)\n        r = &o\n    let t = *r\n    return t\n";
    let module = parse(source).unwrap();
    let function = fn_def(&module, 0);
    match &function.body[2].node {
        StmtKind::OwnDecl { name, ty } => {
            assert_eq!(name, "o");
            assert_eq!(*ty, None);
        }
        other => panic!("the third statement is {other:?}"),
    }
    assert_eq!(function.body[2].span, span_of(source, "own o"));
    let StmtKind::If { then_body, .. } = &function.body[3].node else {
        panic!("the fourth statement is an if");
    };
    match &then_body[0].node {
        StmtKind::Assign { target, value } => {
            assert_eq!(target, &AssignTarget::Name("o".to_string()));
            assert!(
                matches!(
                    &value.node,
                    ExprKind::Alloc { ty, value: init, align: None }
                        if *ty == TypeExpr::Name("int".to_string()) && init.node == ExprKind::Int(7)
                ),
                "{:?}",
                value.node
            );
            assert_eq!(value.span, span_of(source, "alloc int(7)"));
        }
        other => panic!("the first statement of the arm is {other:?}"),
    }
}

/// `align A` is parsed into the allocation; a written element type on an
/// owner must be the one of its allocation; `own` stays a name elsewhere.
#[test]
fn the_alignment_and_the_annotation_of_an_owner_parse() {
    let source = "fn f() mem explicit:\n    own o: int = alloc int(1) align 16\n    own p: float\n    own = 1\n";
    let module = parse(source).unwrap();
    let function = fn_def(&module, 0);
    match &function.body[0].node {
        StmtKind::OwnAlloc {
            name, ty, align, ..
        } => {
            assert_eq!(name, "o");
            assert_eq!(ty, &TypeExpr::Name("int".to_string()));
            assert_eq!(*align, Some(16));
        }
        other => panic!("{other:?}"),
    }
    assert_eq!(
        function.body[0].span,
        Span::new(
            source.find("own").unwrap(),
            source.find("align 16").unwrap() + 8
        )
    );
    match &function.body[1].node {
        StmtKind::OwnDecl { name, ty } => {
            assert_eq!(name, "p");
            assert_eq!(ty, &Some(TypeExpr::Name("float".to_string())));
        }
        other => panic!("{other:?}"),
    }
    // `own` alone is a local of that name: the assignment stays one.
    assert!(matches!(
        &function.body[2].node,
        StmtKind::Assign {
            target: AssignTarget::Name(name),
            ..
        } if name == "own"
    ));
}

/// The forms outside a `mem explicit` function parse as well: the parser is
/// not told the policy, the translation refuses them by name.
#[test]
fn the_forms_parse_outside_the_modifier_too() {
    let module = parse("fn f():\n    own o = alloc int(1)\n    ? *o\n").unwrap();
    assert_eq!(fn_def(&module, 0).mem_explicit, None);
    assert!(matches!(
        fn_def(&module, 0).body[0].node,
        StmtKind::OwnAlloc { .. }
    ));
}

/// What is refused at the parse: an owner initialized by anything but an
/// allocation, an annotation that disagrees with the allocation, the
/// exclusive borrow, an alignment that is not a positive integer literal.
#[test]
fn the_malformed_forms_are_refused_at_their_position() {
    assert!(diagnostic("fn f():\n    own o = 5\n").contains("`alloc T(o)`"));
    assert!(diagnostic("fn f():\n    own o: float = alloc int(1)\n").contains("`int`"));
    assert!(diagnostic("fn f():\n    let r = &mut o\n").contains("`&mut`"));
    assert!(
        diagnostic("fn f():\n    own o = alloc int(1) align 0\n")
            .contains("an alignment between 1 and 4294967295, got 0")
    );
    assert!(diagnostic("fn f():\n    own o = alloc int(1) align x\n").contains("integer literal"));
    assert!(
        diagnostic("fn f():\n    own o = alloc int(1) align 4294967296\n").contains("4294967295")
    );
}

/// The operators the forms borrow stay what they were: `*` binary, `**` the
/// power, `&` the bit-and, a call of a function named `alloc`. `? e` is
/// `print(e)`: the printed value is the one argument of the call.
#[test]
fn the_operators_the_forms_borrow_keep_their_meaning() {
    let module = parse(
        "fn f(a, b):\n    ? a * b\n    ? a ** b\n    ? a & b\n    ? alloc(a)\n    ? -a * b\n",
    )
    .unwrap();
    let function = fn_def(&module, 0);
    // The last statement is the implicit return of the print.
    let printed = |index: usize| -> &azro_ast::Expr {
        let expr = match &function.body[index].node {
            StmtKind::Expr(expr) => expr,
            StmtKind::Return(Some(expr)) => expr,
            other => panic!("statement {index} is {other:?}"),
        };
        let ExprKind::Call { callee, args, .. } = &expr.node else {
            panic!("statement {index} is the print of one value");
        };
        assert_eq!(callee.node, ExprKind::Name("print".to_string()));
        &args[0]
    };
    for (index, op) in [(0, BinOp::Mul), (1, BinOp::Pow), (2, BinOp::BitAnd)] {
        assert!(
            matches!(&printed(index).node, ExprKind::BinOp { op: written, .. } if *written == op),
            "statement {index}"
        );
    }
    assert!(
        matches!(&printed(3).node, ExprKind::Call { callee, .. } if callee.node == ExprKind::Name("alloc".to_string()))
    );
    // `-a * b` is `(-a) * b`: the unary minus binds tighter than `*`.
    assert!(
        matches!(&printed(4).node, ExprKind::BinOp { op: BinOp::Mul, left, .. } if matches!(&left.node, ExprKind::UnaryOp { op: UnaryOp::Neg, .. }))
    );
}

/// The borrow takes the operand a unary operator takes: `&a.b`, `&a[0]`,
/// `&*r` borrow the place; `&a + b` is `(&a) + b`; `*r + 1` is `(*r) + 1`.
#[test]
fn the_borrow_and_the_dereference_bind_like_a_unary_operator() {
    let source = "fn f(a, r):\n    let x = &*r\n    let y = *r + 1\n    let z = &a + 1\n";
    let module = parse(source).unwrap();
    let function = fn_def(&module, 0);
    match &function.body[0].node {
        StmtKind::Let { value, .. } => {
            assert!(
                matches!(&value.node, ExprKind::Borrow { place } if matches!(&place.node, ExprKind::Deref(_)))
            );
            assert_eq!(value.span, span_of(source, "&*r"));
        }
        other => panic!("{other:?}"),
    }
    for (index, text) in [(1, "*r + 1"), (2, "&a + 1")] {
        match &function.body[index].node {
            StmtKind::Let { value, .. } => {
                assert!(
                    matches!(&value.node, ExprKind::BinOp { op: BinOp::Add, .. }),
                    "{text}"
                );
                assert_eq!(value.span, span_of(source, text));
            }
            other => panic!("{other:?}"),
        }
    }
}
