//! The contract clauses of a function (card AZ-0088, decision D-03):
//! `requires`, `ensures` and `unsafe contract`, written one per line in the
//! body of the function and carried in the AST with their expressions. The
//! words stay names in the forms that are expressions.

use azro_ast::{BinOp, ContractKind, ExprKind, FnDef, Module, Span, StmtKind};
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

fn fn_def(module: &Module, index: usize) -> &FnDef {
    match &module.stmts[index].node {
        StmtKind::FnDef(function) => function,
        other => panic!("statement {index} is not a function: {other:?}"),
    }
}

fn kinds(function: &FnDef) -> Vec<ContractKind> {
    function
        .contracts
        .iter()
        .map(|clause| clause.kind)
        .collect()
}

fn name(word: &str) -> ExprKind {
    ExprKind::Name(word.to_string())
}

#[test]
fn the_clauses_are_carried_with_their_expressions_and_their_spans() {
    let source = "@verify memory, contracts\n\nfn clamp(x: int, lo: int, hi: int) -> int\n    requires lo <= hi\n    ensures lo <= result and result <= hi\n    x\n";
    let module = parse(source).unwrap();
    let function = fn_def(&module, 0);
    assert_eq!(
        kinds(function),
        vec![ContractKind::Requires, ContractKind::Ensures]
    );

    let requires = &function.contracts[0];
    assert_eq!(requires.span, span_of(source, "requires lo <= hi"));
    assert_eq!(requires.expr.span, span_of(source, "lo <= hi"));
    assert!(matches!(
        &requires.expr.node,
        ExprKind::BinOp {
            left,
            op: BinOp::Le,
            right
        } if left.node == name("lo") && right.node == name("hi")
    ));

    let ensures = &function.contracts[1];
    assert_eq!(
        ensures.span,
        span_of(source, "ensures lo <= result and result <= hi")
    );
    assert_eq!(
        ensures.expr.span,
        span_of(source, "lo <= result and result <= hi")
    );
    assert!(matches!(
        &ensures.expr.node,
        ExprKind::BinOp {
            left,
            op: BinOp::And,
            right
        } if matches!((&left.node, &right.node),
            (ExprKind::BinOp { op: BinOp::Le, right, .. }, ExprKind::BinOp { op: BinOp::Le, left, .. })
                if right.node == name("result") && left.node == name("result"))
    ));

    // The clauses are not statements of the body: the body holds the value.
    assert_eq!(function.body.len(), 1);
    assert!(matches!(function.body[0].node, StmtKind::Return(Some(_))));
    // The statement of the body is the value of the last line.
    let value = source.len() - 2;
    assert_eq!(function.body[0].span, Span::new(value, value + 1));
}

#[test]
fn the_unsafe_contract_is_carried_as_the_call_contract() {
    let text = "dst and src hold n writable and readable bytes, and their ranges do not overlap";
    let source = format!(
        "fn copy_raw(dst: raw[u8], src: raw[u8], n: int)\n    unsafe contract(\"{text}\")\n    pass\n"
    );
    let module = parse(&source).unwrap();
    let function = fn_def(&module, 0);
    assert_eq!(kinds(function), vec![ContractKind::UnsafeContract]);
    let clause = &function.contracts[0];
    assert_eq!(
        clause.span,
        span_of(&source, &format!("unsafe contract(\"{text}\")"))
    );
    // The expression is the call `contract(...)`, without the word `unsafe`.
    assert_eq!(
        clause.expr.span,
        span_of(&source, &format!("contract(\"{text}\")"))
    );
    let ExprKind::Call {
        callee,
        args,
        kwargs,
    } = &clause.expr.node
    else {
        panic!("the expression of `unsafe contract` is a call");
    };
    assert_eq!(callee.node, name("contract"));
    assert_eq!(callee.span, span_of(&source, "contract"));
    assert_eq!(args.len(), 1);
    assert_eq!(args[0].node, ExprKind::Str(text.to_string()));
    assert!(kwargs.is_empty());
    assert_eq!(function.body.len(), 1);
    assert!(matches!(function.body[0].node, StmtKind::Pass));
}

#[test]
fn the_clauses_come_in_any_order_and_number_with_the_modifier_and_in_a_method() {
    let source = "async fn f(a: int) mem explicit -> int:\n    requires a > 0\n    unsafe contract(\"the caller holds the lock\")\n    ensures result > a\n    a + 1\n";
    let module = parse(source).unwrap();
    let function = fn_def(&module, 0);
    assert_eq!(
        kinds(function),
        vec![
            ContractKind::Requires,
            ContractKind::UnsafeContract,
            ContractKind::Ensures
        ]
    );
    assert!(function.mem_explicit.is_some());
    assert_eq!(
        function.contracts[0].span,
        span_of(source, "requires a > 0")
    );
    assert_eq!(
        function.contracts[1].span,
        span_of(source, "unsafe contract(\"the caller holds the lock\")")
    );
    assert_eq!(
        function.contracts[2].span,
        span_of(source, "ensures result > a")
    );
    assert_eq!(function.body.len(), 1);
    assert_eq!(function.body[0].span, span_of(source, "a + 1"));

    // A method of a class carries its clauses too.
    let source = "class Counter:\n    fn bump(self, by: int) -> int\n        requires by >= 0\n        ensures result >= by\n        self.count + by\n";
    let module = parse(source).unwrap();
    let StmtKind::ClassDef(class) = &module.stmts[0].node else {
        panic!("expected the class");
    };
    let StmtKind::FnDef(method) = &class.body[0].node else {
        panic!("expected the method");
    };
    assert_eq!(
        kinds(method),
        vec![ContractKind::Requires, ContractKind::Ensures]
    );
    assert_eq!(
        method.contracts[0].span,
        span_of(source, "requires by >= 0")
    );
    assert_eq!(
        method.contracts[1].expr.span,
        span_of(source, "result >= by")
    );
    assert_eq!(method.body.len(), 1);
}

#[test]
fn a_clause_holds_any_boolean_expression_up_to_the_end_of_its_line() {
    let source = "fn f(items: list[int], n: int)\n    requires len(items) >= n and n >= 0\n    requires max(items) < limit\n    pass\n";
    let module = parse(source).unwrap();
    let function = fn_def(&module, 0);
    assert_eq!(
        kinds(function),
        vec![ContractKind::Requires, ContractKind::Requires]
    );
    assert_eq!(
        function.contracts[0].expr.span,
        span_of(source, "len(items) >= n and n >= 0")
    );
    assert_eq!(
        function.contracts[1].expr.span,
        span_of(source, "max(items) < limit")
    );
    // The expression may continue on the next line inside its own parentheses.
    let source =
        "fn f(a: int, b: int, c: int)\n    requires between(\n        a, b, c)\n    pass\n";
    let module = parse(source).unwrap();
    let function = fn_def(&module, 0);
    assert_eq!(kinds(function), vec![ContractKind::Requires]);
    let ExprKind::Call { callee, args, .. } = &function.contracts[0].expr.node else {
        panic!("the clause holds the call");
    };
    assert_eq!(callee.node, name("between"));
    assert_eq!(args.len(), 3);
    assert_eq!(
        function.contracts[0].expr.span.start,
        span_of(source, "between(").start
    );
    assert_eq!(function.body.len(), 1);
}

#[test]
fn the_words_of_the_clauses_stay_names_in_the_forms_that_are_expressions() {
    // Card AZ-0097 lifts the restriction of card AZ-0088: in the body of a
    // function a clause takes any expression of the language, so
    // `requires(ensures)`, `requires - 1` and `requires[0]` are now clauses
    // whose expression is in parentheses, a negation and a list
    // (`verification_scope.rs` tests the rule). The attribute, the calls on
    // `unsafe` and `contract` and the `return` stay expressions.
    let source = "fn f(requires, ensures, unsafe, contract):\n    requires(ensures)\n    requires - 1\n    requires[0]\n    ensures.value\n    unsafe.contract(\"text\")\n    unsafe(requires)\n    contract(ensures)\n    return requires\n";
    let module = parse(source).unwrap();
    let function = fn_def(&module, 0);
    assert_eq!(
        kinds(function),
        vec![
            ContractKind::Requires,
            ContractKind::Requires,
            ContractKind::Requires
        ]
    );
    // A parenthesized expression is carried without its parentheses.
    assert_eq!(function.contracts[0].expr.node, name("ensures"));
    let parenthesized = span_of(source, "(ensures)");
    assert_eq!(
        function.contracts[0].expr.span,
        Span::new(parenthesized.start + 1, parenthesized.end - 1)
    );
    assert_eq!(function.contracts[1].expr.span, span_of(source, "- 1"));
    assert!(matches!(
        &function.contracts[1].expr.node,
        ExprKind::UnaryOp {
            op: azro_ast::UnaryOp::Neg,
            operand
        } if operand.node == ExprKind::Int(1)
    ));
    // The span of a list literal ends at the token that follows `]`, the line
    // ending here (the parser computed it so before this card).
    let list = span_of(source, "[0]");
    assert_eq!(function.contracts[2].expr.span.start, list.start);
    assert!(function.contracts[2].expr.span.end >= list.end);
    assert!(matches!(
        &function.contracts[2].expr.node,
        ExprKind::List(items) if items.len() == 1 && items[0].node == ExprKind::Int(0)
    ));
    assert_eq!(function.body.len(), 5);
    let body = |index: usize| &function.body[index].node;
    // The expression of the statement `index` of the body.
    let expr = |index: usize| match body(index) {
        StmtKind::Expr(value) => &value.node,
        other => panic!("statement {index} is not an expression: {other:?}"),
    };
    let call = |index: usize, callee: &ExprKind, args: &[&ExprKind]| {
        let ExprKind::Call {
            callee: found,
            args: found_args,
            kwargs,
        } = expr(index)
        else {
            panic!("statement {index} is not a call: {:?}", expr(index));
        };
        assert_eq!(found.node, *callee, "callee of statement {index}");
        assert_eq!(
            found_args.len(),
            args.len(),
            "arguments of statement {index}"
        );
        for (found, expected) in found_args.iter().zip(args) {
            assert_eq!(found.node, **expected, "argument of statement {index}");
        }
        assert!(kwargs.is_empty(), "keyword arguments of statement {index}");
    };
    assert!(matches!(
        expr(0),
        ExprKind::Attr { object, field }
            if object.node == name("ensures") && field == "value"
    ));
    assert!(matches!(
        expr(1),
        ExprKind::Call { callee, args, .. }
            if matches!(&callee.node, ExprKind::Attr { object, field }
                if object.node == name("unsafe") && field == "contract")
                && args.len() == 1
                && args[0].node == ExprKind::Str("text".to_string())
    ));
    call(2, &name("unsafe"), &[&name("requires")]);
    call(3, &name("contract"), &[&name("ensures")]);
    assert!(matches!(
        body(4),
        StmtKind::Return(Some(value)) if value.node == name("requires")
    ));

    // The two words of `unsafe contract` on two lines are two names.
    let module = parse("fn f():\n    unsafe\n    contract(\"text\")\n    pass\n").unwrap();
    let function = fn_def(&module, 0);
    assert!(function.contracts.is_empty());
    assert_eq!(function.body.len(), 3);

    // A nested block of the body is not the place of the clauses.
    let module =
        parse("fn f():\n    if true:\n        requires\n        ensures\n    pass\n").unwrap();
    let function = fn_def(&module, 0);
    assert!(function.contracts.is_empty());
    assert_eq!(function.body.len(), 2);

    // At the top level of a file the words are names.
    let source = "let requires = 1\nlet ensures = 2\nlet unsafe = 3\nlet contract = 4\nrequires + ensures + unsafe + contract\nfn requires(ensures):\n    ensures\n";
    let module = parse(source).unwrap();
    assert_eq!(module.stmts.len(), 6);
    assert_eq!(fn_def(&module, 5).name, "requires");
    assert!(fn_def(&module, 5).contracts.is_empty());
}

#[test]
fn a_clause_that_does_not_end_its_line_is_an_error_at_the_next_token() {
    let expected = "expected the end of the clause: one clause is written on one line";
    for (source, at, got) in [
        (
            "fn f(x: int):\n    requires x > 0 ensures x < 1\n    pass\n",
            "2:20",
            "Ident(\"ensures\")",
        ),
        (
            "fn f(x: int):\n    ensures x > 0\n    requires x < 1 pass\n",
            "3:20",
            "Pass",
        ),
        (
            "fn f():\n    unsafe contract(\"text\") pass\n    pass\n",
            "2:29",
            "Pass",
        ),
    ] {
        assert_eq!(
            diagnostic(source),
            format!("parse error: {at}: {expected}, got {got}"),
            "{source:?}"
        );
    }
}

#[test]
fn an_unsafe_contract_needs_its_parentheses() {
    assert_eq!(
        diagnostic("fn f():\n    unsafe contract(\"text\"\n    pass\n"),
        "parse error: 3:5: expected `)`, got Pass"
    );
    // Without the parentheses, the two words and the string are three
    // statements of the body, as before the construct.
    let module = parse("fn f():\n    unsafe contract \"text\"\n    pass\n").unwrap();
    let function = fn_def(&module, 0);
    assert!(function.contracts.is_empty());
    assert_eq!(function.body.len(), 4);
    let statements: Vec<&StmtKind> = function.body[..3].iter().map(|stmt| &stmt.node).collect();
    assert!(matches!(
        &statements[..],
        [
            StmtKind::Expr(first),
            StmtKind::Expr(second),
            StmtKind::Expr(third),
        ] if first.node == name("unsafe")
            && second.node == name("contract")
            && third.node == ExprKind::Str("text".to_string())
    ));
}

#[test]
fn a_function_whose_body_has_only_clauses_is_an_error() {
    let expected = "expected a statement of the body of the function (`pass` for an empty body)";
    assert_eq!(
        diagnostic("fn f(x: int) -> int\n    requires x > 0\n"),
        format!("parse error: 3:1: {expected}, got Eof")
    );
    assert_eq!(
        diagnostic("fn f(x: int):\n    requires x > 0\n    ensures x > 1\n"),
        format!("parse error: 4:1: {expected}, got Eof")
    );
    // The same function with a statement of the body is admitted.
    let module = parse("fn f(x: int):\n    requires x > 0\n    ensures x > 1\n    pass\n").unwrap();
    assert_eq!(
        kinds(fn_def(&module, 0)),
        vec![ContractKind::Requires, ContractKind::Ensures]
    );
}
