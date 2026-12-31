//! A contract clause written on the last line of a file that has no final
//! newline parses as it does with it (AZ-0181, the decision (535)): the lexer
//! emits a `Dedent` before `Eof` when a file ends inside a block, and the end
//! of a clause is the end of the line, of the file or of the block, as the end
//! of a `return` is. One clause is still written on one line: a token after
//! the clause on its line is refused at its position, with or without the
//! final newline.

use azro_ast::{BinOp, ContractKind, ExprKind, FnDef, Module, Span, StmtKind, VerifyProfile};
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

/// The function `index` of the file.
fn fn_def(module: &Module, index: usize) -> &FnDef {
    match &module.stmts[index].node {
        StmtKind::FnDef(function) => function,
        other => panic!("statement {index} is not a function: {other:?}"),
    }
}

/// The kinds of the clauses of the function, in their order.
fn kinds(function: &FnDef) -> Vec<ContractKind> {
    function
        .contracts
        .iter()
        .map(|clause| clause.kind)
        .collect()
}

/// The AST of a file that ends without its final newline, and the AST of the
/// same file with it.
fn with_and_without_its_final_newline(source: &str) -> (Module, Module) {
    let at_end = parse(source).unwrap_or_else(|error| panic!("{source:?}: {error}"));
    let on_a_line = parse(&format!("{source}\n"))
        .unwrap_or_else(|error| panic!("{source:?} with a final newline: {error}"));
    (at_end, on_a_line)
}

/// The last line of a file without its final newline is a clause of the body
/// of a function: the file has the AST of the file with its newline, in the
/// body of a function, after a block of the body, in a method (two blocks
/// end with the file) and in a function nested in another.
#[test]
fn a_clause_on_the_last_line_of_a_file_without_its_final_newline_parses_as_with_it() {
    for source in [
        // The clause after a statement of the body.
        "fn f(a)\n    ? a\n    requires a > 0",
        "fn f(a)\n    ? a\n    ensures a > 0",
        // A comment ends the last line.
        "fn f(a)\n    ? a\n    requires a > 0 # the value is positive",
        // The third kind of clause.
        "fn f()\n    pass\n    unsafe contract(\"text\")",
        // Two clauses: the second one ends the file.
        "fn f(a)\n    requires a > 0\n    ? a\n    ensures a > 0",
        // After a block of the body.
        "fn f(a)\n    if a\n        ? a\n    requires a > 0",
        // The expression of the clause continues on a line of its own, in its
        // parentheses.
        "fn f(a, b, c)\n    pass\n    requires between(\n        a, b, c)",
        // In a method: two blocks end with the file.
        "class Counter:\n    fn bump(self, by: int) -> int\n        self.count + by\n        ensures result >= by",
        // In a function nested in another.
        "fn outer()\n    fn inner(a)\n        ? a\n        requires a > 0",
    ] {
        let (at_end, on_a_line) = with_and_without_its_final_newline(source);
        assert_eq!(at_end, on_a_line, "{source:?}");
    }
}

/// The clause at the end of the file is carried with its kind, its span and
/// the span of its expression, at the offsets of the source.
#[test]
fn the_clause_at_the_end_of_the_file_is_carried_with_its_kind_and_its_spans() {
    for (clause, kind) in [
        ("requires a > 0", ContractKind::Requires),
        ("ensures a > 0", ContractKind::Ensures),
    ] {
        // The file carries its directive before the function.
        let source = format!("@verify all\nfn f(a)\n    ? a\n    {clause}");
        let module: Module = parse(&source).unwrap_or_else(|error| panic!("{source:?}: {error}"));
        let profiles = |module: &Module| {
            module
                .verify
                .as_ref()
                .map(|directive| directive.node.profiles.iter().map(|p| p.node).collect())
        };
        assert_eq!(profiles(&module), Some(vec![VerifyProfile::All]));
        let function = fn_def(&module, 0);
        assert_eq!(kinds(function), vec![kind]);
        let contract = &function.contracts[0];
        assert_eq!(contract.span, span_of(&source, clause));
        assert_eq!(contract.expr.span, span_of(&source, "a > 0"));
        assert!(matches!(
            &contract.expr.node,
            ExprKind::BinOp {
                left,
                op: BinOp::Gt,
                right
            }
                if left.node == ExprKind::Name("a".to_owned())
                    && right.node == ExprKind::Int(0)
        ));
        // The clauses are not statements of the body: the body holds the
        // print alone, which is the value of its last line.
        assert_eq!(function.body.len(), 1);
        let StmtKind::Return(Some(value)) = &function.body[0].node else {
            panic!("the statement of the body is the value of its last line");
        };
        assert!(matches!(
            &value.node,
            ExprKind::Call { callee, args, .. }
                if callee.node == ExprKind::Name("print".to_owned()) && args.len() == 1
        ));
    }
}

/// One clause is written on one line: a token after the clause on its line is
/// refused at its position by the same diagnostic, with or without the final
/// newline.
#[test]
fn a_token_after_the_clause_on_its_line_is_refused_with_or_without_the_final_newline() {
    const EXPECTED: &str = "expected the end of the clause: one clause is written on one line";
    for (line, column, got) in [
        ("    requires x > 0 ensures x < 1", 20, "Ident(\"ensures\")"),
        ("    requires x < 1 pass", 20, "Pass"),
        ("    unsafe contract(\"text\") pass", 29, "Pass"),
    ] {
        for source in [
            format!("fn f(x: int):\n    pass\n{line}"),
            format!("fn f(x: int):\n    pass\n{line}\n"),
        ] {
            assert_eq!(
                diagnostic(&source),
                format!("parse error: 3:{column}: {EXPECTED}, got {got}"),
                "{source:?}"
            );
        }
    }
}

/// The end of a `return` stays where it is: bare or with its list, at the end
/// of a file without its final newline, in the body of the function or in a
/// block of the body, and on the last line of a file that carries a clause.
#[test]
fn a_return_at_the_end_of_such_a_file_keeps_parsing() {
    for source in [
        "fn f(a, b)\n    return",
        "fn f(a, b)\n    return a, b",
        "fn f(a, b)\n    if a\n        return",
        "fn f(a, b)\n    if a\n        return a, b",
        "fn f(a, b)\n    requires a > 0\n    ? a\n    return a, b",
    ] {
        let (at_end, on_a_line) = with_and_without_its_final_newline(source);
        assert_eq!(at_end, on_a_line, "{source:?}");
    }

    // The file with a clause: the clause is carried, and the statement of the
    // body after the print is the tuple, from its first value to its last.
    let source = "fn f(a, b)\n    requires a > 0\n    ? a\n    return a, b";
    let module: Module = parse(source).unwrap_or_else(|error| panic!("{source:?}: {error}"));
    let function = fn_def(&module, 0);
    assert_eq!(kinds(function), vec![ContractKind::Requires]);
    assert_eq!(function.body.len(), 2);
    let StmtKind::Return(Some(value)) = &function.body[1].node else {
        panic!("the last statement of the body is a `return` with its list");
    };
    assert!(matches!(
        &value.node,
        ExprKind::Tuple(items) if items.len() == 2
    ));
    let list = span_of(source, "return a, b");
    assert_eq!(
        value.span,
        Span::new(list.start + "return ".len(), list.end)
    );
}
