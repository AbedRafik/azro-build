//! The scope of the optional verification of a file (card AZ-0097; the
//! activation follows D0023). A file is a verified file when it carries the
//! `@verify` directive or when at least one of its functions carries an
//! `unsafe contract(...)` clause; the verification then covers every function
//! of that file and no function of another file. A `requires` or `ensures`
//! clause does not activate a file: `Module::clause_without_directive`
//! reports the first one of a file that carries no directive (the error
//! E-VFY-DIRECTIVE of the commands). `mem explicit` never activates a file. A
//! clause written outside the body of a function is the parse error
//! E-VFY-CLAUSE.

use azro_ast::{
    BinOp, ContractKind, ExprKind, FnDef, Module, Span, UnaryOp, VerificationCause, VerifyProfile,
};
use azro_parser::parse;

/// The span of the first occurrence of `needle` in the source.
fn span_of(source: &str, needle: &str) -> Span {
    let start = source
        .find(needle)
        .unwrap_or_else(|| panic!("{needle:?} is not in the source"));
    Span::new(start, start + needle.len())
}

/// The names of the function definitions of the module, in source order.
fn names(module: &Module) -> Vec<&str> {
    module
        .functions()
        .iter()
        .map(|function| function.def.name.as_str())
        .collect()
}

/// The kinds of the clauses of a function.
fn kinds(function: &FnDef) -> Vec<ContractKind> {
    function
        .contracts
        .iter()
        .map(|clause| clause.kind)
        .collect()
}

/// The diagnostic of a source that must not parse, as the CLI prints it.
fn diagnostic(source: &str) -> String {
    match parse(source) {
        Ok(_) => panic!("{source:?} must not parse"),
        Err(error) => error.to_string(),
    }
}

#[test]
fn an_ordinary_file_is_not_verified() {
    let module =
        parse("fn double(x: int) -> int\n    x * 2\n\nfn main()\n    double(21)\n").unwrap();
    let verification = module.verification();
    assert!(!verification.is_verified);
    assert!(verification.profiles.is_empty());
    assert_eq!(verification.cause, None);
    assert_eq!(names(&module), ["double", "main"]);
}

const CLAMP: &str = "fn clamp(x: int, lo: int, hi: int) -> int\n    requires lo <= hi\n    ensures lo <= result and result <= hi\n    x\n\nfn identity(x: int) -> int\n    x\n\nfn main()\n    identity(clamp(5, 0, 10))\n";

#[test]
fn a_clause_does_not_verify_a_file_that_carries_no_directive() {
    let module = parse(CLAMP).unwrap();
    // D0023: the directive applies the verification to the entire file; a
    // clause alone does not.
    let verification = module.verification();
    assert!(!verification.is_verified);
    assert!(verification.profiles.is_empty());
    assert_eq!(verification.cause, None);
    // The file still parses, and its functions are still listed.
    assert_eq!(names(&module), ["clamp", "identity", "main"]);
}

#[test]
fn the_directive_verifies_the_file_and_puts_every_function_of_the_file_in_its_scope() {
    let source = format!("@verify contracts\n\n{CLAMP}");
    let module = parse(&source).unwrap();
    let verification = module.verification();
    assert!(verification.is_verified);
    assert_eq!(verification.profiles, [VerifyProfile::Contracts]);
    assert_eq!(
        verification.cause,
        Some(VerificationCause::Directive(span_of(
            &source,
            "@verify contracts"
        )))
    );
    // The two functions without a clause are in the scope too.
    assert_eq!(names(&module), ["clamp", "identity", "main"]);
    let functions = module.functions();
    assert_eq!(
        kinds(functions[0].def),
        [ContractKind::Requires, ContractKind::Ensures]
    );
    assert!(functions[1].def.contracts.is_empty());
    assert!(functions[2].def.contracts.is_empty());
    // With the directive, no clause is reported.
    assert_eq!(module.clause_without_directive(), None);
}

#[test]
fn the_first_clause_of_a_file_without_directive_is_reported_with_its_function_and_its_span() {
    let source = CLAMP;
    let module = parse(source).unwrap();
    let Some(VerificationCause::Contract {
        fn_name,
        fn_span,
        clause,
        clause_span,
    }) = module.clause_without_directive()
    else {
        panic!(
            "the clause of the function is reported: {:?}",
            module.verification()
        );
    };
    assert_eq!(fn_name, "clamp");
    assert_eq!(clause, ContractKind::Requires);
    assert_eq!(clause_span, span_of(source, "requires lo <= hi"));
    assert_eq!(fn_span.start, span_of(source, "fn clamp").start);
    assert!(fn_span.end > clause_span.end);
}

#[test]
fn the_query_reports_the_first_clause_in_source_order_whatever_function_carries_it() {
    // The clause of the second function of the file, an `ensures` alone.
    let source = "fn identity(x: int) -> int\n    x\n\nfn positive(x: int) -> int\n    ensures result > 0\n    x\n";
    let module = parse(source).unwrap();
    assert!(matches!(
        module.clause_without_directive(),
        Some(VerificationCause::Contract {
            ref fn_name,
            clause: ContractKind::Ensures,
            ..
        }) if fn_name == "positive"
    ));
    assert!(!module.verification().is_verified);

    // The first clause of the function, in source order.
    let source = "fn f(x: int) -> int\n    ensures result >= x\n    requires x >= 0\n    x\n";
    let module = parse(source).unwrap();
    assert!(matches!(
        module.clause_without_directive(),
        Some(VerificationCause::Contract {
            clause: ContractKind::Ensures,
            ..
        })
    ));

    // A method and a nested function carry the clause.
    let source = "class Counter:\n    fn bump(self, by: int) -> int\n        requires by >= 0\n        self.count + by\n";
    let module = parse(source).unwrap();
    assert!(matches!(
        module.clause_without_directive(),
        Some(VerificationCause::Contract {
            ref fn_name,
            clause: ContractKind::Requires,
            ..
        }) if fn_name == "bump"
    ));
    let source = "fn outer():\n    fn inner(x: int) -> int\n        ensures result >= x\n        x\n    inner(1)\n";
    let module = parse(source).unwrap();
    assert!(matches!(
        module.clause_without_directive(),
        Some(VerificationCause::Contract {
            ref fn_name,
            clause: ContractKind::Ensures,
            ..
        }) if fn_name == "inner"
    ));
}

#[test]
fn a_file_without_directive_and_without_clause_is_not_reported() {
    // An ordinary file.
    let module = parse("fn double(x: int) -> int\n    x * 2\n").unwrap();
    assert_eq!(module.clause_without_directive(), None);
    // An `unsafe contract` clause alone is not a `requires` or `ensures` clause.
    let module =
        parse("fn copy(n: int)\n    unsafe contract(\"the ranges do not overlap\")\n    pass\n")
            .unwrap();
    assert_eq!(module.clause_without_directive(), None);
    // `mem explicit` alone.
    let module = parse("fn own(x: int) mem explicit -> int\n    x\n").unwrap();
    assert_eq!(module.clause_without_directive(), None);
}

#[test]
fn an_unsafe_contract_clause_next_to_a_clause_does_not_hide_the_missing_directive() {
    // `unsafe contract` activates the file, but a `requires` or `ensures`
    // clause still requires the directive (D0023).
    let source = "fn copy(n: int)\n    unsafe contract(\"the ranges do not overlap\")\n    pass\n\nfn inc(x: int) -> int\n    ensures result == x + 1\n    x + 1\n";
    let module = parse(source).unwrap();
    assert!(module.verification().is_verified);
    assert!(matches!(
        module.clause_without_directive(),
        Some(VerificationCause::Contract {
            ref fn_name,
            clause: ContractKind::Ensures,
            ..
        }) if fn_name == "inc"
    ));
}

#[test]
fn a_module_parsed_on_its_own_is_not_verified_by_a_file_that_imports_it() {
    let importer = "@verify contracts\n\nfn double_checked(x: int) -> int\n    requires x >= 0\n    helper.double(x)\n";
    let module = parse(importer).unwrap();
    assert!(module.verification().is_verified);
    assert_eq!(names(&module), ["double_checked"]);

    // The imported file, parsed on its own, is an ordinary file: nothing of the
    // first file reaches it, and its function is not in the scope of the first.
    let imported = "fn double(x: int) -> int\n    x * 2\n";
    let module = parse(imported).unwrap();
    let verification = module.verification();
    assert!(!verification.is_verified);
    assert_eq!(verification.cause, None);
    assert_eq!(names(&module), ["double"]);
}

#[test]
fn the_directive_alone_verifies_the_file_with_the_profiles_of_the_directive() {
    let source = "@verify memory, contracts\n\nfn f(x: int) -> int\n    x\n";
    let module = parse(source).unwrap();
    let verification = module.verification();
    assert!(verification.is_verified);
    assert_eq!(
        verification.profiles,
        [VerifyProfile::Memory, VerifyProfile::Contracts]
    );
    assert_eq!(
        verification.cause,
        Some(VerificationCause::Directive(span_of(
            source,
            "@verify memory, contracts"
        )))
    );
    assert_eq!(names(&module), ["f"]);

    let module = parse("@verify all\nfn f(x: int) -> int\n    x\n").unwrap();
    assert_eq!(module.verification().profiles, [VerifyProfile::All]);

    // With a directive, the directive is the cause and its profiles are in
    // force, whatever clauses the functions carry.
    let source = "@verify bounds\nfn f(x: int) -> int\n    requires x >= 0\n    x\n";
    let module = parse(source).unwrap();
    let verification = module.verification();
    assert!(verification.is_verified);
    assert_eq!(verification.profiles, [VerifyProfile::Bounds]);
    assert_eq!(
        verification.cause,
        Some(VerificationCause::Directive(span_of(
            source,
            "@verify bounds"
        )))
    );
    assert_eq!(module.clause_without_directive(), None);
}

#[test]
fn mem_explicit_without_a_clause_does_not_verify_an_ordinary_file_and_keeps_its_modifier() {
    let source = "fn own(x: int) mem explicit -> int\n    x\n\nfn scoped(y: int) -> int\n    mem explicit:\n        y + 1\n\nmem explicit:\n    let global = 1\n";
    let module = parse(source).unwrap();
    let verification = module.verification();
    assert!(!verification.is_verified);
    assert_eq!(verification.cause, None);
    assert_eq!(names(&module), ["own", "scoped"]);
    let functions = module.functions();
    assert_eq!(
        functions[0].def.mem_explicit,
        Some(span_of(source, "mem explicit"))
    );
    assert!(functions[1].def.mem_explicit.is_none());
    // The block of the body of `scoped` and the block of the file.
    assert_eq!(module.mem_explicit_blocks.len(), 2);
}

#[test]
fn mem_explicit_with_a_clause_in_a_verified_file_is_in_the_scope_and_keeps_its_modifier() {
    let source = "@verify memory, contracts\n\nfn swap(a: int, b: int) mem explicit -> int\n    ensures result >= a\n    a + b\n\nfn plain(a: int) -> int\n    a\n";
    let module = parse(source).unwrap();
    let verification = module.verification();
    assert!(verification.is_verified);
    assert_eq!(
        verification.profiles,
        [VerifyProfile::Memory, VerifyProfile::Contracts]
    );
    assert_eq!(names(&module), ["swap", "plain"]);
    let functions = module.functions();
    let [swap, plain] = &functions[..] else {
        panic!("the file holds two functions");
    };
    assert_eq!(swap.def.mem_explicit, Some(span_of(source, "mem explicit")));
    assert_eq!(kinds(swap.def), [ContractKind::Ensures]);
    // The neighbour without a clause is in the scope and keeps automatic memory.
    assert!(plain.def.mem_explicit.is_none());
    assert!(plain.def.contracts.is_empty());
}

#[test]
fn ensures_false_is_carried_unchanged() {
    let source = "@verify contracts\n\nfn always(x: int) -> int\n    ensures false\n    x\n";
    let module = parse(source).unwrap();
    assert!(module.verification().is_verified);
    let function = &module.functions()[0];
    assert_eq!(kinds(function.def), [ContractKind::Ensures]);
    let clause = &function.def.contracts[0];
    // The pipeline judges the clause; the parser carries `false` as written.
    assert_eq!(clause.expr.node, ExprKind::Bool(false));
    assert_eq!(clause.expr.span, span_of(source, "false"));
    assert_eq!(clause.span, span_of(source, "ensures false"));
}

#[test]
fn a_clause_outside_a_function_is_a_parse_error() {
    for (source, at, clause) in [
        ("requires x > 0\n", "1:1", "requires"),
        ("fn f(x: int):\n    pass\nensures x > 0\n", "3:1", "ensures"),
        (
            "unsafe contract(\"the caller holds the lock\")\n",
            "1:1",
            "unsafe contract",
        ),
        ("mem explicit:\n    requires x > 0\n", "2:5", "requires"),
        ("class C:\n    requires x > 0\n", "2:5", "requires"),
        (
            "fn f(x: int):\n    if x > 0:\n        requires x > 0\n    pass\n",
            "3:9",
            "requires",
        ),
    ] {
        assert_eq!(
            diagnostic(source),
            format!(
                "parse error: {at}: E-VFY-CLAUSE: a contract clause is written on a line of the body of a function; this `{clause}` is outside every function"
            ),
            "{source:?}"
        );
    }
    // Outside a function the words stay names in the forms that are expressions.
    let module =
        parse("requires(1)\nrequires[0]\nrequires - 1\nensures.value\nunsafe.contract(1)\n")
            .unwrap();
    assert_eq!(module.stmts.len(), 5);
}

#[test]
fn a_clause_takes_any_expression_of_the_language() {
    let source = "fn f(x: int, items: list[int]):\n    requires (x > 0)\n    requires -x < 0\n    requires [x, 1] == items\n    ensures not (x < 0)\n    pass\n";
    let module = parse(source).unwrap();
    let function = &module.functions()[0];
    assert_eq!(
        kinds(function.def),
        [
            ContractKind::Requires,
            ContractKind::Requires,
            ContractKind::Requires,
            ContractKind::Ensures,
        ]
    );
    let expressions: Vec<&ExprKind> = function
        .def
        .contracts
        .iter()
        .map(|clause| &clause.expr.node)
        .collect();
    assert!(matches!(
        expressions[0],
        ExprKind::BinOp { op: BinOp::Gt, .. }
    ));
    assert!(matches!(
        expressions[1],
        ExprKind::BinOp {
            left,
            op: BinOp::Lt,
            ..
        } if matches!(&left.node, ExprKind::UnaryOp { op: UnaryOp::Neg, .. })
    ));
    assert!(matches!(
        expressions[2],
        ExprKind::BinOp {
            left,
            op: BinOp::Eq,
            ..
        } if matches!(&left.node, ExprKind::List(items) if items.len() == 2)
    ));
    assert!(matches!(
        expressions[3],
        ExprKind::UnaryOp {
            op: UnaryOp::Not,
            ..
        }
    ));
    assert_eq!(
        function.def.contracts[1].expr.span,
        span_of(source, "-x < 0")
    );
    assert_eq!(
        function.def.contracts[2].expr.span,
        span_of(source, "[x, 1] == items")
    );
    assert_eq!(function.def.body.len(), 1);
}

#[test]
fn an_unsafe_contract_alone_verifies_the_file_with_the_profile_all() {
    let source = "fn copy(dst: raw[u8], n: int)\n    unsafe contract(\"the ranges do not overlap\")\n    pass\n";
    let module = parse(source).unwrap();
    // D0023: `unsafe contract(...)` activates the file; without a directive
    // the profile in force is `all`.
    let verification = module.verification();
    assert!(verification.is_verified);
    assert_eq!(verification.profiles, [VerifyProfile::All]);
    assert_eq!(
        verification.cause,
        Some(VerificationCause::UnsafeContract {
            fn_name: "copy".to_owned(),
            fn_span: {
                let start = span_of(source, "fn copy").start;
                Span::new(start, source.trim_end().len())
            },
            clause_span: span_of(source, "unsafe contract(\"the ranges do not overlap\")"),
        })
    );
    assert_eq!(
        kinds(module.functions()[0].def),
        [ContractKind::UnsafeContract]
    );
    // The verification covers every function of the file.
    let source = format!("{source}\n\nfn size(n: int) -> int\n    n\n");
    let module = parse(&source).unwrap();
    assert!(module.verification().is_verified);
    assert_eq!(names(&module), ["copy", "size"]);
    assert_eq!(module.clause_without_directive(), None);
}

#[test]
fn the_directive_wins_over_an_unsafe_contract_clause() {
    let source = "@verify contracts\n\nfn copy(n: int)\n    unsafe contract(\"the ranges do not overlap\")\n    pass\n";
    let module = parse(source).unwrap();
    let verification = module.verification();
    assert!(verification.is_verified);
    // The directive keeps its list of profiles and is the cause.
    assert_eq!(verification.profiles, [VerifyProfile::Contracts]);
    assert_eq!(
        verification.cause,
        Some(VerificationCause::Directive(span_of(
            source,
            "@verify contracts"
        )))
    );
}

#[test]
fn methods_and_nested_functions_are_in_the_scope_and_an_unsafe_contract_of_any_of_them_activates_the_file()
 {
    let source = "class Counter:\n    fn bump(self, by: int) -> int\n        unsafe contract(\"the counter is locked\")\n        self.count + by\n\nfn outer():\n    fn inner(x: int) -> int\n        x\n    inner(1)\n";
    let module = parse(source).unwrap();
    assert!(module.verification().is_verified);
    assert_eq!(names(&module), ["bump", "outer", "inner"]);
    // The first function of the file that carries the clause, in source
    // order, is the cause.
    assert!(matches!(
        module.verification().cause,
        Some(VerificationCause::UnsafeContract {
            ref fn_name,
            ..
        }) if fn_name == "bump"
    ));

    // Only the nested function carries the clause: it activates the file, and
    // the method and the enclosing function are in the scope.
    let source = "class Counter:\n    fn bump(self, by: int) -> int\n        self.count + by\n\nfn outer():\n    fn inner(x: int) -> int\n        unsafe contract(\"the counter is locked\")\n        x\n    inner(1)\n";
    let module = parse(source).unwrap();
    assert!(module.verification().is_verified);
    assert_eq!(names(&module), ["bump", "outer", "inner"]);
    assert!(matches!(
        module.verification().cause,
        Some(VerificationCause::UnsafeContract {
            ref fn_name,
            ..
        }) if fn_name == "inner"
    ));

    // Clauses alone activate nothing.
    let source = "class Counter:\n    fn bump(self, by: int) -> int\n        requires by >= 0\n        self.count + by\n\nfn outer():\n    fn inner(x: int) -> int\n        ensures result >= x\n        x\n    inner(1)\n";
    let module = parse(source).unwrap();
    assert!(!module.verification().is_verified);
    assert_eq!(names(&module), ["bump", "outer", "inner"]);
}

#[test]
fn the_diagnostics_of_the_directive_are_kept() {
    let misplaced = diagnostic("let x = 1\n@verify all\n");
    assert!(
        misplaced
            .starts_with("parse error: 2:1: E-VFY-DIR: misplaced or repeated `@verify` directive"),
        "{misplaced}"
    );
    let repeated = diagnostic("@verify all\n@verify memory\n");
    assert!(
        repeated
            .starts_with("parse error: 2:1: E-VFY-DIR: misplaced or repeated `@verify` directive"),
        "{repeated}"
    );
    assert_eq!(
        diagnostic("@verify bogus\n"),
        "parse error: 1:9: expected a profile of `@verify`: `memory`, `init`, `bounds`, `int`, `contracts`, `unsafe` or `all`, got Ident(\"bogus\")"
    );
}
