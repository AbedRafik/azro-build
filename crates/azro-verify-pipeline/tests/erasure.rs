//! The erasure of the proof evidence at the native entry (decisions D0019,
//! D0022 and D0023): a verified file the gate admits is translated as its
//! ordinary twin, a verified file the gate refuses is not translated, a file
//! activated by `unsafe contract` alone is erased the same way, an ordinary
//! file is translated as before, and the positions of the functions stay
//! those of the file. Every test runs without LLVM: [`translate_module`]
//! ends at the Typed IR.

use std::path::Path;

use azro_analysis::Edition;
use azro_ast::Module;
use azro_ir::{SourceLoc, Terminator};
use azro_verify_pipeline::{MODULE_BODY, TranslationDiagnostic, translate_module, verify_module};

/// The directive of the verified sources of these tests.
const DIRECTIVE: &str = "@verify contracts\n\n";

/// A contract that holds; the program prints `2`.
const HOLDS: &str = "fn inc(x: int) -> int\n    requires x < 1000\n    ensures result == x + 1\n    x + 1\n\n? inc(1)\n";
/// The same contract, and it does not hold.
const FALSE: &str = "fn inc(x: int) -> int\n    requires x < 1000\n    ensures result == x + 2\n    x + 1\n\n? inc(1)\n";
/// A contract that stays UNKNOWN at the call sites of `twice`.
const UNKNOWN: &str = "fn inc(x: int) -> int\n    requires x < 1000\n    ensures result == x + 1\n    x + 1\n\nfn twice(y: int) -> int\n    inc(y) + inc(y)\n\n? twice(1)\n";
/// A function that holds and a function outside the verified fragment: the
/// `while` loop, which the native entry translates.
const OUTSIDE: &str = "fn inc(x: int) -> int\n    requires x < 1000\n    ensures result == x + 1\n    x + 1\n\nfn total(n: int) -> int\n    let s = 0\n    while n > 0:\n        s = s + n\n        n = n - 1\n    s\n\n? inc(1)\n";
/// A file that `unsafe contract(...)` alone makes a verified file; it holds.
const UNSAFE_ALONE: &str = "fn locked(n: int) -> int\n    unsafe contract(\"the caller holds the lock\")\n    n\n\n? locked(1)\n";
/// An ordinary file.
const ORDINARY: &str = "fn divide(a: int, b: int) -> int\n    a / b\n\n? divide(7, 2)\n";

fn parse(source: &str) -> Module {
    azro_parser::parse(source).expect("the source parses")
}

fn translate(source: &str) -> Result<azro_ir::Module, Vec<TranslationDiagnostic>> {
    translate_module(&parse(source), "program", source)
}

/// The example of the verification, as `azroc run` reads it.
fn example() -> String {
    std::fs::read_to_string(
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/verify_contracts.az"),
    )
    .expect("the example is read")
}

/// The ordinary twin of a verified source: the directive and the lines of
/// the clauses removed, every other line kept as written.
fn twin(source: &str) -> String {
    source
        .lines()
        .filter(|line| {
            let line = line.trim_start();
            !line.starts_with("@verify")
                && !line.starts_with("requires ")
                && !line.starts_with("ensures ")
                && !line.starts_with("unsafe contract")
        })
        .map(|line| format!("{line}\n"))
        .collect()
}

/// The origin of the locations: what a comparison of two translations of
/// two texts ignores.
const ORIGIN: SourceLoc = SourceLoc::new(0, 0);

/// The function with the locations of its instructions and terminators set to
/// [`ORIGIN`].
fn function_without_positions(mut function: azro_ir::Function) -> azro_ir::Function {
    function.loc = None;
    for block in &mut function.blocks {
        for instr in &mut block.instrs {
            instr.loc = ORIGIN;
        }
        match &mut block.term {
            Terminator::Jump { loc, .. }
            | Terminator::Br { loc, .. }
            | Terminator::Ret { loc, .. }
            | Terminator::Raise { loc, .. }
            | Terminator::RaiseType { loc, .. }
            | Terminator::RaiseUndefined { loc, .. }
            | Terminator::RaiseErr { loc, .. }
            | Terminator::RaiseValue { loc, .. } => *loc = ORIGIN,
            Terminator::RetErr => {}
        }
    }
    function
}

/// The module with the locations of its functions set to [`ORIGIN`]: two
/// translations of two texts that differ by the lines of their proof
/// evidence are then equal.
fn without_positions(mut module: azro_ir::Module) -> azro_ir::Module {
    module.functions = module
        .functions
        .drain(..)
        .map(function_without_positions)
        .collect();
    module
}

/// Every location of the instructions and the terminators of `module`.
fn locations(module: &azro_ir::Module) -> Vec<SourceLoc> {
    let mut found = Vec::new();
    for function in &module.functions {
        for block in &function.blocks {
            found.extend(block.instrs.iter().map(|instr| instr.loc));
            match &block.term {
                Terminator::Jump { loc, .. }
                | Terminator::Br { loc, .. }
                | Terminator::Ret { loc, .. }
                | Terminator::Raise { loc, .. }
                | Terminator::RaiseType { loc, .. }
                | Terminator::RaiseUndefined { loc, .. }
                | Terminator::RaiseErr { loc, .. }
                | Terminator::RaiseValue { loc, .. } => found.push(*loc),
                Terminator::RetErr => {}
            }
        }
    }
    found
}

/// The line and the column, from 1, of the first line of `source` that holds
/// `needle`, at the column where the line holds it.
fn position_of(source: &str, needle: &str) -> SourceLoc {
    let (index, line) = source
        .lines()
        .enumerate()
        .find_map(|(index, line)| line.find(needle).map(|column| (index, column)))
        .unwrap_or_else(|| panic!("{needle:?} is not in the source"));
    SourceLoc::new(index as u32 + 1, line as u32 + 1)
}

#[test]
fn an_admitted_verified_file_translates_as_its_ordinary_twin() {
    let source = example();
    let module = parse(&source);
    assert!(
        module.verification().is_verified,
        "the example is a verified file"
    );
    let report = verify_module(&module, &Edition::open_default(), &source);
    assert!(report.is_verified());
    assert!(
        report.artifact_permitted && report.diagnostics.is_empty(),
        "the gate admits the example: {:?}",
        report.describe()
    );

    let admitted = translate(&source).expect("the native entry translates the admitted file");
    let ordinary = translate(&twin(&source)).expect("the twin is an ordinary file");
    // Function by function, then the whole module: the same functions, in
    // the same order, with the same bodies.
    fn names(module: &azro_ir::Module) -> Vec<String> {
        module
            .functions
            .iter()
            .map(|function| function.name.as_str().to_owned())
            .collect()
    }
    assert_eq!(names(&admitted), ["clamp", "average", MODULE_BODY]);
    assert_eq!(names(&admitted), names(&ordinary));
    for (verified, plain) in admitted.functions.iter().zip(&ordinary.functions) {
        assert_eq!(
            function_without_positions(verified.clone()),
            function_without_positions(plain.clone()),
            "the function `{}`",
            plain.name
        );
    }
    assert_eq!(without_positions(admitted), without_positions(ordinary));
}

#[test]
fn the_translation_of_the_admitted_file_is_the_translation_of_the_erased_file() {
    let source = example();
    let module = parse(&source);
    let erased = module.without_proof_evidence();
    assert!(
        !erased.verification().is_verified,
        "the erased file is an ordinary file"
    );
    // The positions included: the native entry translates the erased file,
    // and nothing else differs.
    assert_eq!(
        translate(&source).expect("admitted"),
        translate_module(&erased, "program", &source).expect("ordinary"),
    );
}

#[test]
fn the_positions_of_the_functions_are_those_of_the_file() {
    let source = example();
    let plain = twin(&source);
    let admitted = translate(&source).expect("the native entry translates the admitted file");
    let locations = locations(&admitted);

    // The locations are those of the file as written, with its directive
    // and its clauses: the body of `clamp` starts at line 28 of the file,
    // not at the line it has once the clauses are removed.
    for needle in ["x < lo", "if x < lo", "return lo", "a + b", "? clamp(150"] {
        let in_file = position_of(&source, needle);
        assert!(
            locations.contains(&in_file),
            "`{needle}` is at {in_file} in the translation: {locations:?}"
        );
        let in_twin = position_of(&plain, needle);
        assert_ne!(in_file, in_twin, "`{needle}` moved in the twin");
    }
    // Nothing is located on the lines the erasure removes.
    let directive = position_of(&source, "@verify contracts").line;
    assert!(
        !locations.iter().any(|loc| loc.line == directive),
        "the directive is not a position of the program: {locations:?}"
    );
}

#[test]
fn a_verified_file_the_gate_refuses_is_not_translated() {
    let refused = [
        ("a false contract", format!("{DIRECTIVE}{FALSE}")),
        ("an unknown contract", format!("{DIRECTIVE}{UNKNOWN}")),
        (
            "a construct outside the verified fragment",
            format!("{DIRECTIVE}{OUTSIDE}"),
        ),
    ];
    for (why, source) in refused {
        let module = parse(&source);
        let report = verify_module(&module, &Edition::open_default(), &source);
        assert!(report.is_verified(), "{why}");
        assert!(
            !report.artifact_permitted || !report.diagnostics.is_empty(),
            "{why}: the gate refuses the file"
        );

        // The native entry refuses it too, with the refusal of the gate and
        // no function translated.
        let diagnostics = translate_module(&module, "program", &source)
            .expect_err("a verified file the gate refuses is refused");
        assert_eq!(diagnostics.len(), 1, "{why}: {diagnostics:?}");
        assert_eq!(diagnostics[0].function, MODULE_BODY, "{why}");
        assert_eq!(diagnostics[0].position(), "1:1", "{why}");
        assert!(
            diagnostics[0]
                .message
                .starts_with("a verified file the verification refuses"),
            "{why}: {:?}",
            diagnostics[0].message
        );
    }

    // The `while` loop is outside the verified fragment only: the ordinary
    // twin of the third file is translated by the native entry. The gate
    // decided the verified file before any translation.
    assert!(
        translate(&twin(&format!("{DIRECTIVE}{OUTSIDE}"))).is_ok(),
        "the native entry translates a `while` loop"
    );
}

#[test]
fn a_file_activated_by_an_unsafe_contract_alone_is_erased_the_same_way() {
    let module = parse(UNSAFE_ALONE);
    let verification = module.verification();
    assert!(
        verification.is_verified,
        "`unsafe contract` alone activates the file"
    );
    assert!(matches!(
        verification.cause,
        Some(azro_ast::VerificationCause::UnsafeContract { .. })
    ));
    let report = verify_module(&module, &Edition::open_default(), UNSAFE_ALONE);
    assert!(report.artifact_permitted && report.diagnostics.is_empty());

    let admitted = translate(UNSAFE_ALONE).expect("the admitted file is translated");
    let ordinary = translate(&twin(UNSAFE_ALONE)).expect("the twin is translated");
    assert_eq!(without_positions(admitted), without_positions(ordinary));
    // The erased file carries no clause and activates nothing.
    let erased = module.without_proof_evidence();
    assert!(erased.verify.is_none());
    assert!(!erased.verification().is_verified);
    assert!(
        erased
            .functions()
            .iter()
            .all(|function| function.def.contracts.is_empty())
    );
}

#[test]
fn an_ordinary_file_is_translated_as_before() {
    let module = parse(ORDINARY);
    assert!(!module.verification().is_verified);
    // The erasure is the identity on an ordinary file.
    assert_eq!(module.without_proof_evidence(), module);
    let translated = translate(ORDINARY).expect("an ordinary file is translated");
    assert_eq!(
        translated,
        translate_module(&module.without_proof_evidence(), "program", ORDINARY)
            .expect("the same file is translated"),
    );
}

#[test]
fn a_clause_without_the_directive_is_still_refused_by_the_translation() {
    // `run`, `check` and `verify` report E-VFY-DIRECTIVE before the
    // verification; a caller that reaches the translation with such a file
    // (`build`, `compile_source`) still gets a refusal: the clause is not
    // translated and not dropped.
    let diagnostics = translate(HOLDS).expect_err("a clause without the directive is refused");
    let clause = diagnostics
        .iter()
        .find(|diagnostic| diagnostic.function == "inc")
        .unwrap_or_else(|| panic!("the diagnostic of `inc`: {diagnostics:?}"));
    assert!(
        clause
            .message
            .contains("a contract clause without the directive `@verify`"),
        "{diagnostics:?}"
    );
    assert_eq!(clause.position(), "1:1");
}

#[test]
fn a_clause_on_a_construct_the_translation_refuses_is_refused_by_name() {
    // A clause without the directive, on a construct the native entry
    // refuses for its own reason: both are named.
    let sources = [
        (
            // A `match` with literal arms translates (AZ-0169); one whose
            // pattern is not a literal keeps a refusal of its own.
            "a pattern that is not a literal",
            "fn f(n: int) -> int\n    requires n > 0\n    match n:\n        m:\n            2\n        else:\n            3\n\n? f(1)\n",
        ),
        (
            "an import or an export inside a function",
            "fn f(n: int) -> int\n    requires n > 0\n    import math\n    n\n\n? f(1)\n",
        ),
        (
            "a destructuring `let`",
            "fn f(n: int) -> int\n    requires n > 0\n    let [a, b] = n\n    a\n\n? f(1)\n",
        ),
    ];
    for (construct, source) in sources {
        let diagnostics = translate(source).expect_err(construct);
        let named = |message: &str| {
            diagnostics.iter().any(|diagnostic| {
                diagnostic.function == "f" && diagnostic.message.contains(message)
            })
        };
        assert!(named(construct), "{construct}: {diagnostics:?}");
        assert!(
            named("a contract clause without the directive `@verify`"),
            "{construct}: {diagnostics:?}"
        );
    }
}

#[test]
fn the_erasure_reaches_every_function_of_the_file() {
    // A clause on a top-level function, on a nested function and on a
    // method: the three are functions of the file (`Module::functions`).
    let source = "@verify contracts\n\nfn outer(x: int) -> int\n    requires x > 0\n    fn inner(y: int) -> int\n        ensures result > 0\n        y\n    inner(x)\n\nclass Box:\n    fn get(self, n: int) -> int\n        requires n > 0\n        n\n\n? outer(1)\n";
    let module = parse(source);
    let before = module.functions();
    assert_eq!(before.len(), 3, "the functions of the file");
    assert!(
        before
            .iter()
            .all(|function| !function.def.contracts.is_empty()),
        "every function carries a clause"
    );

    let erased = module.without_proof_evidence();
    assert!(erased.verify.is_none(), "the directive is erased");
    assert!(!erased.verification().is_verified);
    let after = erased.functions();
    assert_eq!(after.len(), before.len());
    for (was, is) in before.iter().zip(&after) {
        assert_eq!(was.def.name, is.def.name);
        assert_eq!(
            was.span, is.span,
            "the function `{}` keeps its span",
            is.def.name
        );
        assert!(
            is.def.contracts.is_empty(),
            "the clauses of `{}` are erased",
            is.def.name
        );
    }
    // The other nodes are the same: the statements of the file.
    assert_eq!(erased.stmts.len(), module.stmts.len());
    for (was, is) in module.stmts.iter().zip(&erased.stmts) {
        assert_eq!(was.span, is.span);
    }
    // The erasure of an erased file is the file.
    assert_eq!(erased.without_proof_evidence(), erased);
}
