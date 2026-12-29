//! The plan of the releases of a `mem explicit` function, without LLVM
//! (AZ-0145, slice 1; `src/release_plan.rs`): the tables the ownership
//! analysis publishes, resolved to the points of the Typed IR, for the first
//! program, for M1 and for the two programs of A6; the refusals of a plan
//! that cannot be built; and the native entry from source, which refuses a
//! program the analysis refuses before LLVM is needed.

use std::collections::BTreeMap;

use azro_codegen::{CodegenError, SourceError, compile_source, release_plan};
use azro_ir::verify::verify_module;
use azro_ir::{Label, ValueId};
use azro_ownership::{Analysis, Cleanup, ExitKind, Position, ReleaseMode};
use azro_verify_pipeline::{
    ExplicitFunction, IrPoint, OwnerLocal, StatementPoint, TranslateError,
    translate_module_with_ownership,
};

mod common;

use common::source::options;

/// The first program of the plan (its section 4.1).
const PROBE: &str = "fn probe() mem explicit -> int:\n    own o = alloc int(21)\n    let r = &o\n    \
                     let d = *o\n    let t = *r\n    return d + t\n\n? probe()\n";

/// The fixture M1 of the design, in its source form for the slice.
const M1: &str = "fn m1(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    let r = &a\n    \
                  own o\n    if c != 0\n        o = alloc int(7)\n        r = &o\n    \
                  let t = *r\n    return t\n\n? m1(0)\n? m1(1)\n";

/// The two programs of A6.
const ASSIGNMENT: &str = "fn reassign(c: int) mem explicit -> int:\n    own o = alloc int(1)\n    \
                          if c != 0\n        o = alloc int(2)\n    let t = *o\n    return t\n\n\
                          ? reassign(0)\n? reassign(1)\n";
const ON_EXIT: &str = "fn early(c: int) mem explicit -> int:\n    own o = alloc int(1)\n    \
                       if c != 0\n        return c\n    let t = *o\n    return t\n\n\
                       ? early(0)\n? early(1)\n";

/// A last use of the owner in the header of an `if`, then a rebind of the
/// owner in both arms (VERIFY-24, F1.1): the first block is released before
/// the branch, the second after its last read.
const HEADER: &str = "fn f(c: int) mem explicit -> int:\n    own o = alloc int(c)\n    \
                      if *o != 0\n        \
                      o = alloc int(2)\n    else\n        \
                      o = alloc int(3)\n    \
                      let t = *o\n    return t\n\n? f(0)\n? f(1)\n";

/// The variant with one arm that returns (VERIFY-24, F1.1): the path that
/// returns releases the owner on that exit.
const HEADER_EXIT: &str = "fn g(c: int) mem explicit -> int:\n    own o = alloc int(c)\n    \
                           if *o != 0\n        \
                           return 1\n    \
                           let t = *o\n    return t\n\n? g(0)\n? g(1)\n";

/// An `elif` whose header reads the owner again: its site lies before the
/// branch of the `elif`, and the first arm releases before its allocation.
const ELIF: &str = "fn k(c: int) mem explicit -> int:\n    own o = alloc int(c)\n    \
                    if *o == 0\n        \
                    o = alloc int(2)\n    elif *o == 1\n        \
                    o = alloc int(3)\n    else\n        \
                    o = alloc int(4)\n    \
                    let t = *o\n    return t\n\n? k(0)\n? k(1)\n? k(2)\n";

/// A last use of the owner in the header of an `unless`, then a rebind of the
/// owner in both arms (VERIFY-26, F1): the twin of `HEADER`, since `unless`
/// is an `if` whose two edges are swapped.
const UNLESS: &str = "fn u(c: int) mem explicit -> int:\n    own o = alloc int(c)\n    \
                      unless *o == 0\n        \
                      o = alloc int(2)\n    else\n        \
                      o = alloc int(3)\n    \
                      let t = *o\n    return t\n\n? u(0)\n? u(1)\n";

/// The last use of the owner in the header of a conditional expression
/// (VERIFY-26, F1): its site lies before the branch of the expression.
const CONDITIONAL: &str = "fn e(c: int) mem explicit -> int:\n    own o = alloc int(c)\n    \
                           let t = 1 if *o != 0 else 2\n    return t\n\n? e(0)\n? e(1)\n";

fn translated(source: &str, name: &str) -> azro_verify_pipeline::TranslatedModule {
    let module = azro_parser::parse(source).unwrap_or_else(|error| panic!("{name}: {error}"));
    translate_module_with_ownership(&module, name, source)
        .unwrap_or_else(|error| panic!("{name} does not translate: {error:?}"))
}

/// The plan of the explicit function `function` of `source`.
fn plan_of(source: &str, tag: &str, function: &str) -> release_plan::ReleasePlan {
    let translated = translated(source, tag);
    let explicit = translated
        .explicit_of(function)
        .expect("the function is published");
    let ir = translated
        .module
        .functions
        .iter()
        .find(|f| f.name.as_str() == function)
        .expect("the function is in the module");
    release_plan::plan(ir, explicit).unwrap_or_else(|error| panic!("{tag}: {error}"))
}

fn point(block: &str, index: usize) -> IrPoint {
    IrPoint {
        block: block.to_owned(),
        index,
    }
}

/// An entry of the programs of the slice, whose sites name the owner
/// itself: the release clears the flag that guards it, and no other.
fn entry(owner: &str, mode: ReleaseMode) -> release_plan::ReleaseEntry {
    release_plan::ReleaseEntry {
        owner: owner.to_owned(),
        element: azro_ir::Type::Int,
        align: 8,
        mode,
        clears: match mode {
            ReleaseMode::IfFlag(flag) => vec![flag],
            ReleaseMode::Always => Vec::new(),
        },
    }
}

fn at(releases: &[release_plan::ReleasesAt], point: &IrPoint) -> Vec<release_plan::ReleaseEntry> {
    releases
        .iter()
        .find(|at| &at.point == point)
        .map(|at| at.entries.clone())
        .unwrap_or_else(|| {
            panic!(
                "no release at {point:?} in {:?}",
                releases
                    .iter()
                    .map(|at| format!("{:?}", at.point))
                    .collect::<Vec<_>>()
            )
        })
}

#[test]
fn the_plan_of_probe_is_one_site_and_nothing_else() {
    let plan = plan_of(PROBE, "probe", "probe");
    // One owner, one value bound to it; no drop flag.
    assert_eq!(plan.owners.len(), 1);
    assert_eq!(plan.owners[0].name, "o");
    assert_eq!(plan.owners[0].element, azro_ir::Type::Int);
    assert_eq!(plan.owners[0].align, 8);
    assert_eq!(plan.owners[0].values, vec![ValueId::from("o2")]);
    assert!(plan.flags.is_empty());
    // The site follows the read of `r`: before the `iadd` of the return.
    assert_eq!(plan.sites.len(), 1);
    assert_eq!(
        at(&plan.sites, &point("entry", 5)),
        vec![entry("o", ReleaseMode::Always)]
    );
    assert!(plan.assignments.is_empty());
    assert!(plan.exits.is_empty());
    assert!(plan.sets.is_empty());
    assert!(plan.clears.is_empty());
    assert_eq!(plan.release_count, 1);
    assert!(!plan.is_empty());
}

#[test]
fn the_plan_of_m1_is_two_sites_at_one_point_under_one_flag() {
    let plan = plan_of(M1, "m1", "m1");
    assert_eq!(
        plan.owners
            .iter()
            .map(|o| o.name.as_str())
            .collect::<Vec<_>>(),
        vec!["a", "o"]
    );
    // A2: the owner `o` has the one value of its allocation in the arm.
    assert_eq!(plan.owners[1].values, vec![ValueId::from("o8")]);
    assert_eq!(plan.flags.len(), 1);
    assert_eq!(plan.flags[0].id, 0);
    assert_eq!(plan.flags[0].owner, "o");
    // Both sites lie before the terminator of the merge block: `a` always,
    // `o` under flag 0.
    let sites = at(&plan.sites, &point("b3", 1));
    assert_eq!(
        sites,
        vec![
            entry("a", ReleaseMode::Always),
            entry("o", ReleaseMode::IfFlag(0)),
        ]
    );
    assert_eq!(plan.sites.len(), 1);
    // The flag is set after the allocation in the arm; the clear of the
    // site is the clear of its release and is not repeated.
    assert_eq!(plan.sets_at(&point("b1", 2)), &[0]);
    assert_eq!(plan.sets.len(), 1);
    assert!(plan.clears.is_empty(), "{:?}", plan.clears);
    // TYPES-12, F6: the tables list the clear of the flag at the site; the
    // entry of the release carries it, the flag stores do not repeat it.
    assert_eq!(plan.sites[0].entries[1].clears, vec![0]);
    assert_eq!(plan.sites[0].entries[0].clears, Vec::<usize>::new());
    assert!(plan.assignments.is_empty());
    assert!(plan.exits.is_empty());
    assert_eq!(plan.release_count, 2);
}

#[test]
fn the_plan_of_an_assignment_release_and_of_a_release_on_an_exit() {
    // A6: `o = alloc int(2)` in the arm releases the first block of `o`
    // before the allocation.
    let plan = plan_of(ASSIGNMENT, "reassign", "reassign");
    assert_eq!(
        at(&plan.assignments, &point("b1", 0)),
        vec![entry("o", ReleaseMode::Always)]
    );
    assert_eq!(plan.assignments.len(), 1);
    assert_eq!(
        at(&plan.sites, &point("b3", 1)),
        vec![entry("o", ReleaseMode::Always)]
    );
    assert!(plan.exits.is_empty());
    assert_eq!(plan.release_count, 2);
    // A2: the three values bound to `o`: two allocations and the parameter
    // of the block where they merge.
    assert_eq!(plan.owners[0].values.len(), 3);

    // A6: the `return c` of the arm releases `o` before it returns.
    let plan = plan_of(ON_EXIT, "early", "early");
    assert_eq!(
        at(&plan.exits, &point("b1", 0)),
        vec![entry("o", ReleaseMode::Always)]
    );
    assert_eq!(plan.exits.len(), 1);
    assert_eq!(
        at(&plan.sites, &point("b3", 1)),
        vec![entry("o", ReleaseMode::Always)]
    );
    assert!(plan.assignments.is_empty());
    assert_eq!(plan.release_count, 2);
}

#[test]
fn a_function_without_an_owner_is_not_published() {
    let translated = translated(
        "fn twice(x: int) -> int:\n    x + x\n\n? twice(2)\n",
        "twice",
    );
    assert!(translated.explicit.is_empty());
    let plan = release_plan::ReleasePlan::default();
    assert!(plan.is_empty());
    assert_eq!(plan.release_count, 0);
}

#[test]
fn the_explicit_programs_translate_to_a_module_the_verifier_accepts() {
    for (source, tag) in [
        (PROBE, "probe"),
        (M1, "m1"),
        (ASSIGNMENT, "reassign"),
        (ON_EXIT, "early"),
        (HEADER, "header"),
        (HEADER_EXIT, "header_exit"),
        (ELIF, "elif"),
        (UNLESS, "unless"),
        (CONDITIONAL, "conditional"),
    ] {
        let translated = translated(source, tag);
        let verified = verify_module(&translated.module);
        assert!(verified.is_ok(), "{tag}: {verified:?}");
        assert_eq!(translated.explicit.len(), 1);
        // Without LLVM the module reaches the stub: the translation and the
        // plan are decided before the backend is needed. With LLVM the module
        // lowers to an object (`tests/explicit_native.rs` runs it).
        let compiled = compile_source(source, tag, &options(tag));
        if cfg!(feature = "llvm23-1") {
            assert!(compiled.is_ok(), "{tag}: {:?}", compiled.err());
        } else {
            let error = compiled.expect_err("no LLVM");
            assert!(
                matches!(error, SourceError::Codegen(CodegenError::LlvmNotCompiledIn)),
                "{tag}: {error}"
            );
        }
    }
}

#[test]
fn a_program_the_analysis_refuses_is_refused_before_llvm() {
    let source = "fn f() mem explicit:\n    own o = alloc int(1)\n    release(o)\n    let t = *o\n";
    let error = compile_source(source, "use_after_release", &options("use_after_release"))
        .expect_err("the analysis refuses the function");
    let SourceError::Ownership(refusal) = &error else {
        panic!("an ownership refusal, got {error}");
    };
    assert_eq!(refusal.function, "f");
    assert_eq!(refusal.diagnostics.len(), 1);
    assert_eq!(refusal.diagnostics[0].kind.identifier(), "E-MEM-MOVED");
    assert_eq!(refusal.diagnostics[0].position, Position::new(4, 14));
    assert_eq!(
        error.to_string(),
        "4:14: f: E-MEM-MOVED use of moved value `o`"
    );

    // A construct outside the subset is a refusal of the translation.
    let source = "fn f() mem explicit:\n    own o = alloc int(1)\n    while true\n        ? *o\n";
    let error = compile_source(source, "loop", &options("loop")).expect_err("refused");
    let SourceError::Translate(diagnostics) = &error else {
        panic!("a refusal of the translation, got {error}");
    };
    assert!(diagnostics[0].message.contains("`while` loop"), "{error}");
    assert!(error.to_string().contains("`while` loop"), "{error}");
}

/// A publication whose statements name a block the IR does not hold.
fn publication(
    name: &str,
    analysis: Analysis,
    statements: Vec<StatementPoint>,
    owners: Vec<OwnerLocal>,
) -> ExplicitFunction {
    ExplicitFunction {
        name: name.to_owned(),
        analysis,
        statements,
        end: IrPoint {
            block: "entry".to_owned(),
            index: 0,
        },
        end_position: Position::new(3, 1),
        owners,
    }
}

fn owner(name: &str) -> OwnerLocal {
    OwnerLocal {
        name: name.to_owned(),
        element: azro_ir::Type::Int,
        align: 8,
        values: vec![],
    }
}

fn statement(after: IrPoint) -> StatementPoint {
    StatementPoint {
        start: Position::new(2, 5),
        end: Position::new(2, 30),
        at: after.clone(),
        after,
    }
}

fn function_with_entry() -> azro_ir::Function {
    azro_ir::Function {
        name: azro_ir::FnName::from("f"),
        params: Vec::new(),
        result: azro_ir::Type::None,
        loc: None,
        slots: Vec::new(),
        blocks: vec![azro_ir::Block {
            label: Label::from("entry"),
            params: Vec::new(),
            instrs: Vec::new(),
            term: azro_ir::Terminator::Ret {
                value: None,
                loc: azro_ir::SourceLoc::new(3, 1),
            },
        }],
    }
}

/// An analysis with one site of `o` at the position `2:10`, in `mode`.
fn site_analysis(mode: ReleaseMode) -> Analysis {
    let mut analysis = Analysis::default();
    analysis
        .last_use_releases
        .push(azro_ownership::LastUseRelease {
            local: azro_ownership::LocalId(0),
            place: "o".to_owned(),
            point: azro_ownership::Point::new(azro_ownership::BlockId(0), 1),
            position: Position::new(2, 10),
            mode,
        });
    analysis
}

#[test]
fn a_site_whose_point_the_ir_does_not_hold_is_an_error_of_the_compiler() {
    let function = function_with_entry();
    // The statement resolves to a block the IR does not hold.
    let nowhere = publication(
        "f",
        site_analysis(ReleaseMode::Always),
        vec![statement(point("nowhere", 0))],
        vec![owner("o")],
    );
    let error = release_plan::plan(&function, &nowhere).expect_err("no such point");
    assert_eq!(
        error,
        release_plan::PlanError::NoPoint {
            function: "f".to_owned(),
            position: "2:10".to_owned(),
            point: "nowhere/0".to_owned(),
        }
    );
    assert!(error.to_string().contains("nowhere/0"), "{error}");
    // An index above the number of the instructions of the block.
    let too_far = publication(
        "f",
        site_analysis(ReleaseMode::Always),
        vec![statement(point("entry", 3))],
        vec![owner("o")],
    );
    assert!(matches!(
        release_plan::plan(&function, &too_far),
        Err(release_plan::PlanError::NoPoint { .. })
    ));
    // The entry of the terminator of the block is a point of the IR.
    let terminator = publication(
        "f",
        site_analysis(ReleaseMode::Always),
        vec![statement(point("entry", 0))],
        vec![owner("o")],
    );
    let plan = release_plan::plan(&function, &terminator).expect("the terminator entry");
    assert_eq!(plan.sites.len(), 1);
    assert_eq!(plan.sites[0].point, point("entry", 0));
}

/// An analysis with one cleanup of the owner `p` on a `Return` exit.
fn exit_analysis() -> Analysis {
    let mut analysis = Analysis::default();
    analysis.cleanup.push(Cleanup {
        exit: ExitKind::Return,
        point: azro_ownership::Point::new(azro_ownership::BlockId(0), 0),
        position: Position::new(3, 1),
        actions: vec![azro_ownership::CleanupAction {
            local: azro_ownership::LocalId(0),
            place: "p".to_owned(),
            mode: ReleaseMode::Always,
        }],
    });
    analysis
}

#[test]
fn an_analysis_that_names_a_local_the_function_does_not_declare_is_an_error() {
    let function = function_with_entry();
    let analysis = exit_analysis();
    let no_owner = publication("f", exit_analysis(), Vec::new(), Vec::new());
    let error = release_plan::plan(&function, &no_owner).expect_err("no such owner");
    assert_eq!(
        error,
        release_plan::PlanError::NotAnOwner {
            function: "f".to_owned(),
            place: "p".to_owned(),
        }
    );
    // The position of the exit lies inside no statement: the end of the
    // function, the entry of the terminator, which the cleanup names.
    let declared = publication("f", analysis, Vec::new(), vec![owner("p")]);
    let plan = release_plan::plan(&function, &declared).expect("the owner is declared");
    assert_eq!(plan.exits.len(), 1);
    assert_eq!(plan.exits[0].point, point("entry", 0));
    assert_eq!(plan.release_count, 1);
}

#[test]
fn a_cleanup_of_an_exit_the_slice_does_not_lower_is_refused() {
    let function = function_with_entry();
    for (exit, kind) in [
        (ExitKind::ScopeExit, "ScopeExit"),
        (ExitKind::ErrorBlock, "ErrorBlock"),
        (ExitKind::ReturnError, "ReturnError"),
    ] {
        let mut analysis = Analysis::default();
        analysis.cleanup.push(Cleanup {
            exit,
            point: azro_ownership::Point::new(azro_ownership::BlockId(0), 0),
            position: Position::new(3, 1),
            actions: vec![azro_ownership::CleanupAction {
                local: azro_ownership::LocalId(0),
                place: "o".to_owned(),
                mode: ReleaseMode::Always,
            }],
        });
        let publication = publication("f", analysis, Vec::new(), vec![owner("o")]);
        let error = release_plan::plan(&function, &publication).expect_err("not lowered");
        assert!(
            matches!(&error, release_plan::PlanError::ExitNotLowered { exit, .. } if exit.contains(kind)),
            "{error}"
        );
    }
}

#[test]
fn a_release_under_a_flag_the_analysis_did_not_publish_is_named() {
    let function = function_with_entry();
    let analysis = site_analysis(ReleaseMode::IfFlag(3));
    // The flag 3 is not published: the plan still names the release under
    // it, and the lowering refuses it when it finds no slot for the flag
    // (`lower.rs`, rule 10 of section 3.6).
    let publication = publication(
        "f",
        analysis,
        vec![statement(point("entry", 0))],
        vec![owner("o")],
    );
    let plan = release_plan::plan(&function, &publication).expect("the plan is built");
    assert_eq!(plan.flags.len(), 0);
    assert_eq!(plan.sites[0].entries[0].mode, ReleaseMode::IfFlag(3));
}

/// VERIFY-24, F1.1 and A7: a site that follows a last use in the header of a
/// conditional is released before the branch of the header.
#[test]
fn a_last_use_in_the_header_of_a_conditional_is_released_before_the_branch() {
    let plan = plan_of(HEADER, "header", "f");
    // The entry block holds four instructions: the site is at the entry of
    // its terminator, before the branch.
    assert_eq!(
        at(&plan.sites, &point("entry", 4)),
        vec![entry("o", ReleaseMode::Always)]
    );
    assert_eq!(
        at(&plan.sites, &point("b3", 1)),
        vec![entry("o", ReleaseMode::Always)]
    );
    assert_eq!(plan.sites.len(), 2);
    assert!(plan.assignments.is_empty());
    assert!(plan.exits.is_empty());
    assert_eq!(plan.release_count, 2);

    // The header of an `elif`: its block holds the three instructions of
    // its condition.
    let plan = plan_of(ELIF, "elif", "k");
    assert_eq!(
        at(&plan.sites, &point("b2", 3)),
        vec![entry("o", ReleaseMode::Always)]
    );
    assert_eq!(
        at(&plan.sites, &point("b3", 1)),
        vec![entry("o", ReleaseMode::Always)]
    );
    assert_eq!(
        at(&plan.assignments, &point("b1", 0)),
        vec![entry("o", ReleaseMode::Always)]
    );
    assert_eq!(plan.release_count, 3);
}

/// VERIFY-26, F1: the two other forms of a conditional. The header of an
/// `unless` (an `if` whose edges are swapped) and the header of a conditional
/// expression are statements of their own (A7): a site that follows a last use
/// in them is released before the branch of the header.
#[test]
fn a_last_use_in_the_header_of_unless_or_of_a_conditional_expression_is_released_before_the_branch()
{
    // The twin of HEADER under `unless`: the entry block holds four
    // instructions and the first block is released at the entry of its
    // terminator, before the branch; the second after its last read.
    let plan = plan_of(UNLESS, "unless", "u");
    assert_eq!(
        at(&plan.sites, &point("entry", 4)),
        vec![entry("o", ReleaseMode::Always)]
    );
    assert_eq!(
        at(&plan.sites, &point("b3", 1)),
        vec![entry("o", ReleaseMode::Always)]
    );
    assert_eq!(plan.sites.len(), 2);
    assert!(plan.assignments.is_empty());
    assert!(plan.exits.is_empty());
    assert_eq!(plan.release_count, 2);

    // The conditional expression: the one read of the owner lies in its
    // header, and the owner is released there, before the branch that chooses
    // the arm.
    let plan = plan_of(CONDITIONAL, "conditional", "e");
    assert_eq!(
        at(&plan.sites, &point("entry", 4)),
        vec![entry("o", ReleaseMode::Always)]
    );
    assert_eq!(plan.sites.len(), 1);
    assert!(plan.assignments.is_empty());
    assert!(plan.exits.is_empty());
    assert_eq!(plan.release_count, 1);
}

/// VERIFY-24, F1.1: the path that returns releases the owner on that exit.
#[test]
fn a_conditional_with_one_arm_that_returns_releases_the_owner_on_that_exit() {
    let plan = plan_of(HEADER_EXIT, "header_exit", "g");
    assert_eq!(
        at(&plan.exits, &point("b1", 1)),
        vec![entry("o", ReleaseMode::Always)]
    );
    assert_eq!(
        at(&plan.sites, &point("b3", 1)),
        vec![entry("o", ReleaseMode::Always)]
    );
    assert_eq!(plan.exits.len(), 1);
    assert_eq!(plan.sites.len(), 1);
    assert_eq!(plan.release_count, 2);
}

/// VERIFY-24, F1.2: a position inside no statement is an error of the
/// compiler, admitted for the end position of the function alone.
#[test]
fn a_position_inside_no_statement_is_an_error_except_the_end_of_the_function() {
    let function = function_with_entry();
    // A site at `2:10` and no statement that holds it.
    let nowhere = publication(
        "f",
        site_analysis(ReleaseMode::Always),
        Vec::new(),
        vec![owner("o")],
    );
    let error = release_plan::plan(&function, &nowhere).expect_err("no statement holds 2:10");
    assert_eq!(
        error,
        release_plan::PlanError::NoStatement {
            function: "f".to_owned(),
            position: "2:10".to_owned(),
        }
    );
    assert!(error.to_string().contains("inside no statement"), "{error}");
    // The end position of the function alone resolves to its end point.
    let mut at_end = publication(
        "f",
        site_analysis(ReleaseMode::Always),
        Vec::new(),
        vec![owner("o")],
    );
    at_end.end_position = Position::new(2, 10);
    let plan = release_plan::plan(&function, &at_end).expect("the end position");
    assert_eq!(plan.sites[0].point, point("entry", 0));
}

/// A function with a block no edge reaches.
fn function_with_dead_block() -> azro_ir::Function {
    let mut function = function_with_entry();
    function.blocks.push(azro_ir::Block {
        label: Label::from("dead"),
        params: Vec::new(),
        instrs: Vec::new(),
        term: azro_ir::Terminator::Ret {
            value: None,
            loc: azro_ir::SourceLoc::new(9, 1),
        },
    });
    function
}

/// VERIFY-24, F1.3: a plan point in a block no edge reaches is refused by
/// name, never dropped.
#[test]
fn a_point_in_an_unreachable_block_is_refused_by_name() {
    let function = function_with_dead_block();
    let dead = publication(
        "f",
        site_analysis(ReleaseMode::Always),
        vec![statement(point("dead", 0))],
        vec![owner("o")],
    );
    let error = release_plan::plan(&function, &dead).expect_err("an unreachable block");
    assert_eq!(
        error,
        release_plan::PlanError::UnreachableBlock {
            function: "f".to_owned(),
            position: "2:10".to_owned(),
            point: "dead/0".to_owned(),
        }
    );
    assert!(error.to_string().contains("no edge reaches"), "{error}");
}

/// An analysis with one site of the owner `o` at `2:10` that the tables say
/// clears two flags of the owner (TYPES-12, F6: the flag of the owner and
/// the flag of a leaf), and a clear of the leaf's flag at the exit.
fn site_clearing_two_flags() -> Analysis {
    let mut analysis = site_analysis(ReleaseMode::Always);
    for (id, place) in [(0, "o"), (1, "o.f")] {
        analysis.drop_flags.push(azro_ownership::DropFlag {
            id,
            local: azro_ownership::LocalId(0),
            place: place.to_owned(),
            set_at: vec![Position::new(2, 6)],
            clear_at: vec![Position::new(2, 10)],
        });
    }
    analysis.drop_flags[1].clear_at.push(Position::new(3, 1));
    analysis
}

/// TYPES-12, F6: a release clears every drop flag of its owner that the
/// tables list at its position, not the flag of its entry alone.
#[test]
fn a_release_clears_every_flag_of_its_owner_that_the_tables_list() {
    let function = function_with_entry();
    let published = publication(
        "f",
        site_clearing_two_flags(),
        vec![statement(point("entry", 0))],
        vec![owner("o")],
    );
    let plan = release_plan::plan(&function, &published).expect("the plan is built");
    assert_eq!(plan.flags.len(), 2);
    assert_eq!(plan.sites.len(), 1);
    assert_eq!(plan.sites[0].entries[0].clears, vec![0, 1]);
    // The clears at the site are carried by the release: no flag store
    // repeats them there. The clear of the leaf's flag at the exit, where
    // nothing releases `o`, is a flag store at the end of the function.
    let stores = plan
        .clears
        .iter()
        .map(|(point, flags)| (point.block.as_str(), point.index, flags.clone()))
        .collect::<Vec<_>>();
    assert_eq!(stores, vec![("entry", 0, vec![1])]);
}

#[test]
fn the_module_body_and_the_ordinary_functions_are_never_published() {
    let translated = translated(M1, "m1");
    let names: BTreeMap<&str, &ExplicitFunction> = translated
        .explicit
        .iter()
        .map(|(k, v)| (k.as_str(), v))
        .collect();
    assert_eq!(names.len(), 1);
    assert!(names.contains_key("m1"));
    assert!(!names.contains_key("module"));
    let _ = TranslateError::Outside(Vec::new());
}

/// The analysis of a function whose only owner is the parameter `p`, as the
/// ownership crate publishes it for a parameter dead on every path but the
/// exit (the body P4 of its tests: `p: own T; if c { use(p) }; return`): one
/// flag, id 0, of `p`, set on entry since no statement of the body sets it,
/// and the exit releases `p` under it. Built by hand: no translated program
/// has an owner parameter today, so no source reaches `plan_of` with one.
fn owner_parameter_analysis() -> Analysis {
    let mut analysis = Analysis::default();
    analysis.drop_flags.push(azro_ownership::DropFlag {
        id: 0,
        local: azro_ownership::LocalId(0),
        place: "p".to_owned(),
        set_at: Vec::new(),
        clear_at: vec![Position::new(3, 1)],
    });
    analysis.flags_on_entry = vec![0];
    analysis.cleanup.push(Cleanup {
        exit: ExitKind::Return,
        point: azro_ownership::Point::new(azro_ownership::BlockId(0), 0),
        position: Position::new(3, 1),
        actions: vec![azro_ownership::CleanupAction {
            local: azro_ownership::LocalId(0),
            place: "p".to_owned(),
            mode: ReleaseMode::IfFlag(0),
        }],
    });
    analysis
}

/// The publication of the function above: the owner `p`, one statement whose
/// `after` is the entry of the terminator, and the end position of its exit.
fn owner_parameter_publication(analysis: Analysis) -> ExplicitFunction {
    ExplicitFunction {
        statements: vec![StatementPoint {
            start: Position::new(2, 5),
            end: Position::new(2, 30),
            at: point("entry", 0),
            after: point("entry", 0),
        }],
        end_position: Position::new(3, 1),
        owners: vec![owner("p")],
        ..publication("f", analysis, Vec::new(), Vec::new())
    }
}

/// AZ-0147: the plan lists the flags set on entry, by the id the analysis
/// gave them, and the exit release of the parameter under that flag. A test
/// that read `set_at` and `clears_at` alone would keep the leak silent: no
/// statement of the body sets the flag.
#[test]
fn the_plan_of_an_owner_parameter_lists_its_flag_on_entry_and_its_exit_release() {
    let function = function_with_entry();
    let plan = release_plan::plan(
        &function,
        &owner_parameter_publication(owner_parameter_analysis()),
    )
    .expect("the plan is built");
    assert_eq!(plan.flags.len(), 1);
    assert_eq!(plan.flags[0].id, 0);
    assert_eq!(plan.flags[0].owner, "p");
    assert_eq!(plan.flags_on_entry(), &[0]);
    assert!(plan.sets.is_empty(), "no statement sets the flag");
    assert!(plan.clears.is_empty(), "the clear belongs to the release");
    assert_eq!(plan.exits.len(), 1);
    assert_eq!(plan.exits[0].point, point("entry", 0));
    assert_eq!(
        plan.exits[0].entries,
        vec![entry("p", ReleaseMode::IfFlag(0))]
    );
    assert_eq!(plan.release_count, 1);
    assert!(!plan.is_empty());

    // A parameter released on every path needs no flag: nothing on entry.
    let mut released = owner_parameter_analysis();
    released.cleanup.clear();
    released.drop_flags.clear();
    released.flags_on_entry.clear();
    let plan = release_plan::plan(&function, &owner_parameter_publication(released))
        .expect("the plan is built");
    assert!(plan.flags_on_entry().is_empty());
    assert!(plan.exits.is_empty());
    assert_eq!(plan.release_count, 0);

    // The 65 common fixtures have no owner parameter: the list stays empty.
    for (source, tag, name) in [(PROBE, "probe", "probe"), (M1, "m1", "m1")] {
        let plan = plan_of(source, tag, name);
        assert!(plan.flags_on_entry().is_empty(), "{tag}");
    }
}

/// A flag set on entry that the analysis did not publish is an error of the
/// compiler: the lowering would store `1` into the slot of another flag.
#[test]
fn a_flag_set_on_entry_that_the_analysis_did_not_publish_is_named() {
    let function = function_with_entry();
    let mut analysis = owner_parameter_analysis();
    analysis.flags_on_entry = vec![7];
    let error = release_plan::plan(&function, &owner_parameter_publication(analysis))
        .expect_err("no flag 7");
    assert_eq!(
        error,
        release_plan::PlanError::NoFlag {
            function: "f".to_owned(),
            flag: 7,
        }
    );
}
