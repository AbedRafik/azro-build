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
    assert_eq!(plan.flags.len(), 2);
    assert_eq!(plan.flags[0].id, 0);
    assert_eq!(plan.flags[0].owner, "o");
    // The flag of `a` is the one of the ladder: the allocations may fail
    // (AZ-0145), and on the error edge of the allocation of `o` the ladder
    // releases `a` under its flag, clear on the error edge of the allocation
    // of `a` itself, where it holds no block.
    assert_eq!(plan.flags[1].id, 1);
    assert_eq!(plan.flags[1].owner, "a");
    assert_eq!(
        ladder_of(&plan),
        Some((
            point("err", 0),
            vec![release_plan::ReleaseEntry {
                clears: Vec::new(),
                ..entry("a", ReleaseMode::IfFlag(1))
            }],
        ))
    );
    // Both sites lie before the terminator of the merge block: `a` always,
    // `o` under flag 0; each clears its flag.
    let sites = at(&plan.sites, &point("b3", 1));
    assert_eq!(
        sites,
        vec![
            release_plan::ReleaseEntry {
                clears: vec![1],
                ..entry("a", ReleaseMode::Always)
            },
            release_plan::ReleaseEntry {
                clears: vec![0],
                ..entry("o", ReleaseMode::IfFlag(0))
            },
        ]
    );
    assert_eq!(plan.sites.len(), 1);
    // The flag of `o` is set after the allocation in the arm, the one of
    // `a` after its allocation; the clear of the site is the clear of its
    // release and is not repeated.
    assert_eq!(plan.sets_at(&point("b1", 2)), &[0]);
    assert_eq!(plan.sets_at(&point("entry", 2)), &[1]);
    assert_eq!(plan.sets.len(), 2);
    assert!(plan.clears.is_empty(), "{:?}", plan.clears);
    // TYPES-12, F6: the tables list the clear of the flag at the site; the
    // entry of the release carries it, the flag stores do not repeat it.
    assert!(plan.assignments.is_empty());
    assert!(plan.exits.is_empty());
    assert_eq!(plan.release_count, 3);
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
            before_raise: None,
            at_terminator: false,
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

/// A8 (C1 of the review VERIFY-64): a site the analysis places at the end of
/// the block of its last use is refused by name when the Typed IR does not
/// confirm that block: no instruction reads or allocates a value of the owner
/// at or before the position, a later instruction of the block uses one, or
/// the block ends the function. Nothing is lowered from a disagreement.
#[test]
fn a_site_at_the_end_of_its_block_that_the_ir_does_not_confirm_is_refused_by_name() {
    let at_terminator = |position: Position| {
        let mut analysis = site_analysis(ReleaseMode::Always);
        analysis.last_use_releases[0].position = position;
        analysis.last_use_releases[0].at_terminator = true;
        analysis
    };
    let read = |pointer: &str, line: u32, column: u32| azro_ir::Instruction {
        result: Some(ValueId::from("t")),
        ty: Some(azro_ir::Type::Int),
        op: azro_ir::Op::MemBlockRead {
            pointer: ValueId::from(pointer),
        },
        loc: azro_ir::SourceLoc::new(line, column),
    };
    let value = "o.1";
    let mut owner = owner("o");
    owner.values = vec![ValueId::from(value)];
    let function =
        |instrs: Vec<azro_ir::Instruction>, term: azro_ir::Terminator| azro_ir::Function {
            name: azro_ir::FnName::from("f"),
            params: Vec::new(),
            result: azro_ir::Type::None,
            loc: None,
            slots: Vec::new(),
            blocks: vec![azro_ir::Block {
                label: Label::from("entry"),
                params: Vec::new(),
                instrs,
                term,
            }],
        };
    let ret = azro_ir::Terminator::Ret {
        value: None,
        loc: azro_ir::SourceLoc::new(3, 1),
    };
    let refuses = |function: &azro_ir::Function, cause: &'static str, what: &str| {
        let explicit = publication(
            "f",
            at_terminator(Position::new(2, 20)),
            vec![statement(point("entry", 0))],
            vec![owner.clone()],
        );
        let error = release_plan::plan(function, &explicit).expect_err(what);
        assert!(
            matches!(
                &error,
                release_plan::PlanError::NoBlockEnd {
                    cause: found,
                    owner,
                    position,
                    ..
                } if *found == cause && owner == "o" && position == "2:20"
            ),
            "{what}: {error}"
        );
        assert!(
            error
                .to_string()
                .contains("released at the end of the block of its last use"),
            "{error}"
        );
    };
    // No instruction reads or allocates a value of the owner at or before
    // the position: the read lies after it.
    refuses(
        &function(vec![read(value, 2, 25)], ret.clone()),
        "the Typed IR holds no read, borrow or allocation of the owner there",
        "a read after the site",
    );
    // A later instruction of the block reads the owner: it is not dead.
    refuses(
        &function(vec![read(value, 2, 12), read(value, 2, 25)], ret.clone()),
        "a later instruction of that block reads or defines a value of the owner",
        "a second read",
    );
    // The block ends the function: no statement that may fail follows it.
    refuses(
        &function(vec![read(value, 2, 12)], ret),
        "that block ends the function instead of reaching the statement that may fail",
        "a block that returns",
    );
    // The block continues after one read: the site is the entry of its
    // terminator.
    let continued = function(
        vec![read(value, 2, 12)],
        azro_ir::Terminator::Jump {
            target: Label::from("next"),
            args: Vec::new(),
            loc: azro_ir::SourceLoc::new(2, 30),
        },
    );
    let explicit = publication(
        "f",
        at_terminator(Position::new(2, 20)),
        vec![statement(point("entry", 0))],
        vec![owner],
    );
    let plan = release_plan::plan(&continued, &explicit).expect("the site is confirmed");
    assert_eq!(plan.sites[0].point, point("entry", 1));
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
fn a_cleanup_of_an_exit_the_lowering_does_not_lower_is_refused() {
    let function = function_with_entry();
    // The two exits that stay refused (AZ-0145, slice 2): a jump that leaves
    // the scope of its source and the return of an error in an ordinary
    // block. The ladder of the block of error handling is lowered
    // (`the_ladder_is_placed_at_the_entry_of_the_error_block`).
    for (exit, kind) in [
        (
            ExitKind::ScopeExit,
            "ScopeExit (an owner still held where the scope it is declared in ends)",
        ),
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
            matches!(&error, release_plan::PlanError::ExitNotLowered { exit, .. } if *exit == kind),
            "{error}"
        );
    }
}

// ----- the ladder of the block of error handling (AZ-0145, slice 2) -----
//
// Each program below holds `fn boom(x: int) -> int: return 1 // x`, which
// fails at run time on the path `x` is 0.

/// Two owners held across a call that may fail: the ladder releases both,
/// unconditionally, and so does the return.
const TWO_OWNERS: &str = "fn boom(x: int) -> int:\n    return 1 // x\n\nfn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
                          own b = alloc int(2)\n    let t = boom(c)\n    \
                          return *a + *b + t\n\n";
/// A path acquired after the first call that may fail (F2, shape (i), of the
/// findings of TYPES-14): `b` holds a value at the second call alone, so the
/// ladder releases it under its drop flag, which no other release reads: the
/// return releases it unconditionally.
const LATE_PATH: &str = "fn boom(x: int) -> int:\n    return 1 // x\n\nfn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
                         let u = boom(c)\n    own b = alloc int(2)\n    let v = boom(1 - c)\n    \
                         return *a + *b + u + v\n\n";
/// An owner released at its last use before the call: the ladder does not
/// name it.
const EARLY_LAST_USE: &str = "fn boom(x: int) -> int:\n    return 1 // x\n\nfn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
                              let t = *a\n    own b = alloc int(2)\n    let v = boom(c)\n    \
                              return t + *b + v\n\n";

/// The position of the statement of line `line` of the published function.
fn statement_at(explicit: &ExplicitFunction, line: usize) -> Position {
    explicit
        .statements
        .iter()
        .find(|statement| statement.start.line == line)
        .map(|statement| statement.start)
        .unwrap_or_else(|| panic!("no statement begins at line {line}"))
}

fn action(place: &str, local: usize, mode: ReleaseMode) -> azro_ownership::CleanupAction {
    azro_ownership::CleanupAction {
        local: azro_ownership::LocalId(local),
        place: place.to_owned(),
        mode,
    }
}

fn cleanup(
    exit: ExitKind,
    position: Position,
    actions: Vec<azro_ownership::CleanupAction>,
) -> Cleanup {
    Cleanup {
        exit,
        point: azro_ownership::Point::new(azro_ownership::BlockId(0), 0),
        position,
        actions,
    }
}

/// An analysis with these tables and nothing else.
fn tables(
    cleanup: Vec<Cleanup>,
    drop_flags: Vec<azro_ownership::DropFlag>,
    last_use_releases: Vec<azro_ownership::LastUseRelease>,
) -> Analysis {
    Analysis {
        cleanup,
        drop_flags,
        last_use_releases,
        ..Analysis::default()
    }
}

/// The Typed IR of `function` translated from `source` with its publication,
/// whose side tables `tables` replaces: what the analysis publishes for a
/// call that may fail, which the translation does not record today (F1 of
/// the findings of BACKEND-66), written here as the fixtures of TYPES-14
/// pin it.
fn published(
    source: &str,
    tag: &str,
    function: &str,
    tables: impl FnOnce(&ExplicitFunction) -> Analysis,
) -> (azro_ir::Function, ExplicitFunction) {
    let mut translated = translated(source, tag);
    let publication = translated
        .explicit
        .remove(function)
        .expect("the function is published");
    let publication = ExplicitFunction {
        analysis: tables(&publication),
        ..publication
    };
    let function = translated
        .module
        .functions
        .into_iter()
        .find(|f| f.name.as_str() == function)
        .expect("the function is in the module");
    (function, publication)
}

/// The point of the entry of the terminator of the `entry` block.
fn terminator_of(function: &azro_ir::Function) -> IrPoint {
    let entry = function
        .blocks
        .iter()
        .find(|block| block.label.as_str() == "entry")
        .expect("the entry block");
    point("entry", entry.instrs.len())
}

#[test]
fn the_ladder_is_placed_at_the_entry_of_the_error_block() {
    let (function, publication) = published(TWO_OWNERS, "two_owners", "hold", |explicit| {
        // The tables of the analysis for this body: the ladder, at the
        // position of the call, and the cleanup of the return.
        tables(
            vec![
                cleanup(
                    ExitKind::ErrorBlock,
                    statement_at(explicit, 7),
                    vec![
                        action("a", 1, ReleaseMode::Always),
                        action("b", 2, ReleaseMode::Always),
                    ],
                ),
                cleanup(
                    ExitKind::Return,
                    statement_at(explicit, 8),
                    vec![
                        action("a", 1, ReleaseMode::Always),
                        action("b", 2, ReleaseMode::Always),
                    ],
                ),
            ],
            Vec::new(),
            Vec::new(),
        )
    });
    let plan = release_plan::plan(&function, &publication).expect("the ladder is lowered");
    let both = vec![
        entry("a", ReleaseMode::Always),
        entry("b", ReleaseMode::Always),
    ];
    // The ladder lies at the entry of the `err` block, whatever the position
    // of its table: the point after the call releases nothing.
    assert_eq!(
        plan.ladder,
        Some(release_plan::ReleasesAt {
            point: point("err", 0),
            entries: both.clone(),
        })
    );
    assert_eq!(
        plan.exits,
        vec![release_plan::ReleasesAt {
            point: terminator_of(&function),
            entries: both.clone(),
        }]
    );
    assert!(plan.sites.is_empty() && plan.flags.is_empty());
    assert!(plan.sets.is_empty() && plan.clears.is_empty());
    assert_eq!(
        plan.release_count, 4,
        "two on the error path, two on the return"
    );
    assert_eq!(plan.ladder_at(&point("err", 0)), both.as_slice());
    assert!(plan.ladder_at(&point("err", 1)).is_empty());
    assert!(plan.ladder_at(&terminator_of(&function)).is_empty());
}

#[test]
fn a_path_acquired_after_a_call_is_released_under_its_flag() {
    let (function, publication) = published(LATE_PATH, "late_path", "hold", |explicit| {
        let allocated = statement_at(explicit, 7);
        let returned = statement_at(explicit, 9);
        // The flag of `b` is read by the ladder alone: the return releases
        // `b` unconditionally and clears it there.
        tables(
            vec![
                cleanup(
                    ExitKind::ErrorBlock,
                    statement_at(explicit, 8),
                    vec![
                        action("a", 1, ReleaseMode::Always),
                        action("b", 2, ReleaseMode::IfFlag(0)),
                    ],
                ),
                cleanup(
                    ExitKind::Return,
                    returned,
                    vec![
                        action("a", 1, ReleaseMode::Always),
                        action("b", 2, ReleaseMode::Always),
                    ],
                ),
            ],
            vec![azro_ownership::DropFlag {
                id: 0,
                local: azro_ownership::LocalId(2),
                place: "b".to_owned(),
                set_at: vec![allocated],
                clear_at: vec![returned],
            }],
            Vec::new(),
        )
    });
    let plan = release_plan::plan(&function, &publication).expect("the ladder is lowered");
    assert_eq!(
        plan.ladder,
        Some(release_plan::ReleasesAt {
            point: point("err", 0),
            entries: vec![
                entry("a", ReleaseMode::Always),
                release_plan::ReleaseEntry {
                    mode: ReleaseMode::IfFlag(0),
                    ..entry("b", ReleaseMode::Always)
                },
            ],
        })
    );
    // The flag is lowered as every flag: set after the allocation of `b`,
    // and cleared by the release of the return that reads no flag.
    assert_eq!(plan.flags.len(), 1);
    assert_eq!(plan.flags[0].id, 0);
    assert_eq!(plan.flags[0].owner, "b");
    let set = plan.sets.keys().cloned().collect::<Vec<_>>();
    let allocated = publication
        .statements
        .iter()
        .find(|statement| statement.start.line == 7)
        .map(|statement| statement.after.clone())
        .expect("the allocation of `b`");
    assert_eq!(set, vec![allocated.clone()]);
    assert_eq!(plan.sets_at(&allocated), &[0]);
    assert!(
        plan.clears.is_empty(),
        "the clear is the one of the release of the return"
    );
    let exits = plan.exits;
    assert_eq!(exits.len(), 1);
    assert_eq!(
        exits[0].entries,
        vec![
            entry("a", ReleaseMode::Always),
            release_plan::ReleaseEntry {
                mode: ReleaseMode::Always,
                clears: vec![0],
                ..entry("b", ReleaseMode::Always)
            },
        ]
    );
    assert_eq!(plan.release_count, 4);
}

#[test]
fn an_owner_released_before_the_call_is_not_in_the_ladder() {
    let (function, publication) = published(EARLY_LAST_USE, "early_last_use", "hold", |explicit| {
        // The site of `a` follows its last read; the ladder and the return
        // name `b` alone.
        tables(
            vec![
                cleanup(
                    ExitKind::ErrorBlock,
                    statement_at(explicit, 8),
                    vec![action("b", 2, ReleaseMode::Always)],
                ),
                cleanup(
                    ExitKind::Return,
                    statement_at(explicit, 9),
                    vec![action("b", 2, ReleaseMode::Always)],
                ),
            ],
            Vec::new(),
            vec![azro_ownership::LastUseRelease {
                local: azro_ownership::LocalId(1),
                place: "a".to_owned(),
                point: azro_ownership::Point::new(azro_ownership::BlockId(0), 5),
                position: statement_at(explicit, 6),
                before_raise: None,
                at_terminator: false,
                mode: ReleaseMode::Always,
            }],
        )
    });
    let plan = release_plan::plan(&function, &publication).expect("the ladder is lowered");
    assert_eq!(plan.sites.len(), 1);
    assert_eq!(plan.sites[0].entries, vec![entry("a", ReleaseMode::Always)]);
    assert_eq!(
        plan.ladder,
        Some(release_plan::ReleasesAt {
            point: point("err", 0),
            entries: vec![entry("b", ReleaseMode::Always)],
        })
    );
    assert_eq!(plan.exits.len(), 1);
    assert_eq!(plan.exits[0].entries, vec![entry("b", ReleaseMode::Always)]);
    assert_eq!(plan.release_count, 3, "the site, the ladder, the return");
}

/// The entries sorted by owner: the analysis lists a ladder in the order of
/// its paths, which the lowering does not depend on.
fn by_owner(mut entries: Vec<release_plan::ReleaseEntry>) -> Vec<release_plan::ReleaseEntry> {
    entries.sort_by(|a, b| a.owner.cmp(&b.owner));
    entries
}

/// The ladder of `plan`: its point and its entries sorted by owner.
fn ladder_of(
    plan: &release_plan::ReleasePlan,
) -> Option<(IrPoint, Vec<release_plan::ReleaseEntry>)> {
    plan.ladder
        .as_ref()
        .map(|ladder| (ladder.point.clone(), by_owner(ladder.entries.clone())))
}

/// The ladder of the three sources, built by the analysis from the source
/// text alone (AZ-0145, slice 3; F2 of the findings of BACKEND-66): the
/// translation records the call in the ownership body, the analysis
/// publishes the error edge and the ladder, and the plan places the ladder at
/// the entry of the `err` block. On the ordinary path every owner is released
/// at its last use, so the plan holds sites and no exit.
#[test]
fn the_ladder_of_the_sources_is_built_from_the_translation() {
    // Two owners held across the call: the ladder releases both under their
    // flags, since each holds nothing on the error edge of its own
    // allocation (AZ-0145, the error edges of an allocation), and the sites
    // of their last uses in the `return` release them unconditionally.
    let plan = plan_of(TWO_OWNERS, "two_owners_source", "hold");
    // An action of the ladder clears no flag: the function returns the
    // error right after it.
    let flagged = |b: usize| {
        by_owner(vec![
            release_plan::ReleaseEntry {
                clears: Vec::new(),
                ..entry("a", ReleaseMode::IfFlag(0))
            },
            release_plan::ReleaseEntry {
                clears: Vec::new(),
                ..entry("b", ReleaseMode::IfFlag(b))
            },
        ])
    };
    assert_eq!(ladder_of(&plan), Some((point("err", 0), flagged(1))));
    assert_eq!(plan.flags.len(), 2, "{plan:?}");
    assert_eq!(plan.flags[0].owner, "a");
    assert_eq!(plan.flags[1].owner, "b");
    assert_eq!(plan.sites.len(), 1, "{plan:?}");
    assert_eq!(
        by_owner(plan.sites[0].entries.clone()),
        by_owner(vec![
            release_plan::ReleaseEntry {
                clears: vec![0],
                ..entry("a", ReleaseMode::Always)
            },
            release_plan::ReleaseEntry {
                clears: vec![1],
                ..entry("b", ReleaseMode::Always)
            },
        ])
    );
    assert!(plan.exits.is_empty(), "{plan:?}");
    // Each flag is set after the allocation of its owner.
    assert_eq!(plan.sets_at(&point("entry", 2)), &[0]);
    assert_eq!(plan.sets_at(&point("entry", 4)), &[1]);
    assert_eq!(plan.sets.len(), 2, "{plan:?}");
    assert!(plan.clears.is_empty(), "{plan:?}");
    assert_eq!(plan.release_count, 4, "{plan:?}");

    // A path acquired after the first call: released by the ladder under its
    // flag, which the site of its last use clears.
    let plan = plan_of(LATE_PATH, "late_path_source", "hold");
    assert_eq!(
        ladder_of(&plan),
        Some((point("err", 0), flagged(1))),
        "{plan:?}"
    );
    assert_eq!(plan.flags.len(), 2, "{plan:?}");
    assert_eq!(plan.flags[0].owner, "a");
    assert_eq!(plan.flags[1].owner, "b");
    assert_eq!(plan.sites.len(), 1, "{plan:?}");
    // The site of each owner clears its flag: the ladder may read it no
    // more.
    assert_eq!(
        by_owner(plan.sites[0].entries.clone()),
        by_owner(vec![
            release_plan::ReleaseEntry {
                clears: vec![0],
                ..entry("a", ReleaseMode::Always)
            },
            release_plan::ReleaseEntry {
                clears: vec![1],
                ..entry("b", ReleaseMode::Always)
            },
        ])
    );
    assert_eq!(plan.sets_at(&point("entry", 2)), &[0]);
    assert_eq!(plan.sets_at(&point("entry", 5)), &[1]);
    assert_eq!(plan.sets.len(), 2, "{plan:?}");
    assert!(plan.clears.is_empty(), "{plan:?}");
    assert_eq!(plan.release_count, 4, "{plan:?}");

    // An owner released before the call: absent from the ladder. The other
    // holds nothing on the error edge of its own allocation: under its flag.
    let plan = plan_of(EARLY_LAST_USE, "early_last_use_source", "hold");
    assert_eq!(
        ladder_of(&plan),
        Some((
            point("err", 0),
            vec![release_plan::ReleaseEntry {
                clears: Vec::new(),
                ..entry("b", ReleaseMode::IfFlag(0))
            }],
        ))
    );
    assert_eq!(plan.sites.len(), 2, "{plan:?}");
    assert_eq!(plan.flags.len(), 1, "{plan:?}");
    assert_eq!(plan.flags[0].owner, "b");
    assert!(plan.exits.is_empty(), "{plan:?}");
    assert_eq!(plan.sets_at(&point("entry", 5)), &[0]);
    assert_eq!(plan.sets.len(), 1, "{plan:?}");
    assert!(plan.clears.is_empty(), "{plan:?}");
    assert_eq!(plan.release_count, 3, "{plan:?}");
}

/// An owner held across a division (AZ-0145, section 3.6, rule 8; V2 of the
/// review VERIFY-57): the translation records the error edge of `/`, `//` and
/// `%` in the ownership body, so the analysis publishes the ladder and the
/// plan places it at the entry of the `err` block, under the flag the
/// allocation sets. Before the event `Division` of `translate.rs`, the plan
/// of these sources held no ladder and no flag: the block that raised
/// returned from the function and the owner leaked.
#[test]
fn the_ladder_of_a_division_is_built_from_the_translation() {
    for division in ["4 / c", "4 // c", "4 % c", "4.0 / c", "4.0 // c", "4.0 % c"] {
        let source = format!(
            "fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    let t = {division}\n    \
             return *a\n\n? hold(2)\n"
        );
        let plan = plan_of(&source, "division_source", "hold");
        assert_eq!(
            ladder_of(&plan),
            Some((
                point("err", 0),
                vec![release_plan::ReleaseEntry {
                    clears: Vec::new(),
                    ..entry("a", ReleaseMode::IfFlag(0))
                }],
            )),
            "{division}: {plan:?}"
        );
        assert_eq!(plan.flags.len(), 1, "{division}: {plan:?}");
        assert_eq!(plan.flags[0].owner, "a", "{division}: {plan:?}");
        // One site on the ordinary path, the last use of `a` in the
        // `return`, which clears the flag; one flag set after the allocation.
        assert_eq!(plan.sites.len(), 1, "{division}: {plan:?}");
        assert_eq!(
            by_owner(plan.sites[0].entries.clone()),
            by_owner(vec![release_plan::ReleaseEntry {
                clears: vec![0],
                ..entry("a", ReleaseMode::Always)
            }]),
            "{division}: {plan:?}"
        );
        assert_eq!(plan.sets.len(), 1, "{division}: {plan:?}");
        assert_eq!(plan.sets.values().flatten().collect::<Vec<_>>(), vec![&0]);
        assert!(plan.clears.is_empty(), "{division}: {plan:?}");
        assert!(plan.exits.is_empty(), "{division}: {plan:?}");
        assert_eq!(plan.release_count, 2, "{division}: {plan:?}");
    }
}

/// A ladder whose `err` block the IR does not hold is refused: the release
/// would never be emitted.
#[test]
fn a_ladder_without_an_error_block_is_an_error_of_the_compiler() {
    // An owner declared and never allocated: the function holds no raising
    // instruction, so its IR has no `err` block.
    let source = "fn hold() mem explicit -> int:\n    own a\n    return 1\n\n";
    let (function, publication) = published(source, "no_call", "hold", |explicit| {
        tables(
            vec![cleanup(
                ExitKind::ErrorBlock,
                statement_at(explicit, 2),
                vec![action("a", 1, ReleaseMode::Always)],
            )],
            Vec::new(),
            Vec::new(),
        )
    });
    let error = release_plan::plan(&function, &publication).expect_err("no err block");
    assert!(
        matches!(&error, release_plan::PlanError::NoPoint { point, .. } if point == "err/0"),
        "{error}"
    );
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

/// A8 (AZ-0145, TYPES-20): a last use of an owner that precedes an operation
/// that may fail of the same source statement is released before that
/// operation, after its read: one site before the raising instruction, no
/// flag and no ladder, where the site of the whole statement stood after the
/// operation and leaked the block on its failure.
#[test]
fn a_last_use_before_a_raising_operation_of_its_statement_is_released_before_it() {
    let head = "fn boom(x: int) -> int:\n    return x\n\nfn hold(c: int) mem explicit -> int:\n    \
                own a = alloc int(1)\n    ";
    for (name, tail) in [
        ("div", "return *a + 4 // c\n\n"),
        ("call", "let t = boom(*a)\n    return t\n\n"),
        ("alloc", "own b = alloc int(*a)\n    return *b\n\n"),
        ("print", "print(*a)\n    return 1\n\n"),
        ("nested", "return 4 // c // *a\n\n"),
        ("nested_call", "return *a // boom(1) // *a\n\n"),
    ] {
        let tag = format!("before_raise_{name}");
        let plan = plan_of(&format!("{head}{tail}? hold(2)\n"), &tag, "hold");
        // `4 // c // *a` and `*a // boom(1) // *a`: the owner is read, then
        // held across the first raising operation (a division, a call), then
        // read again, so the ladder names it under a flag and the site
        // precedes the second raising operation.
        let held_across_first = matches!(name, "nested" | "nested_call");
        assert_eq!(
            usize::from(held_across_first),
            plan.flags.len(),
            "{name}: {plan:?}"
        );
        assert_eq!(plan.ladder.is_some(), held_across_first, "{name}: {plan:?}");
        assert!(plan.exits.is_empty(), "{name}: {plan:?}");
        // The owner has one site; the allocation of another owner keeps
        // that owner's own site, so the count of the plan is not pinned.
        assert_eq!(
            plan.sites
                .iter()
                .filter(|at| at.entries.iter().any(|entry| entry.owner == "a"))
                .count(),
            1,
            "{name}: {plan:?}"
        );
        let site = plan
            .sites
            .iter()
            .find(|at| at.entries.iter().any(|entry| entry.owner == "a"))
            .unwrap_or_else(|| panic!("{name}: {plan:?}"));
        let expected = entry("a", ReleaseMode::Always);
        let expected = if held_across_first {
            release_plan::ReleaseEntry {
                clears: vec![0],
                ..expected
            }
        } else {
            expected
        };
        assert_eq!(site.entries, vec![expected], "{name}");
        let function = translated(&format!("{head}{tail}? hold(2)\n"), &tag)
            .module
            .functions
            .into_iter()
            .find(|f| f.name.as_str() == "hold")
            .expect("`hold`");
        let block = function
            .blocks
            .iter()
            .find(|block| block.label.as_str() == site.point.block)
            .expect("the block of the site");
        assert!(site.point.index < block.instrs.len(), "{name}: {site:?}");
        let raising = &block.instrs[site.point.index].op;
        assert!(
            matches!(
                raising,
                azro_ir::Op::Binary { .. }
                    | azro_ir::Op::Call { .. }
                    | azro_ir::Op::MemBlockAlloc { .. }
                    | azro_ir::Op::Print { .. }
            ),
            "{name}: {raising:?}"
        );
        assert!(
            block.instrs[..site.point.index]
                .iter()
                .any(|instruction| matches!(instruction.op, azro_ir::Op::MemBlockRead { .. })),
            "{name}: the release does not follow the read of the owner"
        );
    }
}

/// A8 (AZ-0145; C1 of the review VERIFY-64): a last use of the owner that
/// precedes, in another block of the ownership body, an operation that may
/// fail: a conditional expression or a short-circuit operand of the statement
/// of the last use, with a division in an arm. The site is the entry of the
/// terminator of the IR block of the last read, before its `br`. Before, the
/// site of the whole statement stood after the join, and the error edge of
/// the division leaked the block (`? hold(1)`: one allocation, no release).
#[test]
fn a_last_use_before_a_raising_operation_of_another_block_is_released_before_the_branch() {
    let head = "fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    ";
    for (name, lines, block, instructions) in [
        (
            "conditional",
            "return *a + (4 // (c - 1) if c > 0 else 1)\n\n",
            "entry",
            5,
        ),
        (
            "short_circuit",
            "return *a + (1 if (c == 0 and 4 // c > 1) else 0)\n\n",
            "entry",
            5,
        ),
        (
            "parenthesised",
            "return *(a) + (4 // (c - 1) if c > 0 else 1)\n\n",
            "entry",
            5,
        ),
        (
            "through_a_reference",
            "let r = &a\n    return *r + (4 // (c - 1) if c > 0 else 1)\n\n",
            "entry",
            6,
        ),
        (
            "borrow_alone",
            "let r = &a\n    return 1 + (4 // c if c > 0 else 1)\n\n",
            "entry",
            6,
        ),
    ] {
        let source = format!("{head}{lines}? hold(1)\n");
        let plan = plan_of(&source, name, "hold");
        assert_eq!(plan.sites.len(), 1, "{name}: {plan:?}");
        assert_eq!(
            at(&plan.sites, &point(block, instructions)),
            vec![entry("a", ReleaseMode::Always)],
            "{name}"
        );
        assert!(plan.flags.is_empty(), "{name}: {plan:?}");
        assert!(plan.ladder.is_none(), "{name}: {plan:?}");
        assert!(plan.exits.is_empty(), "{name}: {plan:?}");
        assert_eq!(plan.release_count, 1, "{name}: {plan:?}");
        // The site is the entry of the terminator of the block of the last
        // read, and that terminator is the branch of the conditional.
        let function = translated(&source, name)
            .module
            .functions
            .into_iter()
            .find(|f| f.name.as_str() == "hold")
            .expect("`hold`");
        let ir_block = function
            .blocks
            .iter()
            .find(|candidate| candidate.label.as_str() == block)
            .expect("the block of the site");
        assert_eq!(instructions, ir_block.instrs.len(), "{name}");
        assert!(
            matches!(ir_block.term, azro_ir::Terminator::Br { .. }),
            "{name}: {:?}",
            ir_block.term
        );
        assert!(
            ir_block.instrs.iter().any(|instruction| {
                matches!(
                    instruction.op,
                    azro_ir::Op::MemBlockRead { .. } | azro_ir::Op::MemBlockBorrow { .. }
                )
            }),
            "{name}: the block holds the last use of the owner"
        );
    }
    // Both arms read the owner and the join divides: one site at the end of
    // each arm, before its jump; before, the two resolved to one release
    // after the division.
    let plan = plan_of(
        "fn hold(c: int, d: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
         return (*a if c else *a) + 4 // d\n\n? hold(1, 1)\n",
        "two_arms",
        "hold",
    );
    assert_eq!(
        at(&plan.sites, &point("b1", 1)),
        vec![entry("a", ReleaseMode::Always)]
    );
    assert_eq!(
        at(&plan.sites, &point("b2", 1)),
        vec![entry("a", ReleaseMode::Always)]
    );
    assert_eq!(plan.sites.len(), 2);
    assert!(plan.flags.is_empty() && plan.ladder.is_none(), "{plan:?}");
    assert_eq!(plan.release_count, 2);
    // The twin without an operation that may fail keeps its site after the
    // join, before the `ret`.
    let plan = plan_of(
        "fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
         return *a + (1 if c > 0 else 2)\n\n? hold(1)\n",
        "no_raise",
        "hold",
    );
    assert_eq!(
        at(&plan.sites, &point("b3", 1)),
        vec![entry("a", ReleaseMode::Always)]
    );
    assert_eq!(plan.sites.len(), 1);
    assert_eq!(plan.release_count, 1);
}

/// AZ-0145 (BACKEND-75; F1 of the findings of BACKEND-73): a last use of an
/// owner inside the statement that allocates a new value of it,
/// `a = alloc int(*a)`. The site of the old block is released before the
/// instruction of that allocation and after the read of the old block; the
/// new block keeps its own site after its last read. Before, the site of the
/// old block stood at the `after` of the statement, after the allocation: the
/// new block was released before its read and released twice, and the first
/// block was never released. A call that precedes the read keeps the old
/// block until it returns: the ladder releases it under the drop flag the
/// release of the site then clears.
#[test]
fn a_last_use_inside_the_statement_that_allocates_into_its_owner_is_released_before_the_allocation()
{
    let head = "fn boom(x: int) -> int:\n    return x\n\nfn hold(c: int) mem explicit -> int:\n    \
                own a = alloc int(1)\n    ";
    // The reassignment of `a`, and whether its statement reads `a` after a
    // call that may fail (`boom(*a)` reads `a` before its call).
    for (name, tail, after_a_call) in [
        ("read", "a = alloc int(*a)\n    return *a\n\n", false),
        ("sum", "a = alloc int(*a + 1)\n    return *a\n\n", false),
        (
            "read_then_other",
            "a = alloc int(*a + c)\n    return *a\n\n",
            false,
        ),
        (
            "other_then_read",
            "a = alloc int(c + *a)\n    return *a\n\n",
            false,
        ),
        ("call", "a = alloc int(boom(*a))\n    return *a\n\n", false),
        (
            "call_then_read",
            "a = alloc int(boom(1) + *a)\n    return *a\n\n",
            true,
        ),
    ] {
        let source = format!("{head}{tail}? hold(2)\n");
        let tag = format!("inside_definition_{name}");
        let plan = plan_of(&source, &tag, "hold");
        let sites_of_a: Vec<&release_plan::ReleasesAt> = plan
            .sites
            .iter()
            .filter(|at| at.entries.iter().any(|entry| entry.owner == "a"))
            .collect();
        assert_eq!(sites_of_a.len(), 2, "{name}: {plan:?}");
        let (old, new) = (sites_of_a[0], sites_of_a[1]);
        let expected = |clears: Vec<usize>| release_plan::ReleaseEntry {
            clears,
            ..entry("a", ReleaseMode::Always)
        };
        let clears = if after_a_call { vec![0] } else { Vec::new() };
        assert_eq!(old.entries, vec![expected(clears.clone())], "{name}");
        assert_eq!(new.entries, vec![expected(clears)], "{name}");
        assert_eq!(
            plan.flags.len(),
            usize::from(after_a_call),
            "{name}: {plan:?}"
        );
        assert_eq!(plan.ladder.is_some(), after_a_call, "{name}: {plan:?}");
        assert!(
            plan.assignments.is_empty(),
            "{name}: the statement publishes no second release: {plan:?}"
        );
        assert!(plan.exits.is_empty(), "{name}: {plan:?}");
        assert_eq!(
            plan.release_count,
            2 + usize::from(after_a_call),
            "{name}: {plan:?}"
        );
        let function = translated(&source, &tag)
            .module
            .functions
            .into_iter()
            .find(|f| f.name.as_str() == "hold")
            .expect("`hold`");
        let [first, last] = [
            &plan.owners[0].values[0],
            plan.owners[0].values.last().expect("two values of `a`"),
        ];
        let block = function
            .blocks
            .iter()
            .find(|block| block.label.as_str() == old.point.block)
            .expect("the block of the site of the old block");
        let is_alloc_of = |instruction: &azro_ir::Instruction, value: &ValueId| {
            matches!(instruction.op, azro_ir::Op::MemBlockAlloc { .. })
                && instruction.result.as_ref() == Some(value)
        };
        let reads = |instruction: &azro_ir::Instruction, value: &ValueId| matches!(&instruction.op, azro_ir::Op::MemBlockRead { pointer } if pointer == value);
        let at = &block.instrs[old.point.index];
        if name == "call" {
            // A8: the release precedes the call that follows the read.
            assert!(matches!(at.op, azro_ir::Op::Call { .. }), "{name}: {at:?}");
        } else {
            // The release precedes the instruction of the allocation of the
            // new block.
            assert!(
                is_alloc_of(at, last),
                "{name}: {:?} at {:?}",
                at.op,
                old.point
            );
        }
        // The read of the old block precedes the release.
        assert!(
            block.instrs[..old.point.index]
                .iter()
                .any(|i| reads(i, first)),
            "{name}: the release does not follow the read of the old block"
        );
        // The allocation of the new block comes after the release of the old
        // one, and the second site follows the read of the new block.
        let allocation = block
            .instrs
            .iter()
            .position(|i| is_alloc_of(i, last))
            .expect("the allocation of the new block");
        assert!(old.point.index <= allocation, "{name}: {}", old.point.index);
        let new_block = function
            .blocks
            .iter()
            .find(|block| block.label.as_str() == new.point.block)
            .expect("the block of the site of the new block");
        assert!(
            new_block.instrs[allocation..new.point.index]
                .iter()
                .any(|i| reads(i, last)),
            "{name}: the second site does not follow the read of the new block"
        );
    }

    // A last use in an earlier statement keeps the `after` of that
    // statement: the reassignment of the next statement releases nothing
    // more.
    let source =
        format!("{head}let t = *a\n    a = alloc int(5)\n    return t + *a\n\n? hold(2)\n");
    let plan = plan_of(&source, "inside_definition_earlier", "hold");
    assert_eq!(plan.sites.len(), 2, "{plan:?}");
    let old = &plan.sites[0];
    assert_eq!(old.entries, vec![entry("a", ReleaseMode::Always)]);
    let function = translated(&source, "inside_definition_earlier")
        .module
        .functions
        .into_iter()
        .find(|f| f.name.as_str() == "hold")
        .expect("`hold`");
    let block = &function.blocks[0];
    assert!(
        !matches!(
            block.instrs[old.point.index].op,
            azro_ir::Op::MemBlockAlloc { .. }
        ),
        "the release of the old block follows the `let`, before the next statement: {:?}",
        old.point
    );
    let last = plan.owners[0].values.last().expect("two values of `a`");
    let allocation = block
        .instrs
        .iter()
        .position(|i| {
            matches!(i.op, azro_ir::Op::MemBlockAlloc { .. }) && i.result.as_ref() == Some(last)
        })
        .expect("the second allocation");
    assert!(old.point.index < allocation, "{:?} {allocation}", old.point);
}

/// AZ-0145 (BACKEND-75): a site whose last use lies inside the statement
/// that allocates a new value of its owner is refused by name when the rest
/// of the block reads a former value of the owner after that allocation: the
/// release placed before the allocation would free the block that read needs.
#[test]
fn a_former_value_read_after_the_allocation_of_its_owner_is_refused_by_name() {
    let mut owner = owner("a");
    owner.values = vec![ValueId::from("a.1"), ValueId::from("a.2")];
    // One site of `a` at `2:10`, inside the statement of the allocation.
    let site = || {
        let mut analysis = Analysis::default();
        analysis
            .last_use_releases
            .push(azro_ownership::LastUseRelease {
                local: azro_ownership::LocalId(0),
                place: "a".to_owned(),
                point: azro_ownership::Point::new(azro_ownership::BlockId(0), 1),
                position: Position::new(2, 10),
                mode: ReleaseMode::Always,
                before_raise: None,
                at_terminator: false,
            });
        analysis
    };
    let publication = |after: usize, analysis: Analysis| {
        publication(
            "f",
            analysis,
            // The statement spans the whole line 2 and ends after its two
            // or three instructions.
            vec![StatementPoint {
                start: Position::new(2, 5),
                end: Position::new(2, 30),
                at: point("entry", 0),
                after: point("entry", after),
            }],
            vec![owner.clone()],
        )
    };
    let function = |instrs: Vec<azro_ir::Instruction>| azro_ir::Function {
        name: azro_ir::FnName::from("f"),
        params: Vec::new(),
        result: azro_ir::Type::None,
        loc: None,
        slots: Vec::new(),
        blocks: vec![azro_ir::Block {
            label: Label::from("entry"),
            params: Vec::new(),
            instrs,
            term: azro_ir::Terminator::Ret {
                value: None,
                loc: azro_ir::SourceLoc::new(3, 1),
            },
        }],
    };
    // The read of the old block, the allocation of the new one, then a read
    // of the old one: refused.
    let instrs = vec![
        mem_read("t", "a.1", 2, 12),
        mem_alloc("a.2", "t", 2, 5),
        mem_read("u", "a.1", 2, 20),
    ];
    let analysis = site();
    let error = release_plan::plan(&function(instrs), &publication(3, analysis))
        .expect_err("a read of the former block after its release");
    assert_eq!(
        error,
        release_plan::PlanError::ReadAfterAllocation {
            function: "f".to_owned(),
            position: "2:10".to_owned(),
            owner: "a".to_owned(),
        }
    );
    assert!(
        error
            .to_string()
            .contains("reads its former block after that allocation"),
        "{error}"
    );
    // Without that read the site moves before the allocation.
    let instrs = vec![mem_read("t", "a.1", 2, 12), mem_alloc("a.2", "t", 2, 5)];
    let plan = release_plan::plan(&function(instrs), &publication(2, site()))
        .expect("the site precedes the allocation");
    assert_eq!(plan.sites.len(), 1);
    assert_eq!(plan.sites[0].point, point("entry", 1));
}

/// A `mem.block.read` of `pointer` into `result`, at `line:column`, for the
/// functions built by hand.
fn mem_read(result: &str, pointer: &str, line: u32, column: u32) -> azro_ir::Instruction {
    azro_ir::Instruction {
        result: Some(ValueId::from(result)),
        ty: Some(azro_ir::Type::Int),
        op: azro_ir::Op::MemBlockRead {
            pointer: ValueId::from(pointer),
        },
        loc: azro_ir::SourceLoc::new(line, column),
    }
}

/// A `mem.block.alloc` of `value` into `result`, a block of `int`, at
/// `line:column`, for the functions built by hand.
fn mem_alloc(result: &str, value: &str, line: u32, column: u32) -> azro_ir::Instruction {
    azro_ir::Instruction {
        result: Some(ValueId::from(result)),
        ty: Some(azro_ir::Type::Own {
            element: Box::new(azro_ir::Type::Int),
            align: 8,
        }),
        op: azro_ir::Op::MemBlockAlloc {
            value: ValueId::from(value),
            align: 8,
        },
        loc: azro_ir::SourceLoc::new(line, column),
    }
}

/// The bodies of `hold` where the shapes of F1 of the review VERIFY-71 begin
/// (AZ-0145, BACKEND-76): `boom`, then one owner or two.
const F1_ONE_OWNER: &str = "fn boom(x: int) -> int:\n    return x\n\nfn hold(c: int) mem explicit -> int:\n    \
                           own a = alloc int(1)\n    ";
const F1_TWO_OWNERS: &str = "fn boom(x: int) -> int:\n    return x\n\nfn hold(c: int) mem explicit -> int:\n    \
                            own a = alloc int(1)\n    own b = alloc int(2)\n    ";

/// An entry of the shapes: the owner, released unconditionally, clearing the
/// flags listed.
fn always(owner: &str, clears: &[usize]) -> release_plan::ReleaseEntry {
    release_plan::ReleaseEntry {
        clears: clears.to_vec(),
        ..entry(owner, ReleaseMode::Always)
    }
}

/// The ladder of the shapes with two owners: `a` under its drop flag 0, the
/// owner held when the allocation of `b` may fail.
fn ladder_of_a() -> Option<release_plan::ReleasesAt> {
    Some(release_plan::ReleasesAt {
        point: point("err", 0),
        entries: vec![release_plan::ReleaseEntry {
            owner: "a".to_owned(),
            element: azro_ir::Type::Int,
            align: 8,
            mode: ReleaseMode::IfFlag(0),
            clears: Vec::new(),
        }],
    })
}

/// Whether the plan of `function`, whose ordinary block is `entry`, releases
/// each block of `owner` exactly once (AZ-0145, BACKEND-76): its ordinary path
/// holds as many releases of the owner as the Typed IR holds allocations of its
/// values, and, in the order of the blocks, the release of each runs after the
/// instruction that allocates it, before the one that allocates the next, and
/// after every read of it.
fn each_block_released_once(
    function: &azro_ir::Function,
    plan: &release_plan::ReleasePlan,
    owner: &str,
) {
    let values = &plan
        .owners
        .iter()
        .find(|candidate| candidate.name == owner)
        .expect("an owner of the plan")
        .values;
    let block = &function.blocks[0];
    assert_eq!(block.label.as_str(), "entry", "{plan:?}");
    assert!(
        function.blocks[1..]
            .iter()
            .all(|block| block.label.as_str() == "err"),
        "one ordinary block: {:?}",
        function.blocks
    );
    let allocates = |instruction: &azro_ir::Instruction, value: &ValueId| {
        matches!(instruction.op, azro_ir::Op::MemBlockAlloc { .. })
            && instruction.result.as_ref() == Some(value)
    };
    let reads = |instruction: &azro_ir::Instruction, value: &ValueId| matches!(&instruction.op, azro_ir::Op::MemBlockRead { pointer } if pointer == value);
    let allocation_of = |value: &ValueId| {
        block
            .instrs
            .iter()
            .position(|instruction| allocates(instruction, value))
            .expect("the block is allocated in the function")
    };
    let mut releases: Vec<usize> = plan
        .sites
        .iter()
        .chain(&plan.assignments)
        .chain(&plan.exits)
        .filter(|at| at.point.block == "entry")
        .filter(|at| at.entries.iter().any(|entry| entry.owner == owner))
        .map(|at| at.point.index)
        .collect();
    releases.sort_unstable();
    assert_eq!(
        releases.len(),
        values.len(),
        "each block of `{owner}` is released once on the ordinary path: {plan:?}"
    );
    for (k, value) in values.iter().enumerate() {
        let allocated = allocation_of(value);
        let release = releases[k];
        let replaced = values.get(k + 1).map_or(block.instrs.len(), allocation_of);
        assert!(
            allocated < release && release <= replaced,
            "`{owner}`, block {k}: allocated at {allocated}, released at {release}, \
             replaced at {replaced}: {plan:?}"
        );
        assert!(
            block.instrs[release..]
                .iter()
                .all(|instruction| !reads(instruction, value)),
            "`{owner}`, block {k} is read after its release at {release}: {plan:?}"
        );
    }
}

/// A shape of F1 of the review VERIFY-71 (AZ-0145, BACKEND-76): `tail` completes
/// the body of `hold` that `head` begins. The plan is built without a refusal
/// and its sites are `expected`, in order: the index of the point in `entry`
/// and the entries of its release. Every owner releases each of its blocks
/// once ([`each_block_released_once`]); the plan publishes no assignment
/// release and no exit. The plan comes back for what the shape adds.
fn f1_shape(
    tag: &str,
    head: &str,
    tail: &str,
    expected: &[(usize, Vec<release_plan::ReleaseEntry>)],
) -> release_plan::ReleasePlan {
    let source = format!("{head}{tail}? hold(2)\n");
    let plan = plan_of(&source, tag, "hold");
    let expected: Vec<release_plan::ReleasesAt> = expected
        .iter()
        .map(|(index, entries)| release_plan::ReleasesAt {
            point: point("entry", *index),
            entries: entries.clone(),
        })
        .collect();
    assert_eq!(plan.sites, expected, "{tag}");
    assert!(plan.assignments.is_empty(), "{tag}: {plan:?}");
    assert!(plan.exits.is_empty(), "{tag}: {plan:?}");
    let function = translated(&source, tag)
        .module
        .functions
        .into_iter()
        .find(|f| f.name.as_str() == "hold")
        .expect("`hold`");
    for owner in &plan.owners {
        each_block_released_once(&function, &plan, &owner.name);
    }
    plan
}

/// AZ-0145 (BACKEND-76; F1 of the review VERIFY-71): a plain reassignment of
/// an owner, `a = alloc int(c)`. The first block is never read: its site is the
/// statement that defines it, and the plan releases it after that statement,
/// before the reassignment. The site carries the position of the allocation
/// that defines the block, so it does not move before that allocation, and the
/// read of the second block after the reassignment is not a read of a former
/// block. Before the repair the program was refused by a false
/// `ReadAfterAllocation`.
#[test]
fn a_plain_reassignment_releases_the_first_block_after_its_definition() {
    let plan = f1_shape(
        "f1_plain_c",
        F1_ONE_OWNER,
        "a = alloc int(c)\n    return *a\n\n",
        &[(2, vec![always("a", &[])]), (4, vec![always("a", &[])])],
    );
    assert_eq!(
        (plan.flags.len(), plan.ladder.is_some(), plan.release_count),
        (0, false, 2),
        "{plan:?}"
    );
}

/// AZ-0145 (BACKEND-76; F1 of the review VERIFY-71): the plain reassignment of
/// a constant, `a = alloc int(2)`: the first block after its definition, the
/// second after its read.
#[test]
fn a_plain_reassignment_of_a_constant_releases_the_first_block_after_its_definition() {
    let plan = f1_shape(
        "f1_plain_constant",
        F1_ONE_OWNER,
        "a = alloc int(2)\n    return *a\n\n",
        &[(2, vec![always("a", &[])]), (5, vec![always("a", &[])])],
    );
    assert_eq!(
        (plan.flags.len(), plan.ladder.is_some(), plan.release_count),
        (0, false, 2),
        "{plan:?}"
    );
}

/// AZ-0145 (BACKEND-76; F1 of the review VERIFY-71): a reassignment from a read
/// of the owner, then a plain one. The read releases the first block before the
/// allocation of the second; the second is never read and is released after its
/// definition, before the third allocation; the third is released after its
/// read. The read of the third block after the second allocation is not a read
/// of a former block.
#[test]
fn a_reassignment_from_a_read_then_a_plain_one_releases_each_block_once() {
    let plan = f1_shape(
        "f1_read_then_plain",
        F1_ONE_OWNER,
        "a = alloc int(*a)\n    a = alloc int(c)\n    return *a\n\n",
        &[
            (3, vec![always("a", &[])]),
            (4, vec![always("a", &[])]),
            (6, vec![always("a", &[])]),
        ],
    );
    assert_eq!(
        (plan.flags.len(), plan.ladder.is_some(), plan.release_count),
        (0, false, 3),
        "{plan:?}"
    );
}

/// AZ-0145 (BACKEND-76; F1 of the review VERIFY-71): the reverse, a plain
/// reassignment then one from a read of the owner: the first block after its
/// definition, the second before the allocation that follows its read.
#[test]
fn a_plain_reassignment_then_one_from_a_read_releases_each_block_once() {
    let plan = f1_shape(
        "f1_plain_then_read",
        F1_ONE_OWNER,
        "a = alloc int(c)\n    a = alloc int(*a)\n    return *a\n\n",
        &[
            (2, vec![always("a", &[])]),
            (4, vec![always("a", &[])]),
            (6, vec![always("a", &[])]),
        ],
    );
    assert_eq!(
        (plan.flags.len(), plan.ladder.is_some(), plan.release_count),
        (0, false, 3),
        "{plan:?}"
    );
}

/// AZ-0145 (BACKEND-76; F1 of the review VERIFY-71): two reassignments from a
/// read of the owner. Each site lies after the read of its block and before the
/// allocation of the next; the read of that next block after the allocation
/// refused the plan before the repair.
#[test]
fn two_reassignments_from_a_read_of_the_owner_release_each_block_once() {
    let plan = f1_shape(
        "f1_read_twice",
        F1_ONE_OWNER,
        "a = alloc int(*a)\n    a = alloc int(*a)\n    return *a\n\n",
        &[
            (3, vec![always("a", &[])]),
            (5, vec![always("a", &[])]),
            (7, vec![always("a", &[])]),
        ],
    );
    assert_eq!(
        (plan.flags.len(), plan.ladder.is_some(), plan.release_count),
        (0, false, 3),
        "{plan:?}"
    );
}

/// AZ-0145 (BACKEND-76; F1 of the review VERIFY-71): `b` reassigned while `a`
/// is held. The first block of `b` is released after its definition, before the
/// reassignment; both owners are released after their last read; the ladder
/// releases `a` under its drop flag on the error edge of the reassignment.
#[test]
fn a_reassignment_of_one_owner_while_another_is_held_releases_each_block_once() {
    let tag = "f1_two_owners_b";
    let plan = f1_shape(
        tag,
        F1_TWO_OWNERS,
        "b = alloc int(c)\n    return *a + *b\n\n",
        &[
            (4, vec![always("b", &[])]),
            (8, vec![always("a", &[0]), always("b", &[])]),
        ],
    );
    assert_eq!(
        (plan.flags.len(), plan.ladder.clone(), plan.release_count),
        (1, ladder_of_a(), 4),
        "{tag}: {plan:?}"
    );
}

/// AZ-0145 (BACKEND-76; F1 of the review VERIFY-71): `a = alloc int(*b)`, then
/// `b = alloc int(*a)`. The first block of `a` is released before the
/// allocation of the statement that reads `b`, which may fail (A8); the first
/// block of `b` after its read, before the allocation of `a`; both second
/// blocks after their last read.
#[test]
fn two_owners_each_reassigned_from_a_read_of_the_other_release_each_block_once() {
    let tag = "f1_swap";
    let plan = f1_shape(
        tag,
        F1_TWO_OWNERS,
        "a = alloc int(*b)\n    b = alloc int(*a)\n    return *a + *b\n\n",
        &[
            (3, vec![always("a", &[0])]),
            (5, vec![always("b", &[])]),
            (11, vec![always("a", &[0]), always("b", &[])]),
        ],
    );
    assert_eq!(
        (plan.flags.len(), plan.ladder.clone(), plan.release_count),
        (1, ladder_of_a(), 5),
        "{tag}: {plan:?}"
    );
}

/// AZ-0145 (BACKEND-76; F1 of the review VERIFY-71): `a = alloc int(*a)`, then
/// `b = alloc int(*a)`. At one point, before the allocation of the statement
/// that reads `a`, the first block of `a` is released after its read and the
/// first block of `b`, never read, after its definition.
#[test]
fn an_owner_reassigned_from_a_read_of_itself_then_another_from_a_read_of_it_releases_each_block_once()
 {
    let tag = "f1_read_into_b";
    let plan = f1_shape(
        tag,
        F1_TWO_OWNERS,
        "a = alloc int(*a)\n    b = alloc int(*a)\n    return *a + *b\n\n",
        &[
            (5, vec![always("b", &[]), always("a", &[0])]),
            (11, vec![always("a", &[0]), always("b", &[])]),
        ],
    );
    assert_eq!(
        (plan.flags.len(), plan.ladder.clone(), plan.release_count),
        (1, ladder_of_a(), 5),
        "{tag}: {plan:?}"
    );
}

/// AZ-0145 (BACKEND-76; F1 of the review VERIFY-71): a reassignment from a read
/// of the owner, a call that may fail, then a reassignment from the result. The
/// first block is released before the second allocation; the second, never
/// read, before the call, which the ladder then finds nothing held across; the
/// third after its read.
#[test]
fn a_reassignment_from_a_read_then_a_call_then_a_reassignment_releases_each_block_once() {
    let tag = "f1_call_between";
    let plan = f1_shape(
        tag,
        F1_ONE_OWNER,
        "a = alloc int(*a)\n    x = boom(c)\n    a = alloc int(x)\n    return *a\n\n",
        &[
            (3, vec![always("a", &[])]),
            (4, vec![always("a", &[])]),
            (7, vec![always("a", &[])]),
        ],
    );
    assert_eq!(
        (plan.flags.len(), plan.ladder.is_some(), plan.release_count),
        (0, false, 3),
        "{tag}: {plan:?}"
    );
}

/// AZ-0145 (BACKEND-76; F1 of the review VERIFY-71): a plain reassignment, then
/// `return boom(*a)`. The first block is released after its definition; the
/// second after its read and before the call, which may fail (A8).
#[test]
fn a_plain_reassignment_then_a_return_that_calls_releases_each_block_once() {
    let plan = f1_shape(
        "f1_return_boom",
        F1_ONE_OWNER,
        "a = alloc int(c)\n    return boom(*a)\n\n",
        &[(2, vec![always("a", &[])]), (4, vec![always("a", &[])])],
    );
    assert_eq!(
        (plan.flags.len(), plan.ladder.is_some(), plan.release_count),
        (0, false, 2),
        "{plan:?}"
    );
}

/// AZ-0145 (BACKEND-76; F1 of the review VERIFY-71): the refusal of a site whose
/// last use is a read inside the statement that allocates into its owner stands
/// for a real read of a former block after that allocation. A former block is
/// one allocated before the allocation instruction: the value a later
/// allocation of the block defines is read after it as the new block, and the
/// site moves. A site at the position of the allocation is the release of the
/// block that allocation defines: it does not move, whatever follows.
#[test]
fn a_former_block_read_after_the_allocation_stays_refused_while_a_new_block_does_not() {
    let mut owner = owner("a");
    owner.values = vec![
        ValueId::from("a.1"),
        ValueId::from("a.2"),
        ValueId::from("a.3"),
    ];
    // One site of `a` at `position`, inside the statement of the allocation.
    let site = |position: Position| {
        let mut analysis = Analysis::default();
        analysis
            .last_use_releases
            .push(azro_ownership::LastUseRelease {
                local: azro_ownership::LocalId(0),
                place: "a".to_owned(),
                point: azro_ownership::Point::new(azro_ownership::BlockId(0), 1),
                position,
                mode: ReleaseMode::Always,
                before_raise: None,
                at_terminator: false,
            });
        analysis
    };
    // The statement spans line 2 and ends after the instructions of the block.
    let publication = |after: usize, analysis: Analysis| {
        publication(
            "f",
            analysis,
            vec![StatementPoint {
                start: Position::new(2, 5),
                end: Position::new(2, 40),
                at: point("entry", 1),
                after: point("entry", after),
            }],
            vec![owner.clone()],
        )
    };
    let function = |instrs: Vec<azro_ir::Instruction>| azro_ir::Function {
        name: azro_ir::FnName::from("f"),
        params: Vec::new(),
        result: azro_ir::Type::None,
        loc: None,
        slots: Vec::new(),
        blocks: vec![azro_ir::Block {
            label: Label::from("entry"),
            params: Vec::new(),
            instrs,
            term: azro_ir::Terminator::Ret {
                value: None,
                loc: azro_ir::SourceLoc::new(3, 1),
            },
        }],
    };
    let released = |index: usize| release_plan::ReleasesAt {
        point: point("entry", index),
        entries: vec![always("a", &[])],
    };
    let read_site = Position::new(2, 10);
    // The read of the first block, the allocation of the second, then a read
    // of the first: refused, as before.
    let instrs = vec![
        mem_alloc("a.1", "k", 1, 9),
        mem_read("t", "a.1", 2, 12),
        mem_alloc("a.2", "t", 2, 5),
        mem_read("u", "a.1", 2, 20),
    ];
    let error = release_plan::plan(&function(instrs), &publication(4, site(read_site)))
        .expect_err("a read of the former block after its release");
    assert_eq!(
        error,
        release_plan::PlanError::ReadAfterAllocation {
            function: "f".to_owned(),
            position: "2:10".to_owned(),
            owner: "a".to_owned(),
        }
    );
    // The read after the allocation reads the block a later allocation
    // defines: not a former block, and the site moves before the allocation.
    let instrs = vec![
        mem_alloc("a.1", "k", 1, 9),
        mem_read("t", "a.1", 2, 12),
        mem_alloc("a.2", "t", 2, 5),
        mem_alloc("a.3", "u", 2, 25),
        mem_read("w", "a.3", 2, 33),
    ];
    let plan = release_plan::plan(&function(instrs), &publication(5, site(read_site)))
        .expect("the new block is not a former one");
    assert_eq!(plan.sites, vec![released(2)], "{plan:?}");
    // The site sits at the position of the allocation: the release of the
    // block it defines, after its statement, even though a read follows.
    let instrs = vec![
        mem_alloc("a.1", "k", 1, 9),
        mem_alloc("a.2", "u", 2, 5),
        mem_read("w", "a.2", 2, 20),
    ];
    let plan = release_plan::plan(
        &function(instrs),
        &publication(3, site(Position::new(2, 5))),
    )
    .expect("the site of the definition stands");
    assert_eq!(plan.sites, vec![released(3)], "{plan:?}");
}

// The release of a built value at its last use, on every path (AZ-0099,
// slice 4f): one test per form of the inventory, through the plan alone.

/// The functions of `source`, by name, after the translation.
fn translated_functions(source: &str) -> Vec<azro_ir::Function> {
    let module = azro_parser::parse(source).expect("the source parses");
    let translated =
        azro_verify_pipeline::translate_module_with_ownership(&module, "program", source)
            .expect("the source translates");
    translated.module.functions
}

/// The release points of the last use in `function` of `source`: `(the
/// block, the index of the instruction they precede, the operation of each
/// maker)`, in the order of the positions.
fn last_use(source: &str, function: &str) -> Vec<(String, usize, Vec<String>)> {
    let functions = translated_functions(source);
    let function = functions
        .iter()
        .find(|candidate| candidate.name.as_str() == function)
        .unwrap_or_else(|| panic!("no function {function}"));
    let plan = release_plan::last_use_releases(function);
    let name_of = |maker: &str| {
        let instruction = function
            .blocks
            .iter()
            .flat_map(|block| &block.instrs)
            .find(|instruction| {
                instruction
                    .result
                    .as_ref()
                    .is_some_and(|result| result.as_str() == maker)
            })
            .unwrap_or_else(|| panic!("{maker} names no instruction"));
        format!("{:?}", instruction.op)
            .split([' ', '('])
            .next()
            .unwrap_or_default()
            .to_owned()
    };
    plan.positions()
        .map(|(position, makers)| {
            // `@<function>/<block>/<index>`.
            let mut parts = position.trim_start_matches('@').split('/');
            let _ = parts.next().unwrap_or_default();
            let block = parts.next().unwrap_or_default().to_owned();
            let index: usize = parts.next().unwrap_or_default().parse().expect("an index");
            (
                block,
                index,
                makers.iter().map(|maker| name_of(maker)).collect(),
            )
        })
        .collect()
}

/// The function `fn f(c) -> int` holding `value` then reading it in one arm
/// of a conditional on `c`: its one maker is released after the read in that
/// arm and on entry of the other arm, which reads nothing of it.
fn two_arms(value: &str, op: &str) {
    let source = format!(
        "fn f(c) -> int\n    let v = {value}\n    if c\n        ? v\n    return 0\n? f(1)\n"
    );
    let released = last_use(&source, "f");
    assert_eq!(released.len(), 2, "{released:?}");
    assert!(
        released
            .iter()
            .all(|(_, _, makers)| makers == &[op.to_owned()]),
        "{released:?}"
    );
    assert!(
        released.iter().any(|(_, index, _)| *index == 0)
            && released.iter().any(|(_, index, _)| *index == 1),
        "{released:?}"
    );
}

#[test]
fn a_list_literal_is_released_at_its_last_use_on_each_arm() {
    two_arms("[1, 2]", "ListNew");
}

#[test]
fn a_dict_literal_is_released_at_its_last_use_on_each_arm() {
    two_arms("{'a': 1}", "DictNew");
}

#[test]
fn a_concatenation_is_released_at_its_last_use_on_each_arm() {
    two_arms("\"a\" + \"b\"", "DynBinop");
}

#[test]
fn a_call_that_returns_a_built_value_is_released_at_its_last_use_on_each_arm() {
    let source = "fn make(n)\n    return [n]\nfn f(c) -> int\n    let v = make(1)\n    if c\n        ? v\n    \
                  return 0\n? f(1)\n";
    let released = last_use(source, "f");
    assert_eq!(released.len(), 2, "{released:?}");
    assert!(
        released
            .iter()
            .all(|(_, _, makers)| makers == &["Call".to_owned()]),
        "{released:?}"
    );
}

#[test]
fn the_text_of_a_part_of_an_interpolation_is_released_after_its_read_and_the_result_on_each_arm() {
    let source =
        "fn f(n) -> int\n    let v = $\"n=$n!\"\n    if n\n        ? v\n    return 0\n? f(1)\n";
    let released = last_use(source, "f");
    // The text of the part is released right after the concatenation that
    // reads it, in the block that made it; the result on entry of the arm
    // that does not read it.
    assert!(
        released
            .iter()
            .any(|(block, _, makers)| block == "entry" && makers == &["ValueText".to_owned()])
            && released.iter().any(|(_, index, _)| *index == 0),
        "{released:?}"
    );
}

#[test]
fn a_local_of_a_built_kind_read_in_a_loop_is_released_after_its_read_on_every_iteration() {
    let source = "fn f(xs: list) -> int\n    for s in xs\n        ? s\n    return 0\n? f([1, 2])\n";
    let released = last_use(source, "f");
    assert_eq!(released.len(), 1, "{released:?}");
    assert!(released[0].2 == ["ListGet".to_owned()], "{released:?}");
    assert!(
        released[0].1 >= 4,
        "after the read of the body: {released:?}"
    );
}

#[test]
fn a_value_left_dead_by_a_break_is_released_on_the_path_of_the_break_and_on_the_other() {
    let source = "fn f(xs: list) -> int\n    let n = 0\n    for x in xs\n        let ys = [x]\n        \
                  if n > 1\n            break\n        ? ys\n        n = n + 1\n    return 0\n? f([1, 0])\n";
    let released = last_use(source, "f");
    let literal: Vec<_> = released
        .iter()
        .filter(|(_, _, makers)| makers == &["ListNew".to_owned()])
        .collect();
    assert_eq!(literal.len(), 2, "{released:?}");
    assert!(
        literal.iter().any(|(_, index, _)| *index == 0),
        "the block of the break: {released:?}"
    );
}

#[test]
fn a_value_a_catch_block_reads_stays_rooted_until_that_read() {
    let source = "fn boom()\n    ? 1 // 0\nfn f() -> int\n    let xs = [1, 2]\n    try\n        boom()\n    \
                  catch e\n        ? xs\n    return 0\n? f()\n";
    let released = last_use(source, "f");
    let list: Vec<_> = released
        .iter()
        .filter(|(_, _, makers)| makers.contains(&"ListNew".to_owned()))
        .collect();
    // Released after the guarded call on the normal path (the call is the
    // instruction 5 of `entry`) and after the read of the catch block (its
    // instruction 2), never before either.
    assert_eq!(list.len(), 2, "{released:?}");
    assert!(
        list.iter()
            .any(|(block, index, _)| block == "entry" && *index >= 6)
            && list
                .iter()
                .any(|(block, index, _)| block == "b1" && *index == 3),
        "{released:?}"
    );
    // The rule of the temporaries of the module body shares the liveness:
    // the list the catch block reads is no temporary. Before, it was named.
    let body = "fn boom()\n    ? 1 // 0\nlet xs = [1, 2]\ntry\n    boom()\ncatch e\n    ? xs\n? \"after\"\n";
    let module = translated_functions(body)
        .into_iter()
        .find(|function| function.name.as_str() == "module")
        .expect("the module body");
    let temporaries = release_plan::temporary_releases(&module);
    assert!(
        !temporaries.makers().contains(&"t5"),
        "{:?}",
        temporaries.makers()
    );
}

#[test]
fn the_forms_without_a_handle_name_no_release_and_no_exit_block_is_named() {
    let source = "fn f(xs: list) -> int\n    xs.append(1)\n    ? \"lit\"\n    return 0\n? f([1])\n";
    let function = translated_functions(source)
        .into_iter()
        .find(|function| function.name.as_str() == "f")
        .expect("f");
    let plan = release_plan::last_use_releases(&function);
    assert!(plan.makers().is_empty(), "{:?}", plan.makers());
    for (position, _) in plan.positions() {
        assert!(!position.contains("/err/"), "{position}");
    }
}

/// The text a `catch` takes is a built string (AZ-0338, the decision (B-47)):
/// its handle is released as the handle of any built value is, at its last
/// use on each path, by the plan alone ([`release_plan::last_use_releases`];
/// AZ-0328), never by a release the lowering writes by hand. The
/// concatenation that reads the text, or the print of it, releases it right
/// after that read, in the block of the `catch`, and at no other point.
#[test]
fn the_text_a_catch_takes_is_released_at_its_last_use() {
    let reads = |op: &azro_ir::Op, value: &azro_ir::ValueId| match op {
        azro_ir::Op::DynBinop { lhs, rhs, .. } => lhs == value || rhs == value,
        azro_ir::Op::Print { operand } => operand == value,
        _ => false,
    };
    for body in ["? \"Error: \" + e", "? e"] {
        let source = format!(
            "fn boom()\n    ? 1 // 0\nfn f() -> int\n    try\n        boom()\n    catch e\n        \
             {body}\n    return 0\n? f()\n"
        );
        let functions = translated_functions(&source);
        let function = functions
            .iter()
            .find(|function| function.name.as_str() == "f")
            .expect("f");
        let catch = function
            .blocks
            .iter()
            .find(|block| {
                block
                    .instrs
                    .iter()
                    .any(|row| matches!(row.op, azro_ir::Op::ErrTake))
            })
            .expect("the block of the catch");
        let taken = catch
            .instrs
            .iter()
            .find(|row| matches!(row.op, azro_ir::Op::ErrTake))
            .and_then(|row| row.result.clone())
            .expect("the text");
        // Right after the last row of the block that reads the text.
        let after = catch
            .instrs
            .iter()
            .enumerate()
            .filter(|(_, row)| reads(&row.op, &taken))
            .map(|(index, _)| index + 1)
            .max()
            .expect("the catch reads the text");
        let released = last_use(&source, "f");
        let takes: Vec<_> = released
            .iter()
            .filter(|(_, _, makers)| makers.contains(&"ErrTake".to_owned()))
            .collect();
        assert_eq!(takes.len(), 1, "{body:?}: {released:?}");
        assert_eq!(takes[0].0, catch.label.as_str(), "{body:?}: {released:?}");
        assert_eq!(takes[0].1, after, "{body:?}: {released:?}");
    }
}
