//! The ladder of the block of error handling, lowered and run natively
//! (AZ-0145, slice 2; `llvm23-1`): an explicit function that holds owners
//! across a call that may fail releases each of them exactly once on the
//! failure of the call, by the ladder the ownership analysis builds for the
//! block of error handling, and exactly once on its return.
//!
//! The translation records no call in the ownership body today (F1 of the
//! findings of BACKEND-66): the analysis of a translated program publishes
//! no error edge and no ladder. So the programs are translated from their
//! source text, and the publication of the explicit function receives the
//! tables the analysis publishes for a call that may fail, as the fixtures
//! of TYPES-14 pin them (F1 and F2): the real Typed IR, the real lowering
//! through [`compile_slice_with_releases`], the real runtime. The day the
//! translation records the calls, `compile_source` publishes the tables
//! itself and these programs become native tests of the translation.
//!
//! The lowered text binds the lowering: the `err` block names each release
//! of the ladder once, an action under the drop flag of its path behind the
//! test of that flag, and as many calls of R21 as the plan has entries. The
//! run binds the count: a block released twice would abort the process, and
//! the error of the call is reported with the text of the interpreter.

#![cfg(feature = "llvm23-1")]

mod common;

use std::collections::BTreeMap;

use azro_codegen::abi::mangle_function;
use azro_codegen::link::{link_executable, locate_runtime_staticlib};
use azro_codegen::{CompileOptions, CompiledSlice, compile_slice_with_releases, release_plan};
use azro_ownership::{
    Analysis, BlockId, Cleanup, CleanupAction, DropFlag, ExitKind, LastUseRelease, LocalId, Point,
    Position, ReleaseMode,
};
use azro_verify_pipeline::{ExplicitFunction, translate_module_with_ownership};
use common::source;
use common::{PROGRAM_LIMIT_SECONDS, run_program};

/// The function that may fail: `1 // 0` raises on the path `x` is 0.
const BOOM: &str = "fn boom(x: int) -> int:\n    return 1 // x\n\n";

/// Two owners held across a call that may fail: the ladder releases both,
/// unconditionally, and so does the return.
const TWO_OWNERS: &str = "fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
                          own b = alloc int(2)\n    let t = boom(c)\n    \
                          return *a + *b + t\n\n";
/// A path acquired after the first call that may fail (F2, shape (i), of the
/// findings of TYPES-14): `b` holds a value at the second call alone, so the
/// ladder releases it under its drop flag, which the return does not read.
const LATE_PATH: &str = "fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
                         let u = boom(c)\n    own b = alloc int(2)\n    let v = boom(1 - c)\n    \
                         return *a + *b + u + v\n\n";
/// An owner released at its last use before the call: the ladder does not
/// name it.
const EARLY_LAST_USE: &str = "fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
                              let t = *a\n    own b = alloc int(2)\n    let v = boom(c)\n    \
                              return t + *b + v\n\n";

const R21_CALL: &str = "call void @azro_mem_block_release";
/// The error of `boom(0)`, as the retired interpreter reports it.
const DIVISION_BY_ZERO: &str = "error: arithmetic error: division by zero\n";

/// The position of the statement of line `line` of the published function
/// (`BOOM` holds two lines and a blank one, so `hold` starts at line 4).
fn statement_at(explicit: &ExplicitFunction, line: usize) -> Position {
    explicit
        .statements
        .iter()
        .find(|statement| statement.start.line == line)
        .map(|statement| statement.start)
        .unwrap_or_else(|| panic!("no statement begins at line {line}"))
}

fn action(place: &str, local: usize, mode: ReleaseMode) -> CleanupAction {
    CleanupAction {
        local: LocalId(local),
        place: place.to_owned(),
        mode,
    }
}

fn cleanup(exit: ExitKind, position: Position, actions: Vec<CleanupAction>) -> Cleanup {
    Cleanup {
        exit,
        point: Point::new(BlockId(0), 0),
        position,
        actions,
    }
}

/// An analysis with these tables and nothing else.
fn tables(
    cleanup: Vec<Cleanup>,
    drop_flags: Vec<DropFlag>,
    sites: Vec<LastUseRelease>,
) -> Analysis {
    Analysis {
        cleanup,
        drop_flags,
        last_use_releases: sites,
        ..Analysis::default()
    }
}

/// The tables the analysis publishes for TWO_OWNERS: the ladder at the
/// position of the call, and the cleanup of the return; no drop flag.
fn two_owners(explicit: &ExplicitFunction) -> Analysis {
    let both = || {
        vec![
            action("a", 1, ReleaseMode::Always),
            action("b", 2, ReleaseMode::Always),
        ]
    };
    tables(
        vec![
            cleanup(ExitKind::ErrorBlock, statement_at(explicit, 7), both()),
            cleanup(ExitKind::Return, statement_at(explicit, 8), both()),
        ],
        Vec::new(),
        Vec::new(),
    )
}

/// The tables of LATE_PATH: the ladder releases `a` unconditionally and `b`
/// under its drop flag, set by the allocation of `b` and cleared by the
/// release of the return, which names `b` unconditionally.
fn late_path(explicit: &ExplicitFunction) -> Analysis {
    let allocated = statement_at(explicit, 7);
    let returned = statement_at(explicit, 9);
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
        vec![DropFlag {
            id: 0,
            local: LocalId(2),
            place: "b".to_owned(),
            set_at: vec![allocated],
            clear_at: vec![returned],
        }],
        Vec::new(),
    )
}

/// The tables of EARLY_LAST_USE: `a` is released at its last use, before the
/// call; the ladder and the return name `b` alone.
fn early_last_use(explicit: &ExplicitFunction) -> Analysis {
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
        vec![LastUseRelease {
            local: LocalId(1),
            place: "a".to_owned(),
            point: Point::new(BlockId(0), 5),
            position: statement_at(explicit, 6),
            mode: ReleaseMode::Always,
        }],
    )
}

/// Compiles `program` (named `tag`), the publication of `hold` carrying the
/// tables `analysis_of` in place of those of its analysis, links it with the
/// runtime and runs it. The plan the lowering followed comes with it.
fn native(
    program: &str,
    tag: &str,
    analysis_of: fn(&ExplicitFunction) -> Analysis,
) -> (
    release_plan::ReleasePlan,
    CompiledSlice,
    std::process::Output,
) {
    let parsed = azro_parser::parse(program).unwrap_or_else(|error| panic!("{tag}: {error}"));
    let mut translated = translate_module_with_ownership(&parsed, tag, program)
        .unwrap_or_else(|error| panic!("{tag} does not translate: {error:?}"));
    let mut publication = translated
        .explicit
        .remove("hold")
        .expect("`hold` is published");
    let function = translated
        .module
        .functions
        .iter()
        .find(|f| f.name.as_str() == "hold")
        .expect("`hold` is in the module");
    publication.analysis = analysis_of(&publication);
    let plan = release_plan::plan(function, &publication)
        .unwrap_or_else(|error| panic!("{tag}: the plan is not built: {error}"));
    let explicit: BTreeMap<String, ExplicitFunction> =
        BTreeMap::from([("hold".to_owned(), publication)]);
    let options: CompileOptions = source::options(&format!(
        "{tag}.{}",
        std::thread::current().name().unwrap_or("test")
    ));
    let program_path = options.out_dir.join("program");
    let compiled = compile_slice_with_releases(&translated.module, &explicit, &options)
        .unwrap_or_else(|error| panic!("{tag}: the module does not compile: {error}"));
    let runtime = locate_runtime_staticlib().expect("the runtime static library");
    link_executable(&compiled.object_path, &runtime, &program_path)
        .unwrap_or_else(|error| panic!("{tag}: the link failed: {error:?}"));
    let output = run_program(&program_path, PROGRAM_LIMIT_SECONDS)
        .unwrap_or_else(|error| panic!("{tag}: the program does not run: {error}"));
    (plan, compiled, output)
}

/// The stdout and the stderr of a program, without their carriage returns.
fn lines(output: &std::process::Output) -> (String, String) {
    (
        String::from_utf8_lossy(&output.stdout).replace('\r', ""),
        String::from_utf8_lossy(&output.stderr).replace('\r', ""),
    )
}

/// The text of the function `function` of the module `tag`, as LLVM prints
/// it: from its `define` to the next one.
fn function_text<'a>(text: &'a str, tag: &str, function: &str) -> &'a str {
    let name = mangle_function(tag, function);
    let header = format!("@{name}(");
    let start = text
        .match_indices("define ")
        .find(|(at, _)| {
            text[*at..]
                .lines()
                .next()
                .is_some_and(|line| line.contains(&header))
        })
        .map(|(at, _)| at)
        .unwrap_or_else(|| panic!("no definition of {name}"));
    let end = text[start..]
        .find("\ndefine ")
        .map_or(text.len(), |end| start + end);
    text[start..end].trim()
}

/// The lines of the LLVM block labelled `label` of `text`: from the line
/// after its label to the next label, or the end of the function. A label
/// stands at the first column, with a comment of predecessors or without
/// one; an instruction is indented.
fn block<'a>(text: &'a str, label: &str) -> &'a str {
    let header = format!("\n{label}:");
    let label_at = text
        .find(&header)
        .unwrap_or_else(|| panic!("no block {label}:\n{text}"))
        + header.len();
    let rest = &text[label_at + text[label_at..].find('\n').map_or(0, |at| at + 1)..];
    let end = rest
        .lines()
        .take_while(|line| line.starts_with(' ') || line.is_empty())
        .map(|line| line.len() + 1)
        .sum();
    &rest[..end]
}

/// The program `? hold(<argument>)` after `hold` and `boom`.
fn program(hold: &str, argument: &str) -> String {
    format!("{BOOM}{hold}? hold({argument})\n")
}

#[test]
fn two_owners_across_a_call_are_released_once_on_the_failure_and_once_on_the_return() {
    let (plan, compiled, output) = native(&program(TWO_OWNERS, "1"), "two_owners_ok", two_owners);
    let (stdout, stderr) = lines(&output);
    assert_eq!(
        (output.status.code(), stdout.as_str(), stderr.as_str()),
        (Some(0), "4\n", ""),
        "1 + 2 + boom(1) = 4"
    );
    let hold = function_text(&compiled.ir_before, "two_owners_ok", "hold");
    assert_eq!(plan.release_count, 4, "{plan:?}");
    assert_eq!(hold.matches(R21_CALL).count(), 4, "{hold}");
    let err = block(hold, "b_err");
    // The ladder: two releases, one per owner, in the block of error
    // handling, before its return.
    assert_eq!(err.matches(R21_CALL).count(), 2, "{err}");
    assert_eq!(err.matches("ptr %owner.a.").count(), 1, "{err}");
    assert_eq!(err.matches("ptr %owner.b.").count(), 1, "{err}");
    assert!(err.contains("ret i64"), "{err}");
    // No drop flag: both actions are unconditional.
    assert!(!hold.contains("alloca i8"), "{hold}");

    let (_, compiled, output) = native(&program(TWO_OWNERS, "0"), "two_owners_fail", two_owners);
    let (stdout, stderr) = lines(&output);
    assert_eq!(
        (output.status.code(), stdout.as_str(), stderr.as_str()),
        (Some(1), "", DIVISION_BY_ZERO),
        "the failure of the call releases both and reports the error"
    );
    // The name of the function carries the tag of the compilation, so the
    // two texts differ in their headers alone: the block of error handling
    // is the same on both.
    let failed = function_text(&compiled.ir_before, "two_owners_fail", "hold");
    assert_eq!(block(failed, "b_err"), block(hold, "b_err"), "{failed}");
    assert_eq!(failed.matches(R21_CALL).count(), 4, "{failed}");
}

#[test]
fn a_path_acquired_after_a_call_is_released_under_its_flag_when_a_later_call_fails() {
    // `boom(2)` is 0 and `boom(-1)` is -1: both calls return.
    let (plan, compiled, output) = native(&program(LATE_PATH, "2"), "late_path_ok", late_path);
    let (stdout, stderr) = lines(&output);
    assert_eq!(
        (output.status.code(), stdout.as_str(), stderr.as_str()),
        (Some(0), "2\n", ""),
        "1 + 2 + boom(2) + boom(-1) = 1 + 2 + 0 + (-1)"
    );
    let hold = function_text(&compiled.ir_before, "late_path_ok", "hold");
    assert_eq!(plan.release_count, 4, "{plan:?}");
    assert_eq!(hold.matches(R21_CALL).count(), 4, "{hold}");
    // One drop flag: set after the allocation of `b`.
    assert_eq!(hold.matches("alloca i8").count(), 1, "{hold}");
    assert_eq!(hold.matches("store i8 1").count(), 1, "{hold}");
    let allocated = hold
        .find("call i32 @azro_mem_block_alloc")
        .expect("the allocation of `b`");
    let set = hold.find("store i8 1").expect("the flag is set");
    assert!(allocated < set, "{hold}");
    // The entry of the block of error handling tests the flag of `b` and
    // branches around its release; `a` is released there unconditionally.
    let err = block(hold, "b_err");
    assert_eq!(err.matches(R21_CALL).count(), 1, "{err}");
    assert!(err.contains("ptr %owner.a."), "{err}");
    assert!(
        err.contains("icmp ne i8") && err.contains("label %ladder.1.release"),
        "{err}"
    );
    let release = block(hold, "ladder.1.release");
    assert_eq!(release.matches(R21_CALL).count(), 1, "{release}");
    assert!(release.contains("ptr %owner.b."), "{release}");
    assert!(release.contains("store i8 0"), "{release}");

    // The first call fails: `b` was never allocated, its flag is clear, and
    // the ladder releases `a` alone.
    let (_, _, output) = native(&program(LATE_PATH, "0"), "late_path_early", late_path);
    let (stdout, stderr) = lines(&output);
    assert_eq!(
        (output.status.code(), stdout.as_str(), stderr.as_str()),
        (Some(1), "", DIVISION_BY_ZERO)
    );
    // The second call fails: `b` holds its block, its flag is set, and the
    // ladder releases it once under the flag.
    let (_, _, output) = native(&program(LATE_PATH, "1"), "late_path_late", late_path);
    let (stdout, stderr) = lines(&output);
    assert_eq!(
        (output.status.code(), stdout.as_str(), stderr.as_str()),
        (Some(1), "", DIVISION_BY_ZERO)
    );
}

#[test]
fn an_owner_released_before_the_call_is_not_released_again_by_the_ladder() {
    let (plan, compiled, output) = native(
        &program(EARLY_LAST_USE, "0"),
        "early_use_fail",
        early_last_use,
    );
    let (stdout, stderr) = lines(&output);
    assert_eq!(
        (output.status.code(), stdout.as_str(), stderr.as_str()),
        (Some(1), "", DIVISION_BY_ZERO)
    );
    let hold = function_text(&compiled.ir_before, "early_use_fail", "hold");
    assert_eq!(plan.release_count, 3, "{plan:?}");
    assert_eq!(hold.matches(R21_CALL).count(), 3, "{hold}");
    let err = block(hold, "b_err");
    assert_eq!(err.matches(R21_CALL).count(), 1, "{err}");
    assert!(err.contains("ptr %owner.b."), "{err}");
    assert!(!err.contains("ptr %owner.a."), "{err}");

    let (_, compiled, output) = native(
        &program(EARLY_LAST_USE, "1"),
        "early_use_ok",
        early_last_use,
    );
    let (stdout, stderr) = lines(&output);
    assert_eq!(
        (output.status.code(), stdout.as_str(), stderr.as_str()),
        (Some(0), "4\n", "")
    );
    let hold = function_text(&compiled.ir_before, "early_use_ok", "hold");
    // The site of `a` is the release that loads the slot of `a`, in the
    // block the allocation of `a` continues; it precedes the call, on the
    // ordinary path.
    let call = hold.find("call i64 @").expect("the call");
    let site = hold
        .match_indices(R21_CALL)
        .find(|(at, _)| {
            let block_start = hold[..*at].rfind("\n\n").map_or(0, |start| start + 2);
            hold[block_start..*at].contains("ptr %owner.a.")
        })
        .map(|(at, _)| at)
        .expect("the site of `a` releases it");
    assert!(site < call, "{hold}");
}
