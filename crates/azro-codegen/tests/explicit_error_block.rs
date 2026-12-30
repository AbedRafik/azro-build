//! The ladder of the block of error handling, built from the source, lowered
//! and run natively (AZ-0145, slices 2 and 3; `llvm23-1`): an explicit
//! function that holds owners across a call that may fail releases each of
//! them exactly once on the failure of the call, by the ladder the ownership
//! analysis builds for the block of error handling, and exactly once on its
//! return.
//!
//! The translation records the call in the ownership body (`Event::Call` of
//! `translate.rs`, replayed through `BodyBuilder::call`), so the analysis
//! publishes the error edge of the call and the ladder from the source text
//! alone: the programs go through the native entry ([`compile_source`]), the
//! real translation, the real analysis, the real lowering and the real
//! runtime. No table is written by hand (F1 and F2 of the findings of
//! BACKEND-66: before the event, the analysis published no cleanup and the
//! plan no ladder for these three sources).
//!
//! The lowered text binds the lowering: the `err` block names each release
//! of the ladder once, an action under the drop flag of its path behind the
//! test of that flag, and as many calls of R21 as the plan has entries. The
//! run binds the count: a block released twice would abort the process, and
//! the error of the call is reported with the text of the interpreter.

#![cfg(feature = "llvm23-1")]

mod common;

use azro_codegen::abi::mangle_function;
use azro_codegen::link::{link_executable, locate_runtime_staticlib};
use azro_codegen::{CompileOptions, CompiledSlice, compile_source, release_plan};
use common::source;
use common::{PROGRAM_LIMIT_SECONDS, run_program};

/// The function that may fail: `1 // 0` raises on the path `x` is 0.
const BOOM: &str = "fn boom(x: int) -> int:\n    return 1 // x\n\n";

/// Two owners held across a call that may fail: the ladder releases both,
/// unconditionally, and so does the ordinary path.
const TWO_OWNERS: &str = "fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
                          own b = alloc int(2)\n    let t = boom(c)\n    \
                          return *a + *b + t\n\n";
/// A path acquired after the first call that may fail (F2, shape (i), of the
/// findings of TYPES-14): `b` holds a value at the second call alone, so the
/// ladder releases it under its drop flag, which the ordinary path does not
/// read.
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

/// The options of a compilation named `tag`. The output directory is named
/// after the tag and after the test that compiles: the tests of this file run
/// in parallel threads and two of them compile the same program under the
/// same tag.
fn options(tag: &str) -> CompileOptions {
    let test = std::thread::current()
        .name()
        .unwrap_or("test")
        .replace('/', "_");
    source::options(&format!("{tag}.{test}"))
}

/// The plan of the releases of `hold` of `program`: what the analysis
/// publishes for the source and the lowering follows.
fn plan_of(program: &str, tag: &str) -> release_plan::ReleasePlan {
    let module = azro_parser::parse(program).unwrap_or_else(|error| panic!("{tag}: {error}"));
    let translated = azro_verify_pipeline::translate_module_with_ownership(&module, tag, program)
        .unwrap_or_else(|error| panic!("{tag} does not translate: {error:?}"));
    let function = translated
        .module
        .functions
        .iter()
        .find(|f| f.name.as_str() == "hold")
        .expect("`hold` is in the module");
    release_plan::plan(function, &translated.explicit["hold"])
        .unwrap_or_else(|error| panic!("{tag}: the plan is not built: {error}"))
}

/// Compiles `program` (named `tag`) through the native entry, links it with
/// the runtime, runs it, and comes with the plan the lowering followed.
fn native(
    program: &str,
    tag: &str,
) -> (
    release_plan::ReleasePlan,
    CompiledSlice,
    std::process::Output,
) {
    let plan = plan_of(program, tag);
    let options = options(tag);
    let program_path = options.out_dir.join("program");
    let compiled = compile_source(program, tag, &options)
        .unwrap_or_else(|error| panic!("{tag}: the source does not compile: {error}"));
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
    let (plan, compiled, output) = native(&program(TWO_OWNERS, "1"), "two_owners_ok");
    let (stdout, stderr) = lines(&output);
    assert_eq!(
        (output.status.code(), stdout.as_str(), stderr.as_str()),
        (Some(0), "4\n", ""),
        "1 + 2 + boom(1) = 4"
    );
    let hold = function_text(&compiled.ir_before, "two_owners_ok", "hold");
    // Two releases on the ordinary path (the last uses of `a` and `b` in the
    // `return`) and two in the ladder: one per owner on each path.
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

    let (_, compiled, output) = native(&program(TWO_OWNERS, "0"), "two_owners_fail");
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
    let (plan, compiled, output) = native(&program(LATE_PATH, "2"), "late_path_ok");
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
    let (_, _, output) = native(&program(LATE_PATH, "0"), "late_path_early");
    let (stdout, stderr) = lines(&output);
    assert_eq!(
        (output.status.code(), stdout.as_str(), stderr.as_str()),
        (Some(1), "", DIVISION_BY_ZERO)
    );
    // The second call fails: `b` holds its block, its flag is set, and the
    // ladder releases it once under the flag.
    let (_, _, output) = native(&program(LATE_PATH, "1"), "late_path_late");
    let (stdout, stderr) = lines(&output);
    assert_eq!(
        (output.status.code(), stdout.as_str(), stderr.as_str()),
        (Some(1), "", DIVISION_BY_ZERO)
    );
}

#[test]
fn an_owner_released_before_the_call_is_not_released_again_by_the_ladder() {
    let (plan, compiled, output) = native(&program(EARLY_LAST_USE, "0"), "early_use_fail");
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

    let (_, compiled, output) = native(&program(EARLY_LAST_USE, "1"), "early_use_ok");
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
