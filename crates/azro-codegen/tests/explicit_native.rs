//! The explicit memory domain, compiled from its source text and run
//! natively (AZ-0145, slice 1; `llvm23-1`): the first program of the plan
//! (`probe`: an owner allocated, used directly and through a loan, released
//! at its last use), M1 and the two programs of A6 (an assignment release, a
//! release on an exit) go through the native entry, which publishes the
//! ownership analysis of each `mem explicit` function, lowers its forms and
//! follows the plan of its releases, then are linked with the runtime static
//! library and executed.
//!
//! The lowered text binds what the lowering emits: one frame slot per owner
//! local (A2), one call of R20 per allocation whose `out` is that slot, as
//! many calls of R21 as the plan has entries, and a branch around a release
//! under a drop flag alone.

#![cfg(feature = "llvm23-1")]

mod common;

use azro_codegen::abi::mangle_function;
use azro_codegen::link::{link_executable, locate_runtime_staticlib};
use azro_codegen::{CompileOptions, compile_source, release_plan};
use azro_verify_pipeline::translate_module_with_ownership;
use common::source;
use common::{PROGRAM_LIMIT_SECONDS, run_program};

/// The first program of the plan (its section 4.1).
const PROBE: &str = "fn probe() mem explicit -> int:\n    own o = alloc int(21)\n    let r = &o\n    \
                     let d = *o\n    let t = *r\n    return d + t\n\n? probe()\n";

/// The fixture M1 of the design, in its source form for the slice.
const M1: &str = "fn m1(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    let r = &a\n    \
                  own o\n    if c != 0\n        o = alloc int(7)\n        r = &o\n    \
                  let t = *r\n    return t\n\n? m1(0)\n? m1(1)\n";

/// The two programs of A6: an assignment release and a release on an exit.
const ASSIGNMENT: &str = "fn reassign(c: int) mem explicit -> int:\n    own o = alloc int(1)\n    \
                          if c != 0\n        o = alloc int(2)\n    let t = *o\n    return t\n\n\
                          ? reassign(0)\n? reassign(1)\n";
const ON_EXIT: &str = "fn early(c: int) mem explicit -> int:\n    own o = alloc int(1)\n    \
                       if c != 0\n        return c\n    let t = *o\n    return t\n\n\
                       ? early(0)\n? early(1)\n";

/// A last use of the owner in the header of an `if`, then a rebind of the
/// owner in both arms (VERIFY-24, F1.1): the first block is released before
/// the branch of the header, the second after its last read.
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

/// A last use of the owner in the header of an `unless`, then a rebind of the
/// owner in both arms (VERIFY-26, F1): the twin of HEADER, since `unless` is
/// an `if` whose two edges are swapped.
const UNLESS: &str = "fn u(c: int) mem explicit -> int:\n    own o = alloc int(c)\n    \
                      unless *o == 0\n        \
                      o = alloc int(2)\n    else\n        \
                      o = alloc int(3)\n    \
                      let t = *o\n    return t\n\n? u(0)\n? u(1)\n";

/// The last use of the owner in the header of a conditional expression
/// (VERIFY-26, F1): its release lies before the branch of the expression.
const CONDITIONAL: &str = "fn e(c: int) mem explicit -> int:\n    own o = alloc int(c)\n    \
                           let t = 1 if *o != 0 else 2\n    return t\n\n? e(0)\n? e(1)\n";

const R20_CALL: &str = "call i32 @azro_mem_block_alloc";
const R21_CALL: &str = "call void @azro_mem_block_release";

/// The options of a compilation named `tag`. The output directory is named
/// after the tag and after the test that compiles: the tests of this file run
/// in parallel threads, and two of them compile the same program under the
/// same tag, so the tag alone would give them one `program` to write and run.
fn options(tag: &str) -> CompileOptions {
    let test = std::thread::current()
        .name()
        .unwrap_or("test")
        .replace('/', "_");
    source::options(&format!("{tag}.{test}"))
}

/// Compiles `source` (named `tag`), links it with the runtime and runs it.
fn native(source: &str, tag: &str) -> (azro_codegen::CompiledSlice, std::process::Output) {
    let options = options(tag);
    let program = options.out_dir.join("program");
    let compiled = compile_source(source, tag, &options)
        .unwrap_or_else(|error| panic!("{tag}: the source does not compile: {error}"));
    let runtime = locate_runtime_staticlib().expect("the runtime static library");
    link_executable(&compiled.object_path, &runtime, &program)
        .unwrap_or_else(|error| panic!("{tag}: the link failed: {error:?}"));
    let output = run_program(&program, PROGRAM_LIMIT_SECONDS)
        .unwrap_or_else(|error| panic!("{tag}: the program does not run: {error}"));
    (compiled, output)
}

/// The stdout of a program that ended with status 0.
fn stdout(output: &std::process::Output, tag: &str) -> String {
    let stdout = String::from_utf8_lossy(&output.stdout).replace('\r', "");
    assert_eq!(
        output.status.code(),
        Some(0),
        "{tag}: status {:?}, stderr: {}",
        output.status.code(),
        String::from_utf8_lossy(&output.stderr)
    );
    stdout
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

/// The plan of the releases of the `mem explicit` function `function` of
/// `source`: what the lowering follows.
fn plan_of(source: &str, tag: &str, function: &str) -> release_plan::ReleasePlan {
    let module = azro_parser::parse(source).expect("the source parses");
    let translated = translate_module_with_ownership(&module, tag, source)
        .unwrap_or_else(|error| panic!("{tag} does not translate: {error:?}"));
    let ir = translated
        .module
        .functions
        .iter()
        .find(|f| f.name.as_str() == function)
        .expect("the function is in the module");
    release_plan::plan(ir, &translated.explicit[function]).expect("the plan is built")
}

#[test]
fn probe_runs_natively_and_prints_42() {
    let (compiled, output) = native(PROBE, "probe");
    assert_eq!(stdout(&output, "probe"), "42\n");
    let probe = function_text(&compiled.ir_before, "probe", "probe");
    // One owner local: one frame slot, which R20 fills through `out`.
    assert_eq!(probe.matches("alloca ptr").count(), 1, "{probe}");
    assert_eq!(probe.matches(R20_CALL).count(), 1, "{probe}");
    assert!(
        probe.contains(
            "call i32 @azro_mem_block_alloc(ptr %0, ptr %owner.o.1, i64 8, i64 8, i32 0)"
        ),
        "{probe}"
    );
    // The owner is released at its last use, unconditionally: no drop flag.
    assert_eq!(probe.matches(R21_CALL).count(), 1, "{probe}");
    assert!(
        probe
            .contains("call void @azro_mem_block_release(ptr %0, ptr %block, i64 8, i64 8, i32 0)"),
        "{probe}"
    );
    assert!(!probe.contains("icmp ne i8"), "{probe}");
    assert!(!probe.contains("alloca i8"), "{probe}");
}

#[test]
fn m1_runs_natively_on_both_inputs() {
    let (compiled, output) = native(M1, "m1");
    assert_eq!(stdout(&output, "m1"), "1\n7\n");
    let m1 = function_text(&compiled.ir_before, "m1", "m1");
    // Two owner locals, two drop flags: the one of the site of `o` (the
    // second allocation of `o`) and the one of the ladder, which releases
    // `a` on the failure of the allocation of `o` (AZ-0145, the error edges
    // of an allocation).
    assert_eq!(m1.matches("alloca ptr").count(), 2, "{m1}");
    assert_eq!(m1.matches("alloca i8").count(), 2, "{m1}");
    assert_eq!(m1.matches(R20_CALL).count(), 2, "{m1}");
    // The site releases `a` always and `o` under its flag, and the ladder
    // releases `a` under its flag: three calls of R21, two behind the test
    // of a flag.
    assert_eq!(m1.matches(R21_CALL).count(), 3, "{m1}");
    assert_eq!(m1.matches("icmp ne i8").count(), 2, "{m1}");
    let release = m1
        .find("site.1.release:")
        .expect("the block of the release under the flag");
    let guarded = &m1[release..];
    assert!(
        guarded.contains(R21_CALL) && guarded.contains("store i8 0"),
        "the release under the flag releases and clears it: {m1}"
    );
    let test = m1.find("icmp ne i8").expect("the test of the flag");
    assert!(
        test < release,
        "the test of the flag precedes its block: {m1}"
    );
}

#[test]
fn the_two_programs_of_a6_run_natively() {
    let (compiled, output) = native(ASSIGNMENT, "reassign");
    assert_eq!(stdout(&output, "reassign"), "1\n2\n");
    let reassign = function_text(&compiled.ir_before, "reassign", "reassign");
    // The first block of `o` is released before the second allocation in
    // the arm; the second at the last use.
    assert_eq!(reassign.matches(R21_CALL).count(), 2, "{reassign}");
    assert_eq!(reassign.matches(R20_CALL).count(), 2, "{reassign}");
    // One slot for the three values bound to `o` (A2).
    assert_eq!(reassign.matches("alloca ptr").count(), 1, "{reassign}");

    let (compiled, output) = native(ON_EXIT, "early");
    assert_eq!(stdout(&output, "early"), "1\n1\n");
    let early = function_text(&compiled.ir_before, "early", "early");
    // The return of the arm releases `o` before it returns; the other exit
    // releases it at the last use.
    assert_eq!(early.matches(R21_CALL).count(), 2, "{early}");
    assert_eq!(early.matches(R20_CALL).count(), 1, "{early}");
}

/// VERIFY-24, F1.1 and A7: the release that follows a last use in the header
/// of a conditional precedes the branch of the header, and the programs run:
/// a block released twice would abort the process.
#[test]
fn a_last_use_in_the_header_of_a_conditional_is_released_before_the_branch_natively() {
    let (compiled, output) = native(HEADER, "header");
    assert_eq!(stdout(&output, "header"), "3\n2\n");
    let f = function_text(&compiled.ir_before, "header", "f");
    // The release that follows the comparison of the header lies in the
    // same block, before any branch: LLVM prints the blocks in the order of
    // their creation, so the release of the merge block comes first in the
    // text, and the release of the header is the one after the comparison.
    let comparison = f.find("icmp ne i64").expect("the comparison of the header");
    let release = f[comparison..]
        .find(R21_CALL)
        .expect("the release that follows the comparison")
        + comparison;
    let between = &f[comparison..release];
    assert!(
        !between.contains("br ") && !between.contains("\n\n"),
        "the release of the header follows its comparison in the same block, before any branch: {f}"
    );
    assert_eq!(f.matches(R21_CALL).count(), 2, "{f}");
    assert_eq!(f.matches(R20_CALL).count(), 3, "{f}");

    let (compiled, output) = native(HEADER_EXIT, "header_exit");
    assert_eq!(stdout(&output, "header_exit"), "0\n1\n");
    let g = function_text(&compiled.ir_before, "header_exit", "g");
    // One release on the exit of the arm, one after the last read, and none
    // in the block of the header. LLVM prints the blocks in the order of
    // their creation, so the release of the arm comes first in the text:
    // the block of the header is read as a block, and each release lies in
    // a block that returns.
    assert_eq!(g.matches(R21_CALL).count(), 2, "{g}");
    assert_eq!(g.matches(R20_CALL).count(), 1, "{g}");
    let comparison = g.find("icmp ne i64").expect("the comparison of the header");
    let header_start = g[..comparison].rfind("\n\n").map_or(0, |at| at + 2);
    let header_end = g[comparison..]
        .find("\n\n")
        .map_or(g.len(), |at| comparison + at);
    assert!(
        !g[header_start..header_end].contains(R21_CALL),
        "the block of the header releases nothing: {g}"
    );
    for (at, _) in g.match_indices(R21_CALL) {
        let block = &g[at..];
        let end = block.find("\n\n").unwrap_or(block.len());
        assert!(
            block[..end].contains("ret "),
            "each release lies in a block that returns: {g}"
        );
    }

    // VERIFY-26, F1: the two forms no test bound. `unless`: the release that
    // follows the comparison of its header precedes the branch.
    let (compiled, output) = native(UNLESS, "unless");
    assert_eq!(stdout(&output, "unless"), "3\n2\n");
    let u = function_text(&compiled.ir_before, "unless", "u");
    let comparison = u.find("icmp eq i64").expect("the comparison of the header");
    let release = u[comparison..]
        .find(R21_CALL)
        .expect("the release that follows the comparison")
        + comparison;
    assert!(
        !u[comparison..release].contains("br "),
        "the release of the header of `unless` precedes the branch: {u}"
    );
    assert_eq!(u.matches(R21_CALL).count(), 2, "{u}");
    assert_eq!(u.matches(R20_CALL).count(), 3, "{u}");

    // The conditional expression: its one release follows the comparison of
    // its header and precedes the branch that chooses the arm.
    let (compiled, output) = native(CONDITIONAL, "conditional");
    assert_eq!(stdout(&output, "conditional"), "2\n1\n");
    let e = function_text(&compiled.ir_before, "conditional", "e");
    let comparison = e.find("icmp ne i64").expect("the comparison of the header");
    let release = e[comparison..]
        .find(R21_CALL)
        .expect("the release that follows the comparison")
        + comparison;
    assert!(
        !e[comparison..release].contains("br "),
        "the release of the header of the expression precedes the branch: {e}"
    );
    assert_eq!(e.matches(R21_CALL).count(), 1, "{e}");
    assert_eq!(e.matches(R20_CALL).count(), 1, "{e}");
}

/// The calls of the two services in a function are as many as its forms:
/// one call of R20 per allocation, as many calls of R21 as the plan has
/// entries. The lowering follows the plan and releases nothing else.
#[test]
fn the_calls_of_the_services_are_the_allocations_and_the_entries_of_the_plan() {
    // A tag of its own for each program: the tests that run them compile the
    // same sources under "probe", "m1", "reassign" and "early".
    for (source, tag, function, allocations) in [
        (PROBE, "probe_plan", "probe", 1),
        (M1, "m1_plan", "m1", 2),
        (ASSIGNMENT, "reassign_plan", "reassign", 2),
        (ON_EXIT, "early_plan", "early", 1),
    ] {
        let plan = plan_of(source, tag, function);
        let (compiled, _) = native(source, tag);
        let text = function_text(&compiled.ir_before, tag, function);
        assert_eq!(text.matches(R20_CALL).count(), allocations, "{tag}: {text}");
        assert_eq!(
            text.matches(R21_CALL).count(),
            plan.release_count,
            "{tag}: {plan:?}\n{text}"
        );
        // The declarations are those of the ABI, with the types of R20 and
        // R21.
        let declarations =
            &compiled.ir_before[compiled.ir_before.find("\ndeclare ").unwrap_or_default()..];
        assert!(
            declarations.contains("declare i32 @azro_mem_block_alloc(ptr, ptr, i64, i64, i32)")
                && declarations
                    .contains("declare void @azro_mem_block_release(ptr, ptr, i64, i64, i32)"),
            "{tag}: {declarations}"
        );
    }
}

/// A program without an owner calls no service of the domain: its functions
/// are not published and lower as before.
#[test]
fn a_program_without_an_owner_calls_no_service_of_the_domain() {
    let source = "fn twice(x: int) -> int:\n    return x + x\n\n? twice(2)\n? twice(3)\n";
    let (compiled, output) = native(source, "no_owner");
    assert_eq!(stdout(&output, "no_owner"), "4\n6\n");
    assert!(!compiled.ir_before.contains(R20_CALL));
    assert!(!compiled.ir_before.contains(R21_CALL));
    assert!(!compiled.ir_before.contains("owner."));
    let module = azro_parser::parse(source).expect("the source parses");
    let translated =
        translate_module_with_ownership(&module, "no_owner", source).expect("it translates");
    assert!(translated.explicit.is_empty());
}
