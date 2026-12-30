//! The ladder of the block of error handling, built from the source, lowered
//! and run natively (AZ-0145, slices 2, 3 and 4; `llvm23-1`): an explicit
//! function that holds owners across a statement that may fail releases each
//! of them exactly once on the failure of that statement, by the ladder the
//! ownership analysis builds for the block of error handling, and exactly
//! once on its return. The statements that may fail are the call of LANG-19
//! and, since the error edges of an allocation and of a print are modelled,
//! the allocation through R20 and the print service R3; and, since the error
//! edges of the divisions are modelled (AZ-0145, section 3.6, rule 8; V2 of
//! the review VERIFY-57), a division or a modulo (`/`, `//` and `%`), whose
//! block of the raise enters the block of error handling.
//!
//! The translation records the call, the allocation, the print and the
//! division in the ownership body (`Event::Call`, `Event::Init`,
//! `Event::Print` and `Event::Division` of `translate.rs`, replayed through
//! `BodyBuilder::call` and `BodyBuilder::raising_init`), so the analysis
//! publishes their error edges and the ladder from the source text alone: the
//! programs go through the native entry ([`compile_source`]), the real
//! translation, the real analysis, the real lowering and the real runtime. No
//! table is written by hand (F1, F2 and F3 of the findings of BACKEND-66:
//! before the events, the analysis published no cleanup and the plan no
//! ladder for these sources; before the error edges of R20 and R3, their
//! failure returned without entering the block of error handling and the
//! owners held were leaked; before the event `Division` and the edge of the
//! block that raises, a division by zero leaked the owners held across it).
//!
//! Two consequences of the error edges of the allocations bind the text: a
//! rung is under a drop flag when the owner holds nothing on another error
//! edge (its own allocation, where it holds no block yet), and the flag of
//! an owner is set after each of its allocations and cleared by each of its
//! releases, so the ladder finds it clear where the owner holds nothing. The
//! lowered text binds the lowering: the failure of each statement that may
//! fail branches to the `err` block, which names each release of the ladder
//! once, behind the test of the drop flag of its owner, and the function
//! holds as many calls of R21 as the plan has entries. The run binds the
//! count: a block released twice would abort the process, the error is
//! reported with the text of the interpreter, and a hook on R21 counts the
//! releases of the generated code.
//!
//! The failure of an allocation cannot come from the source, which allocates
//! one element of 8 bytes: a hook between the generated code and R20 hands
//! the real service a size it refuses with the error 13, so the real service
//! records the error as it would on an exhausted size. The failure of a
//! print comes from the standard output of the program, set on `/dev/full`.

#![cfg(feature = "llvm23-1")]

mod common;

use azro_codegen::abi::mangle_function;
use azro_codegen::link::{c_compiler, link_executable, locate_runtime_staticlib};
use azro_codegen::{CompileOptions, CompiledSlice, compile_source, release_plan};
use common::source;
use common::{PROGRAM_LIMIT_SECONDS, run_program};
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

/// The function that may fail: `1 // 0` raises on the path `x` is 0.
const BOOM: &str = "fn boom(x: int) -> int:\n    return 1 // x\n\n";

/// Two owners held across a call that may fail: the ladder releases both,
/// under their flags, and so does the ordinary path.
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
/// An owner held across a print (R3), which fails when the standard output
/// cannot be written.
const ACROSS_A_PRINT: &str = "fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
                              print(c)\n    return *a\n\n";
/// An owner held across the allocation of another owner (R20).
const ACROSS_AN_ALLOCATION: &str = "fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
                                    own b = alloc int(2)\n    return *a + *b\n\n";
/// An owner held across a division of line 4, written `division`: `/`, `//`
/// and `%` on ints or on a float and an int. The integer true division and
/// the float division, floor division and modulo test their divisor in the
/// lowering itself and raise through R7; the integer floor division and
/// modulo raise through R5 and R6.
fn across_a_division(division: &str) -> String {
    format!(
        "fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    let t = {division}\n    \
         return *a\n\n"
    )
}

const R21_CALL: &str = "call void @azro_mem_block_release";
const R20_CALL: &str = "call i32 @azro_mem_block_alloc";
const R3_CALL: &str = "@azro_io_print_value";
const R7_CALL: &str = "@azro_err_raise(";
/// The error of `boom(0)`, as the retired interpreter reports it.
const DIVISION_BY_ZERO: &str = "error: arithmetic error: division by zero\n";
/// The error of a modulo by zero.
const MODULO_BY_ZERO: &str = "error: arithmetic error: modulo by zero\n";
/// The line the hook prints on stderr for each release of the generated code.
const RELEASED: &str = "release\n";

/// The divisions that may fail, with the error the runtime reports on a
/// divisor of zero and the service whose status is their error edge: none
/// when the lowering tests the divisor itself and raises through R7 (the
/// integer true division and the three float operations), R5 or R6 for the
/// integer floor division and modulo (V2 of the review VERIFY-57: the true
/// division by zero of an owner held across it gave status 1 and 0 releases).
const DIVISIONS: &[(&str, &str, &str)] = &[
    ("4 / c", DIVISION_BY_ZERO, ""),
    ("4 // c", DIVISION_BY_ZERO, "@azro_num_floor_div_i64("),
    ("4 % c", MODULO_BY_ZERO, "@azro_num_rem_i64("),
    ("4.0 / c", DIVISION_BY_ZERO, ""),
    ("4.0 // c", DIVISION_BY_ZERO, ""),
    ("4.0 % c", MODULO_BY_ZERO, ""),
];

/// The hook of the native runs, linked between the generated code and the
/// runtime through `--wrap`: the calls of the generated code reach the hook
/// and the calls of the hook reach the real services. The allocation number
/// `@FAIL_AT` (from 1; 0 fails none) is handed to R20 with a size it refuses
/// with the error 13, so the real service records the error; every call of
/// R21 is announced on stderr.
const HOOK: &str = r#"
#include <stdint.h>
#include <stdio.h>

int __real_azro_mem_block_alloc(void *ctx, void **out, int64_t size, int64_t align,
                                int32_t allocator);
void __real_azro_mem_block_release(void *ctx, void *address, int64_t size, int64_t align,
                                   int32_t allocator);

static int allocations = 0;

int __wrap_azro_mem_block_alloc(void *ctx, void **out, int64_t size, int64_t align,
                                int32_t allocator)
{
    allocations += 1;
    if (allocations == @FAIL_AT@) {
        return __real_azro_mem_block_alloc(ctx, out, INT64_MAX, align, allocator);
    }
    return __real_azro_mem_block_alloc(ctx, out, size, align, allocator);
}

void __wrap_azro_mem_block_release(void *ctx, void *address, int64_t size, int64_t align,
                                   int32_t allocator)
{
    fputs("release\n", stderr);
    __real_azro_mem_block_release(ctx, address, size, align, allocator);
}
"#;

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

/// Compiles `program` (named `tag`) through the native entry and comes with
/// the plan the lowering followed and the options of the compilation.
fn compile(program: &str, tag: &str) -> (release_plan::ReleasePlan, CompiledSlice, CompileOptions) {
    let plan = plan_of(program, tag);
    let options = options(tag);
    let compiled = compile_source(program, tag, &options)
        .unwrap_or_else(|error| panic!("{tag}: the source does not compile: {error}"));
    (plan, compiled, options)
}

/// Compiles `program` (named `tag`), links it with the runtime, runs it, and
/// comes with the plan the lowering followed.
fn native(
    program: &str,
    tag: &str,
) -> (
    release_plan::ReleasePlan,
    CompiledSlice,
    std::process::Output,
) {
    let (plan, compiled, options) = compile(program, tag);
    let program_path = options.out_dir.join("program");
    let runtime = locate_runtime_staticlib().expect("the runtime static library");
    link_executable(&compiled.object_path, &runtime, &program_path)
        .unwrap_or_else(|error| panic!("{tag}: the link failed: {error:?}"));
    let output = run_program(&program_path, PROGRAM_LIMIT_SECONDS)
        .unwrap_or_else(|error| panic!("{tag}: the program does not run: {error}"));
    (plan, compiled, output)
}

/// Links `compiled` with the runtime and the hook ([`HOOK`]): the allocation
/// number `fail_at` fails (0: none) and every release is announced. The link
/// is the one of [`link_executable`] with the object of the hook and the two
/// `--wrap` options; the path of the program comes back.
fn link_hooked(compiled: &CompiledSlice, options: &CompileOptions, fail_at: u32) -> PathBuf {
    link_with_hook(
        compiled,
        options,
        &format!("hooked.{fail_at}"),
        &hook(fail_at),
    )
}

/// The text of [`HOOK`] with its allocation number.
fn hook(fail_at: u32) -> String {
    HOOK.replace("@FAIL_AT@", &fail_at.to_string())
}

/// The line the counting hook prints on stderr for each allocation of the
/// generated code.
const ALLOCATED: &str = "allocate\n";

/// The text of [`HOOK`] that announces each call of R20 too ([`ALLOCATED`]):
/// the counts of the allocations and of the releases of a run.
fn counting_hook(fail_at: u32) -> String {
    let counted = "    allocations += 1;\n";
    let text = hook(fail_at);
    assert!(text.contains(counted), "the hook counts its allocations");
    text.replace(
        counted,
        "    allocations += 1;\n    fputs(\"allocate\\n\", stderr);\n",
    )
}

/// Links `compiled` with the runtime and the hook `hook`, already holding its
/// allocation number, under the name `name`: [`link_hooked`] with another
/// text of the hook.
fn link_with_hook(
    compiled: &CompiledSlice,
    options: &CompileOptions,
    name: &str,
    hook: &str,
) -> PathBuf {
    let dir = &options.out_dir;
    let shim = dir.join(format!("hook.{name}.c"));
    let shim_object = dir.join(format!("hook.{name}.o"));
    std::fs::write(&shim, hook).expect("the hook is written");
    let compiler = c_compiler();
    let compiled_shim = Command::new(&compiler)
        .arg("-c")
        .arg(&shim)
        .arg("-o")
        .arg(&shim_object)
        .output()
        .expect("the C compiler runs");
    assert!(
        compiled_shim.status.success(),
        "the hook does not compile: {}",
        String::from_utf8_lossy(&compiled_shim.stderr)
    );
    let runtime = locate_runtime_staticlib().expect("the runtime static library");
    let program = dir.join(format!("program.{name}"));
    let linked = Command::new(&compiler)
        .arg(&compiled.object_path)
        .arg(&shim_object)
        .arg("-Wl,--wrap=azro_mem_block_alloc")
        .arg("-Wl,--wrap=azro_mem_block_release")
        .arg(&runtime)
        .arg("-o")
        .arg(&program)
        .arg("-lpthread")
        .arg("-ldl")
        .arg("-lm")
        .arg(format!(
            "-Wl,--undefined={}",
            azro_codegen::abi::ABI_VERSION_SYMBOL
        ))
        .output()
        .expect("the C compiler runs");
    assert!(
        linked.status.success(),
        "the link with the hook failed: {}",
        String::from_utf8_lossy(&linked.stderr)
    );
    program
}

/// Runs the hooked `program` and comes with its output.
fn run_hooked(program: &Path) -> Output {
    run_program(program, PROGRAM_LIMIT_SECONDS).expect("the program runs")
}

/// Runs the hooked `program` with its standard output on `/dev/full`: every
/// write fails with a full device.
fn run_output_failing(program: &Path) -> Output {
    let full = std::fs::OpenOptions::new()
        .write(true)
        .open("/dev/full")
        .expect("`/dev/full` exists on the host of the tests");
    Command::new(program)
        .env("NO_COLOR", "1")
        .stdin(Stdio::null())
        .stdout(Stdio::from(full))
        .stderr(Stdio::piped())
        .output()
        .expect("the program runs")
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

/// The labels of the blocks of the ladder of `text` that end with `suffix`
/// (`release`, `after`), in the order of their group.
fn ladder_labels<'a>(text: &'a str, suffix: &str) -> Vec<&'a str> {
    text.lines()
        .filter(|line| !line.starts_with(' '))
        .filter_map(|line| line.split(':').next())
        .filter(|label| label.starts_with("ladder.") && label.ends_with(suffix))
        .collect()
}

/// The label of the block of the ladder of `text` that releases `owner`.
fn rung_label(text: &str, owner: &str) -> String {
    let named = format!("ptr %owner.{owner}.");
    ladder_labels(text, ".release")
        .into_iter()
        .find(|label| block(text, label).contains(&named))
        .unwrap_or_else(|| panic!("no rung of the ladder releases `{owner}`:\n{text}"))
        .to_owned()
}

/// The label of the block that follows the rungs of the group of `rung`
/// (`ladder.<n>.after` for `ladder.<n>.release`).
fn after_of(rung: &str) -> String {
    rung.replace(".release", ".after")
}

/// The first conditional branch of `text` after `at`: the error edge of the
/// instruction at `at`.
fn branch_after(text: &str, at: usize) -> &str {
    text[at..]
        .lines()
        .find(|line| line.trim_start().starts_with("br i1"))
        .unwrap_or_else(|| panic!("no conditional branch after {at}:\n{text}"))
}

/// Whether a rung of the ladder releases `owner` under its drop flag: the
/// block `entry` tests the flag and branches to the release, which releases
/// the owner once and clears the flag. The entry of the first owner is the
/// block of error handling; the one of the next owner is the continuation of
/// the group before it.
fn under_a_flag(hold: &str, entry: &str, owner: &str) {
    let rung = rung_label(hold, owner);
    assert!(
        entry.contains("icmp ne i8") && entry.contains(&format!("label %{rung}")),
        "the entry of the ladder tests the flag of `{owner}`:\n{entry}"
    );
    let release = block(hold, &rung);
    assert_eq!(release.matches(R21_CALL).count(), 1, "{release}");
    assert!(
        release.contains(&format!("ptr %owner.{owner}.")),
        "{release}"
    );
    assert!(
        release.contains("store i8 0"),
        "the release clears the flag:\n{release}"
    );
}

/// The program `? hold(<argument>)` after `hold` and `boom`.
fn program(hold: &str, argument: &str) -> String {
    format!("{BOOM}{hold}? hold({argument})\n")
}

/// Whether the block that raises `code` of `text` enters the block of error
/// handling: the instruction that follows the call of R7 is the branch to
/// `b_err`, and the label of `b_err` names the block that raises among its
/// predecessors (LLVM prints the blocks in the order of their creation, so
/// the block of error handling comes first in the text).
fn raise_enters_the_error_block(text: &str, code: azro_ir::ErrorCode) -> bool {
    let call_code = format!("i32 {})", azro_codegen::abi::error_code(code));
    let error_block = text
        .lines()
        .find(|line| line.starts_with("b_err:"))
        .unwrap_or("");
    text.match_indices(R7_CALL).any(|(at, _)| {
        let line_end = at + text[at..].find('\n').unwrap_or(text.len() - at);
        if !text[..line_end].ends_with(&call_code) {
            return false;
        }
        let raising = text[..line_end].rfind("\n\n").map_or(0, |start| start + 2);
        let label = text[raising..]
            .lines()
            .next()
            .unwrap_or("")
            .split(':')
            .next()
            .unwrap_or_default();
        let enters = text[line_end..].trim_start().starts_with("br label %b_err");
        enters && error_block.contains(&format!("%{label}"))
    })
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
    // Two drop flags: both rungs are under a flag, since each owner holds
    // nothing on the error edge of its own allocation (AZ-0145, the error
    // edges of an allocation). Each flag is set after an allocation.
    assert_eq!(hold.matches("alloca i8").count(), 2, "{hold}");
    assert_eq!(hold.matches("store i8 1").count(), 2, "{hold}");
    let err = block(hold, "b_err");
    // The ladder: no release in the entry of the block of error handling,
    // which tests the flag of its first owner; the release of each owner
    // lies behind the test of its flag, and the continuation of the first
    // owner tests the flag of the second.
    assert_eq!(err.matches(R21_CALL).count(), 0, "{err}");
    under_a_flag(hold, err, "a");
    let after = block(hold, &after_of(&rung_label(hold, "a")));
    under_a_flag(hold, after, "b");
    // The return of the error follows the ladder.
    assert!(
        block(hold, &after_of(&rung_label(hold, "b"))).contains("ret i64"),
        "{hold}"
    );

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
    // Through the hook: the failure of the call releases each owner once,
    // and the ordinary path each owner once too.
    let (_, compiled, options) = compile(&program(TWO_OWNERS, "0"), "two_owners_hook");
    let output = run_hooked(&link_hooked(&compiled, &options, 0));
    let (stdout, stderr) = lines(&output);
    assert_eq!(
        (
            output.status.code(),
            stdout.as_str(),
            stderr.matches(RELEASED).count(),
            stderr.replace(RELEASED, "").as_str()
        ),
        (Some(1), "", 2, DIVISION_BY_ZERO),
        "{stderr}"
    );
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
    // Two drop flags: `a` holds nothing on the error edge of its allocation
    // and `b` holds a value at the second call alone.
    assert_eq!(hold.matches("alloca i8").count(), 2, "{hold}");
    assert_eq!(hold.matches("store i8 1").count(), 2, "{hold}");
    let allocated = hold.rfind(R20_CALL).expect("the allocation of `b`");
    let set = hold.rfind("store i8 1").expect("the flag of `b` is set");
    assert!(allocated < set, "{hold}");
    // The entry of the block of error handling tests the flag of the first
    // owner and branches around its release; the continuation tests the one
    // of the second owner the same way.
    let err = block(hold, "b_err");
    assert_eq!(err.matches(R21_CALL).count(), 0, "{err}");
    under_a_flag(hold, err, "a");
    let after = block(hold, &after_of(&rung_label(hold, "a")));
    under_a_flag(hold, after, "b");

    // The first call fails: `b` was never allocated, its flag is clear, and
    // the ladder releases `a` alone.
    let (_, _, output) = native(&program(LATE_PATH, "0"), "late_path_early");
    let (stdout, stderr) = lines(&output);
    assert_eq!(
        (output.status.code(), stdout.as_str(), stderr.as_str()),
        (Some(1), "", DIVISION_BY_ZERO)
    );
    // Through the hook: one release, the one of `a`.
    let (_, compiled, options) = compile(&program(LATE_PATH, "0"), "late_path_early_hook");
    let output = run_hooked(&link_hooked(&compiled, &options, 0));
    let (stdout, stderr) = lines(&output);
    assert_eq!(
        (
            output.status.code(),
            stdout.as_str(),
            stderr.matches(RELEASED).count()
        ),
        (Some(1), "", 1),
        "{stderr}"
    );
    // The second call fails: `b` holds its block, its flag is set, and the
    // ladder releases it once under the flag.
    let (_, _, output) = native(&program(LATE_PATH, "1"), "late_path_late");
    let (stdout, stderr) = lines(&output);
    assert_eq!(
        (output.status.code(), stdout.as_str(), stderr.as_str()),
        (Some(1), "", DIVISION_BY_ZERO)
    );
    // Through the hook: two releases, one per owner.
    let (_, compiled, options) = compile(&program(LATE_PATH, "1"), "late_path_late_hook");
    let output = run_hooked(&link_hooked(&compiled, &options, 0));
    let (stdout, stderr) = lines(&output);
    assert_eq!(
        (
            output.status.code(),
            stdout.as_str(),
            stderr.matches(RELEASED).count()
        ),
        (Some(1), "", 2),
        "{stderr}"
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
    // `b` holds nothing on the error edge of its own allocation: under its
    // flag, the one flag of the function; `a` is released at its last use
    // before and no rung names it.
    assert_eq!(hold.matches("alloca i8").count(), 1, "{hold}");
    let err = block(hold, "b_err");
    assert_eq!(err.matches(R21_CALL).count(), 0, "{err}");
    under_a_flag(hold, err, "b");
    assert!(!err.contains("ptr %owner.a."), "{err}");
    assert!(
        ladder_labels(hold, ".release").len() == 1,
        "one rung in the ladder:\n{hold}"
    );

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

#[test]
fn an_owner_held_across_a_failing_print_is_released_once() {
    // The lowered text: the print of line 6 branches to the block of error
    // handling on its failure, where the ladder releases `a` under its flag
    // (it holds nothing on the error edge of its own allocation).
    let (plan, compiled, options) = compile(&program(ACROSS_A_PRINT, "7"), "failing_print");
    let hold = function_text(&compiled.ir_before, "failing_print", "hold");
    // One release on the ordinary path (the last use of `a` in the `return`)
    // and one in the ladder.
    assert_eq!(plan.release_count, 2, "{plan:?}");
    assert_eq!(hold.matches(R21_CALL).count(), 2, "{hold}");
    assert_eq!(hold.matches("alloca i8").count(), 1, "{hold}");
    let print = hold.find(R3_CALL).expect("the print");
    assert!(
        branch_after(hold, print).contains("label %b_err"),
        "the failure of the print enters the block of error handling:\n{hold}"
    );
    let err = block(hold, "b_err");
    assert_eq!(err.matches(R21_CALL).count(), 0, "{err}");
    under_a_flag(hold, err, "a");
    assert!(
        block(hold, &after_of(&rung_label(hold, "a"))).contains("ret i64"),
        "{hold}"
    );

    // The native run: the standard output cannot be written, R3 fails and
    // the owner held across the print is released exactly once.
    let output = run_output_failing(&link_hooked(&compiled, &options, 0));
    let (stdout, stderr) = lines(&output);
    assert_eq!(output.status.code(), Some(1), "{stderr}");
    assert!(
        stderr.contains("failed writing to stdout"),
        "the error of the print is reported: {stderr}"
    );
    assert_eq!(stdout, "");
    assert_eq!(
        stderr.matches(RELEASED).count(),
        1,
        "`a` is released once, by the ladder: {stderr}"
    );
    // The control: the print succeeds (`7`), the module body prints the
    // result of `hold` (`1`), and the ordinary path releases the owner once,
    // at its last use.
    let output = run_hooked(&link_hooked(&compiled, &options, 0));
    let (stdout, stderr) = lines(&output);
    assert_eq!(
        (
            output.status.code(),
            stdout.as_str(),
            stderr.matches(RELEASED).count()
        ),
        (Some(0), "7\n1\n", 1),
        "{stderr}"
    );
}

#[test]
fn an_owner_held_across_a_failing_allocation_is_released_once() {
    // The lowered text: each allocation branches to the block of error
    // handling on its failure. The ladder releases `a` under its flag: it
    // holds its block on the error edge of the allocation of `b` and nothing
    // on the one of its own allocation, where the flag is clear.
    let (plan, compiled, options) = compile(&program(ACROSS_AN_ALLOCATION, "1"), "failing_alloc");
    let hold = function_text(&compiled.ir_before, "failing_alloc", "hold");
    // Two releases on the ordinary path (the last uses of `a` and `b` in the
    // `return`) and one in the ladder.
    assert_eq!(plan.release_count, 3, "{plan:?}");
    assert_eq!(hold.matches(R21_CALL).count(), 3, "{hold}");
    assert_eq!(hold.matches(R20_CALL).count(), 2, "{hold}");
    assert_eq!(hold.matches("alloca i8").count(), 1, "{hold}");
    for allocation in hold.match_indices(R20_CALL) {
        assert!(
            branch_after(hold, allocation.0).contains("label %b_err"),
            "the failure of the allocation enters the block of error handling:\n{hold}"
        );
    }
    let err = block(hold, "b_err");
    assert_eq!(err.matches(R21_CALL).count(), 0, "{err}");
    under_a_flag(hold, err, "a");
    assert!(ladder_labels(hold, ".release").len() == 1, "{hold}");
    assert!(
        block(hold, &after_of(&rung_label(hold, "a"))).contains("ret i64"),
        "{hold}"
    );

    // The native run: the second allocation, the one of `b`, fails with the
    // error 13 and the owner held across it is released exactly once.
    let output = run_hooked(&link_hooked(&compiled, &options, 2));
    let (stdout, stderr) = lines(&output);
    assert_eq!(
        (output.status.code(), stdout.as_str()),
        (Some(1), ""),
        "{stderr}"
    );
    assert!(
        stderr.contains("error: size limit exceeded: "),
        "the error of the allocation is reported: {stderr}"
    );
    assert_eq!(
        stderr.matches(RELEASED).count(),
        1,
        "`a` is released once, by the ladder: {stderr}"
    );
    // The control: no failure, and the ordinary path releases each owner
    // once, at its last use.
    let output = run_hooked(&link_hooked(&compiled, &options, 0));
    let (stdout, stderr) = lines(&output);
    assert_eq!(
        (
            output.status.code(),
            stdout.as_str(),
            stderr.matches(RELEASED).count()
        ),
        (Some(0), "3\n", 2),
        "{stderr}"
    );
}

/// An owner held across a division that fails is released exactly once
/// (AZ-0145, section 3.6, rule 8; V2 of the review VERIFY-57). The lowered
/// text binds the edge: the block that raises enters the block of error
/// handling, whose ladder releases the owner under its drop flag (it holds
/// nothing on the error edge of its own allocation). Before the repair, the
/// block that raised made the error return itself: the plan of these sources
/// held no ladder, and `? hold(0)` ended with status 1 and 0 releases. The
/// native run binds the count for each division of the language; the control
/// binds the ordinary path.
#[test]
fn an_owner_held_across_a_failing_division_is_released_once() {
    for (index, (division, error, service)) in DIVISIONS.iter().enumerate() {
        let hold = across_a_division(division);
        let tag = format!("failing_division_{index}");
        let (plan, compiled, options) = compile(&program(&hold, "0"), &tag);
        let text = function_text(&compiled.ir_before, &tag, "hold");
        // One release on the ordinary path (the last use of `a` in the
        // `return`) and one in the ladder, under the one drop flag.
        assert_eq!(plan.release_count, 2, "{division}: {plan:?}");
        assert_eq!(text.matches(R21_CALL).count(), 2, "{division}:\n{text}");
        assert_eq!(text.matches("alloca i8").count(), 1, "{division}:\n{text}");
        assert_eq!(
            plan.ladder.as_ref().map(|ladder| ladder.entries.clone()),
            Some(vec![release_plan::ReleaseEntry {
                owner: "a".to_owned(),
                element: azro_ir::Type::Int,
                align: 8,
                mode: azro_ownership::ReleaseMode::IfFlag(0),
                clears: Vec::new(),
            }]),
            "{division}: {plan:?}"
        );
        // The block that raises is the error edge of the division: it enters
        // the block of error handling, which names it among its predecessors.
        let code = if *error == MODULO_BY_ZERO {
            azro_ir::ErrorCode::ModByZero
        } else {
            azro_ir::ErrorCode::DivByZero
        };
        // Through R5 or R6, the status of the service is tested and its
        // failure branches to the block of error handling, like a print.
        let enters = if service.is_empty() {
            raise_enters_the_error_block(text, code)
        } else {
            text.match_indices(*service)
                .any(|(at, _)| branch_after(text, at).contains("label %b_err"))
        };
        assert!(
            enters,
            "{division}: the error edge of the division does not enter the block of error \
             handling:\n{text}"
        );
        let err = block(text, "b_err");
        assert_eq!(err.matches(R21_CALL).count(), 0, "{division}: {err}");
        under_a_flag(text, err, "a");
        assert!(
            block(text, &after_of(&rung_label(text, "a"))).contains("ret i64"),
            "{division}:\n{text}"
        );
        // The native run: the divisor is zero, the division fails, and the
        // owner held across it is released exactly once, by the ladder.
        let output = run_hooked(&link_hooked(&compiled, &options, 0));
        let (stdout, stderr) = lines(&output);
        assert_eq!(
            (
                output.status.code(),
                stdout.as_str(),
                stderr.matches(RELEASED).count(),
                stderr.replace(RELEASED, "").as_str(),
            ),
            (Some(1), "", 1, *error),
            "{division}: {stderr}"
        );
        // The control: the divisor is 2, the ordinary path releases the
        // owner once, at its last use.
        let (_, compiled, options) = compile(&program(&hold, "2"), &format!("{tag}_ok"));
        let output = run_hooked(&link_hooked(&compiled, &options, 0));
        let (stdout, stderr) = lines(&output);
        assert_eq!(
            (
                output.status.code(),
                stdout.as_str(),
                stderr.matches(RELEASED).count(),
                stderr.replace(RELEASED, "").as_str(),
            ),
            (Some(0), "1\n", 1, ""),
            "{division}: {stderr}"
        );
    }
}

/// A8 (AZ-0145, TYPES-20): a last use of the owner that precedes the
/// division of its statement. Before, the site of the whole `return` stood
/// after the division: the plan held `flags=0 sites=1 ladder=None` and
/// `? hold(0)` ended with status 1 and 0 releases. The release now precedes
/// the operation that may fail.
const LAST_USE_BEFORE_THE_DIVISION: &str =
    "fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    return *a + 4 // c\n\n";

#[test]
fn a_last_use_before_a_division_of_its_statement_is_released_before_it() {
    let hold = LAST_USE_BEFORE_THE_DIVISION;
    let (plan, compiled, options) = compile(&program(hold, "0"), "last_use_before_division");
    let text = function_text(&compiled.ir_before, "last_use_before_division", "hold");
    assert_eq!(plan.flags.len(), 0, "{plan:?}");
    assert!(plan.ladder.is_none(), "{plan:?}");
    assert_eq!(plan.sites.len(), 1, "{plan:?}");
    assert_eq!(plan.release_count, 1, "{plan:?}");
    assert_eq!(text.matches(R21_CALL).count(), 1, "{text}");
    assert_eq!(text.matches("alloca i8").count(), 0, "{text}");
    let release = text.find(R21_CALL).expect("the release");
    let division = text.find("@azro_num_floor_div_i64(").expect("the division");
    assert!(release < division, "{text}");
    let output = run_hooked(&link_hooked(&compiled, &options, 0));
    let (stdout, stderr) = lines(&output);
    assert_eq!(
        (
            output.status.code(),
            stdout.as_str(),
            stderr.matches(RELEASED).count(),
            stderr.replace(RELEASED, "").as_str()
        ),
        (Some(1), "", 1, DIVISION_BY_ZERO),
        "{stderr}"
    );
    let (_, compiled, options) = compile(&program(hold, "2"), "last_use_before_division_ok");
    let output = run_hooked(&link_hooked(&compiled, &options, 0));
    let (stdout, stderr) = lines(&output);
    assert_eq!(
        (
            output.status.code(),
            stdout.as_str(),
            stderr.matches(RELEASED).count()
        ),
        (Some(0), "3\n", 1),
        "{stderr}"
    );
    // The shapes of the probe that released once keep their one release.
    for (name, tail, error) in [
        (
            "arg",
            "let t = boom(4 // c)\n    return *a\n\n",
            DIVISION_BY_ZERO,
        ),
        (
            "cond",
            "if 4 // c == 2:\n        return *a\n    return *a\n\n",
            DIVISION_BY_ZERO,
        ),
        ("ret_before", "return 4 // c + *a\n\n", DIVISION_BY_ZERO),
        ("mod", "let t = 4 % c\n    return *a\n\n", MODULO_BY_ZERO),
    ] {
        let hold =
            format!("fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    {tail}");
        let (plan, compiled, options) = compile(&program(&hold, "0"), &format!("probe_{name}"));
        assert_eq!(plan.flags.len(), 1, "{name}: {plan:?}");
        assert!(plan.ladder.is_some(), "{name}: {plan:?}");
        let output = run_hooked(&link_hooked(&compiled, &options, 0));
        let (stdout, stderr) = lines(&output);
        assert_eq!(
            (
                output.status.code(),
                stdout.as_str(),
                stderr.matches(RELEASED).count(),
                stderr.replace(RELEASED, "").as_str()
            ),
            (Some(1), "", 1, error),
            "{name}: {stderr}"
        );
    }
}

/// C1 of the review VERIFY-64 (AZ-0145, TYPES-20): a last use of the owner
/// that precedes, in another block of the ownership body, a division that
/// may fail: a conditional expression or a short-circuit operand of the
/// statement of the last use. Before, the site of the whole `return` stood
/// after the join: `? hold(1)` ended with status 1 and 0 releases. The
/// release now runs at the entry of the terminator of the block of the last
/// read, before its branch, so each error edge finds the block released.
const LAST_USE_BEFORE_A_RAISING_OPERATION_OF_ANOTHER_BLOCK: &str = "fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
     return *a + (4 // (c - 1) if c > 0 else 1)\n\n";

#[test]
fn a_last_use_before_a_raising_operation_of_another_block_is_released_before_the_branch() {
    let hold = LAST_USE_BEFORE_A_RAISING_OPERATION_OF_ANOTHER_BLOCK;
    let (plan, compiled, options) = compile(&program(hold, "1"), "last_use_before_other_block");
    let text = function_text(&compiled.ir_before, "last_use_before_other_block", "hold");
    // One site: the entry of the terminator of the entry block, the block of
    // the read, before the branch of the conditional expression. No flag and
    // no ladder: the owner holds nothing on the error edge of its allocation
    // and is released before the error edge of the division.
    assert_eq!(plan.flags.len(), 0, "{plan:?}");
    assert!(plan.ladder.is_none(), "{plan:?}");
    assert_eq!(plan.sites.len(), 1, "{plan:?}");
    assert_eq!(plan.release_count, 1, "{plan:?}");
    assert_eq!(plan.sites[0].point.block, "entry", "{plan:?}");
    assert_eq!(plan.sites[0].point.index, 5, "{plan:?}");
    assert_eq!(text.matches(R21_CALL).count(), 1, "{text}");
    assert_eq!(text.matches("alloca i8").count(), 0, "{text}");
    // The release is the last instruction of the block of the read, after
    // the comparison of the header and right before the branch of the
    // conditional expression that leads to the division. LLVM prints the
    // blocks in the order it created them, so the text is read per block.
    let text_lines: Vec<&str> = text.lines().collect();
    let release = text_lines
        .iter()
        .position(|line| line.contains(R21_CALL))
        .expect("the release");
    let header = text_lines
        .iter()
        .position(|line| line.contains("icmp sgt i64"))
        .expect("the comparison of the header");
    assert!(
        header < release,
        "the release follows the read and the header:\n{text}"
    );
    assert!(
        text_lines[release + 1].trim_start().starts_with("br i1"),
        "the release precedes the branch of the conditional expression:\n{text}"
    );
    assert!(
        text.contains("@azro_num_floor_div_i64("),
        "the division raises through R5:\n{text}"
    );
    // The failure: the divisor is zero, the division fails, and the owner is
    // released exactly once, before the error edge.
    let output = run_hooked(&link_hooked(&compiled, &options, 0));
    let (stdout, stderr) = lines(&output);
    assert_eq!(
        (
            output.status.code(),
            stdout.as_str(),
            stderr.matches(RELEASED).count(),
            stderr.replace(RELEASED, "").as_str()
        ),
        (Some(1), "", 1, DIVISION_BY_ZERO),
        "{stderr}"
    );
    // The controls: each arm of the conditional expression releases the
    // owner once on the ordinary path.
    for (argument, expected) in [("2", "5\n"), ("0", "2\n")] {
        let tag = format!("last_use_before_other_block_{argument}");
        let (plan, compiled, options) = compile(&program(hold, argument), &tag);
        assert_eq!(plan.sites[0].point.index, 5, "{plan:?}");
        let output = run_hooked(&link_hooked(&compiled, &options, 0));
        let (stdout, stderr) = lines(&output);
        assert_eq!(
            (
                output.status.code(),
                stdout.as_str(),
                stderr.matches(RELEASED).count()
            ),
            (Some(0), expected, 1),
            "{stderr}"
        );
    }
    // A short-circuit operand: the division lies in the block the `and`
    // reaches when its left operand holds.
    let hold = "fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
                return *a + (1 if (c == 0 and 4 // c > 1) else 0)\n\n";
    for (argument, code, expected) in [("0", 1, ""), ("1", 0, "1\n")] {
        let tag = format!("last_use_before_short_circuit_{argument}");
        let (plan, compiled, options) = compile(&program(hold, argument), &tag);
        assert_eq!(plan.sites.len(), 1, "{plan:?}");
        assert_eq!(plan.sites[0].point.block, "entry", "{plan:?}");
        assert_eq!(plan.sites[0].point.index, 5, "{plan:?}");
        let output = run_hooked(&link_hooked(&compiled, &options, 0));
        let (stdout, stderr) = lines(&output);
        assert_eq!(
            (
                output.status.code(),
                stdout.as_str(),
                stderr.matches(RELEASED).count(),
                stderr.replace(RELEASED, "").as_str()
            ),
            (
                Some(code),
                expected,
                1,
                if code == 1 { DIVISION_BY_ZERO } else { "" }
            ),
            "{stderr}"
        );
    }
    // Both arms read the owner and the join divides: one site at the end of
    // each arm, and the owner is released once on each path.
    let hold = "fn hold(c: int, d: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
                return (*a if c else *a) + 4 // d\n\n";
    for (arguments, code, expected) in [
        ("1, 0", 1, ""),
        ("0, 0", 1, ""),
        ("1, 2", 0, "3\n"),
        ("0, 2", 0, "3\n"),
    ] {
        let tag = format!(
            "last_use_before_other_block_arms_{}",
            arguments.replace(", ", "_")
        );
        let source = format!("{hold}? hold({arguments})\n");
        let (plan, compiled, options) = compile(&source, &tag);
        assert_eq!(plan.sites.len(), 2, "{plan:?}");
        assert_eq!(plan.sites[0].point.block, "b1", "{plan:?}");
        assert_eq!(plan.sites[1].point.block, "b2", "{plan:?}");
        let output = run_hooked(&link_hooked(&compiled, &options, 0));
        let (stdout, stderr) = lines(&output);
        assert_eq!(
            (
                output.status.code(),
                stdout.as_str(),
                stderr.matches(RELEASED).count(),
                stderr.replace(RELEASED, "").as_str()
            ),
            (
                Some(code),
                expected,
                1,
                if code == 1 { DIVISION_BY_ZERO } else { "" }
            ),
            "{arguments}: {stderr}"
        );
    }
}

/// Whether the instruction of `text` at `at` stands in a block of the ladder
/// of the block of error handling (a label `ladder.`).
fn in_the_ladder(text: &str, at: usize) -> bool {
    let start = text[..at].rfind("\n\n").map_or(0, |start| start + 2);
    text[start..]
        .lines()
        .next()
        .is_some_and(|line| line.trim_start().starts_with("ladder."))
}

/// The positions in `text` of the calls of `needle` on the ordinary path:
/// outside the blocks of the ladder, in the order of the text.
fn ordinary_path(text: &str, needle: &str) -> Vec<usize> {
    text.match_indices(needle)
        .filter(|(at, _)| !in_the_ladder(text, *at))
        .map(|(at, _)| at)
        .collect()
}

/// The counts of the counting hook in the stderr of a run: its allocations
/// and its releases.
fn counts(stderr: &str) -> (usize, usize) {
    (
        stderr.matches(ALLOCATED).count(),
        stderr.matches(RELEASED).count(),
    )
}

/// AZ-0145 (BACKEND-75; F1 of the findings of BACKEND-73): an owner reassigned
/// from a read of itself, `a = alloc int(*a)`. The last use of the old block
/// is the read inside the statement that allocates the new one, so the site
/// of the old block lies inside that statement. The plan places its release
/// after the read and before the allocation (R20): on the ordinary path each
/// block is released once and the new block is read intact; on the error edge
/// of the new allocation the old block is released already and the ladder
/// releases nothing again. Before the repair the site resolved to the `after`
/// of the statement, after the new address was stored in the slot: the new
/// block was released before its read and released twice, and the first block
/// was never released. When the statement reads the owner after a call that
/// may fail, the old block is held across the call and the ladder releases it
/// there, under the drop flag the release of the site then clears.
#[test]
fn an_owner_reassigned_from_a_read_of_itself_releases_each_block_once() {
    let boom = "fn boom(x: int) -> int:\n    return 1 // x\n\n";
    // The reassignment, what `? hold(2)` prints, and the argument of `hold`
    // that makes the call of the statement fail (`boom(0)` raises): one
    // release on that failure, by the release of the site when it precedes
    // the call, by the ladder when the call precedes the read.
    for (name, reassignment, printed, failing_call) in [
        ("read", "a = alloc int(*a)", "2\n", None),
        ("sum", "a = alloc int(*a + 1)", "3\n", None),
        ("call", "a = alloc int(boom(*a))", "0\n", Some(0)),
        (
            "call_then_read",
            "a = alloc int(boom(c - 1) + *a)",
            "3\n",
            Some(1),
        ),
    ] {
        let source = |argument: u32| {
            format!(
                "{boom}fn hold(c: int) mem explicit -> int:\n    own a = alloc int(c)\n    \
                 {reassignment}\n    return *a\n\n? hold({argument})\n"
            )
        };
        let tag = format!("reassign_{name}");
        let (plan, compiled, options) = compile(&source(2), &tag);
        let hold = function_text(&compiled.ir_before, &tag, "hold");
        // The ordinary path: two allocations and two releases, the first of
        // them between the two allocations, the second after the last.
        let allocations = ordinary_path(hold, R20_CALL);
        let releases = ordinary_path(hold, R21_CALL);
        assert_eq!(
            (allocations.len(), releases.len()),
            (2, 2),
            "{name}: {hold}"
        );
        assert!(
            allocations[0] < releases[0]
                && releases[0] < allocations[1]
                && allocations[1] < releases[1],
            "{name}: the old block is released after its allocation and before the new one:\n{hold}"
        );
        // A call before the read keeps the old block until it returns: one
        // drop flag and one rung of the ladder; otherwise neither.
        let held_across_the_call = name == "call_then_read";
        assert_eq!(
            (
                ladder_labels(hold, ".release").len(),
                hold.matches("alloca i8").count(),
                plan.release_count
            ),
            (
                usize::from(held_across_the_call),
                usize::from(held_across_the_call),
                2 + usize::from(held_across_the_call)
            ),
            "{name}: {plan:?}\n{hold}"
        );
        // The native run: each block is released once and the new block is
        // read intact (`*a` of the new block is the old value).
        let output = run_hooked(&link_with_hook(
            &compiled,
            &options,
            "counted",
            &counting_hook(0),
        ));
        let (stdout, stderr) = lines(&output);
        assert_eq!(
            (
                output.status.code(),
                stdout.as_str(),
                counts(&stderr),
                stderr.replace(ALLOCATED, "").replace(RELEASED, "").as_str()
            ),
            (Some(0), printed, (2, 2), ""),
            "{name}: {stderr}"
        );
        // The new allocation fails (error 13): the old block was released
        // before R20 and the error edge releases nothing again.
        let output = run_hooked(&link_with_hook(
            &compiled,
            &options,
            "counted_fail",
            &counting_hook(2),
        ));
        let (stdout, stderr) = lines(&output);
        assert_eq!(
            (output.status.code(), stdout.as_str(), counts(&stderr)),
            (Some(1), "", (2, 1)),
            "{name}: {stderr}"
        );
        assert!(
            stderr.contains("error: size limit exceeded: "),
            "{name}: the error of the allocation is reported: {stderr}"
        );
        // The call of the statement fails: the old block is released once,
        // by the release of the site or by the ladder, and the new block is
        // never allocated.
        if let Some(argument) = failing_call {
            let tag = format!("reassign_{name}_call_fails");
            let (_, compiled, options) = compile(&source(argument), &tag);
            let output = run_hooked(&link_with_hook(
                &compiled,
                &options,
                "counted_call",
                &counting_hook(0),
            ));
            let (stdout, stderr) = lines(&output);
            assert_eq!(
                (
                    output.status.code(),
                    stdout.as_str(),
                    counts(&stderr),
                    stderr.replace(ALLOCATED, "").replace(RELEASED, "").as_str()
                ),
                (Some(1), "", (1, 1), DIVISION_BY_ZERO),
                "{name}: {stderr}"
            );
        }
    }
}

/// AZ-0145 (BACKEND-76; F1 of the review VERIFY-71): a plain reassignment of an
/// owner, `a = alloc int(c)`. The first block is never read: the analysis places
/// its site at the statement that defines it, and the plan releases it after
/// that statement, before the reassignment; the site carries the position of
/// the allocation that defines the block, so it does not move before that
/// allocation. Before the repair the plan refused the program by a false
/// `ReadAfterAllocation`. On the ordinary path each block is released once, the
/// first between the two allocations and the second after its read; when the
/// second allocation fails (R20) the first block is released already and the
/// error edge releases nothing again.
#[test]
fn a_plain_reassignment_of_an_owner_releases_each_block_once() {
    let source = "fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
                  a = alloc int(c)\n    return *a\n\n? hold(2)\n";
    let tag = "reassign_plain";
    let (plan, compiled, options) = compile(source, tag);
    let hold = function_text(&compiled.ir_before, &tag, "hold");
    // The ordinary path: two allocations and two releases, the first of them
    // between the two allocations, the second after the last.
    let allocations = ordinary_path(hold, R20_CALL);
    let releases = ordinary_path(hold, R21_CALL);
    assert_eq!((allocations.len(), releases.len()), (2, 2), "{hold}");
    assert!(
        allocations[0] < releases[0]
            && releases[0] < allocations[1]
            && allocations[1] < releases[1],
        "the first block is released after its allocation and before the second one:\n{hold}"
    );
    // Nothing is held across a statement that may fail: no drop flag, no rung
    // of the ladder, and the two releases of the sites.
    assert_eq!(
        (
            ladder_labels(hold, ".release").len(),
            hold.matches("alloca i8").count(),
            plan.release_count
        ),
        (0, 0, 2),
        "{plan:?}\n{hold}"
    );
    // The native run: `? hold(2)` prints the value of the second block, and
    // each block is released once.
    let output = run_hooked(&link_with_hook(
        &compiled,
        &options,
        "counted",
        &counting_hook(0),
    ));
    let (stdout, stderr) = lines(&output);
    assert_eq!(
        (
            output.status.code(),
            stdout.as_str(),
            counts(&stderr),
            stderr.replace(ALLOCATED, "").replace(RELEASED, "").as_str()
        ),
        (Some(0), "2\n", (2, 2), ""),
        "{stderr}"
    );
    // The second allocation fails (error 13): the first block was released
    // before R20, the second was never allocated, and the error edge releases
    // nothing again.
    let output = run_hooked(&link_with_hook(
        &compiled,
        &options,
        "counted_fail",
        &counting_hook(2),
    ));
    let (stdout, stderr) = lines(&output);
    assert_eq!(
        (output.status.code(), stdout.as_str(), counts(&stderr)),
        (Some(1), "", (2, 1)),
        "{stderr}"
    );
    assert!(
        stderr.contains("error: size limit exceeded: "),
        "the error of the allocation is reported: {stderr}"
    );
}
