//! The lowering of the comparison of two boxes with LLVM 23.1 (`llvm23-1`;
//! AZ-0099, slice 4e): the lowered text of the corpus case
//! `syntax_membership_and_identity` names R33 twice, R36 once, R32 once and
//! R34 three times, with the declarations of R33 to R36 and five releases
//! before each return (the four list literals and the one dict literal of
//! the case; the alias `let b = a` carries the handle of `a` and none of its
//! own); a `not in` and an `is not` are one `xor` after the call;
//! the lowered text of `lists_equality` names R35 once. Both cases run
//! natively against their recording, with and without the collections of the
//! test hook, and an ad hoc program prints the answers of every form.

#![cfg(feature = "llvm23-1")]

mod common;

use std::sync::Mutex;

use azro_codegen::abi;
use azro_codegen::abi::{
    R33_DECLARE, R33_LIST_HAS, R34_DECLARE, R34_IS_SAME, R35_DECLARE, R35_VALUE_EQ, R36_DECLARE,
    R36_STR_CONTAINS,
};
use azro_codegen::link::{link_executable, locate_runtime_staticlib};
use azro_codegen::{CompileOptions, Optimization, compile_source};
use common::source;
use common::{PROGRAM_LIMIT_SECONDS, run_program_with_env};

/// LLVM's target initialisation is not a per-context service: the tests of
/// this binary take this lock so that they do not initialise it concurrently.
static LLVM: Mutex<()> = Mutex::new(());

fn lock() -> std::sync::MutexGuard<'static, ()> {
    LLVM.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

fn options(tag: &str) -> CompileOptions {
    CompileOptions {
        optimization: Optimization::None,
        out_dir: std::env::temp_dir().join(format!("azro-compare-{tag}-{}", std::process::id())),
        stem: tag.to_owned(),
        target_triple: None,
    }
}

fn lowered(text: &str, tag: &str) -> String {
    let options = options(tag);
    let compiled = compile_source(text, "program", &options)
        .unwrap_or_else(|error| panic!("{tag}: does not compile: {error} ({error:?})"));
    let _ = std::fs::remove_dir_all(&options.out_dir);
    compiled.ir_before
}

fn count_text(text: &str, needle: &str) -> usize {
    text.lines().filter(|line| line.contains(needle)).count()
}

/// The number of handles each block that returns releases before its own
/// `ret`, one entry per return: the counter starts again at each `ret`, so
/// the error return and the normal return are counted apart.
fn releases_per_exit(text: &str) -> Vec<usize> {
    let mut releases = Vec::new();
    let mut current = 0;
    for line in text.lines().filter(|line| !line.starts_with(';')) {
        if line.starts_with("define ") {
            current = 0;
        } else if line.contains(&format!("call i32 @{}", abi::R19_RELEASE_HANDLE)) {
            current += 1;
        } else if line.trim_start().starts_with("ret ") || line.trim_start() == "ret void" {
            releases.push(current);
            current = 0;
        }
    }
    releases
}

/// A program compiled from `text`, linked with the runtime and run with
/// `env` in its environment.
fn native(text: &str, tag: &str, env: &[(&str, &str)]) -> std::process::Output {
    let options = CompileOptions {
        optimization: Optimization::Default,
        out_dir: std::env::temp_dir().join(format!("azro-compare-{tag}-{}", std::process::id())),
        stem: tag.to_owned(),
        target_triple: None,
    };
    let compiled = compile_source(text, tag, &options)
        .unwrap_or_else(|error| panic!("{tag}: does not compile: {error} ({error:?})"));
    let runtime = locate_runtime_staticlib().expect("the runtime static library");
    let program = options.out_dir.join("program");
    link_executable(&compiled.object_path, &runtime, &program)
        .unwrap_or_else(|error| panic!("{tag}: the link failed: {error:?}"));
    let output = run_program_with_env(&program, PROGRAM_LIMIT_SECONDS, env)
        .unwrap_or_else(|error| panic!("{tag}: the program does not run: {error}"));
    let _ = std::fs::remove_dir_all(&options.out_dir);
    output
}

const RUNS: [&[(&str, &str)]; 2] = [&[], &[("AZRO_HEAP_COLLECT_BEFORE_ALLOC", "1")]];

fn stdout_of(output: &std::process::Output) -> String {
    String::from_utf8_lossy(&output.stdout).replace('\r', "")
}

fn stderr_of(output: &std::process::Output) -> String {
    String::from_utf8_lossy(&output.stderr).replace('\r', "")
}

/// The recording of `case`: its `.out` and its `.status`.
fn recording(case: &str) -> (String, String) {
    let dir = source::dir_of(case);
    let out = std::fs::read_to_string(dir.join(format!("{case}.out"))).expect("the .out");
    let status = std::fs::read_to_string(dir.join(format!("{case}.status"))).expect("the .status");
    (out.replace('\r', ""), status.trim().to_owned())
}

#[test]
fn the_lowered_text_of_the_membership_case_names_the_services_as_counted() {
    let _guard = lock();
    let text = lowered(
        &source::source_of("syntax_membership_and_identity"),
        "membership_text",
    );
    for (service, calls) in [
        // The membership in a list goes through R12 since AZ-0354: R33 is
        // declared and never called by the lowering.
        (R33_LIST_HAS, 0),
        (abi::R12_DY_BINOP, 2),
        (R36_STR_CONTAINS, 1),
        (abi::R32_DICT_HAS, 1),
        (R34_IS_SAME, 3),
        (R35_VALUE_EQ, 0),
        (abi::R23_LIST_NEW, 4),
        (abi::R28_DICT_NEW, 1),
        (abi::R18_STR_CONCAT, 0),
    ] {
        assert_eq!(
            count_text(&text, &format!("call i32 @{service}")),
            calls,
            "{service} in:\n{text}"
        );
    }
    for (name, declaration) in [
        (R33_LIST_HAS, R33_DECLARE),
        (R34_IS_SAME, R34_DECLARE),
        (R35_VALUE_EQ, R35_DECLARE),
        (R36_STR_CONTAINS, R36_DECLARE),
    ] {
        let declared = text
            .lines()
            .find(|line| line.contains(name))
            .unwrap_or_else(|| panic!("{name} is not declared in:\n{text}"));
        assert!(declared.starts_with(declaration), "{declared}");
    }
    // Five handles, one per value of the case that carries one: the four
    // list literals (`[1, 2]` of the line 2, `[1]` of the lines 5 and 6 and
    // `[1]` of the line 9) and the dict literal of the line 4. The alias
    // `let b = a` is the value of `a` itself and takes no slot; the seven
    // printed answers are boxes without a handle. Each return, the error
    // return and the normal one, releases the five once: ten calls of R19
    // in the text, five before each `ret` (the lowered text of the run
    // 52804845823 shows `%list.handle.1` to `%4` and `%dict.handle.5`).
    let releases = releases_per_exit(&text);
    assert!(!releases.is_empty(), "no exit in:\n{text}");
    assert_eq!(
        releases.len(),
        2,
        "an error return and a normal return in:\n{text}"
    );
    for count in &releases {
        assert_eq!(*count, 5, "every exit releases five handles in:\n{text}");
    }
}

#[test]
fn a_negated_comparison_is_one_xor_after_its_call() {
    let _guard = lock();
    let text = lowered(
        &source::source_of("syntax_membership_and_identity"),
        "membership_xor",
    );
    // `3 not in [1]` and `a is not [1]`: two negations, each one `xor`.
    assert!(count_text(&text, "xor i1") >= 2, "{text}");
    let negated = lowered("? 2 in [1]\n", "membership_plain");
    assert_eq!(count_text(&negated, "xor i1"), 0, "{negated}");
}

#[test]
fn the_lowered_text_of_lists_equality_names_r35_once() {
    let _guard = lock();
    let text = lowered(&source::source_of("lists_equality"), "equality_text");
    assert_eq!(
        count_text(&text, &format!("call i32 @{R35_VALUE_EQ}")),
        1,
        "{text}"
    );
    // The case is `? [1, 2] == [1, 2]`: two list literals, so two calls of
    // R23 and two handle slots (`%list.handle.1` and `%2`); the printed
    // answer is a box without a handle. Each of the two returns releases the
    // two handles once: four calls of R19 in the text, two before each
    // `ret` (the lowered text of the run 52804845823).
    assert_eq!(
        count_text(&text, &format!("call i32 @{}", abi::R23_LIST_NEW)),
        2,
        "{text}"
    );
    assert_eq!(
        count_text(&text, &format!("call i32 @{R34_IS_SAME}")),
        0,
        "{text}"
    );
    let releases = releases_per_exit(&text);
    assert_eq!(
        releases.len(),
        2,
        "an error return and a normal return in:\n{text}"
    );
    for count in releases {
        assert_eq!(count, 2, "{text}");
    }
}

#[test]
fn the_membership_and_identity_case_runs_natively_against_its_recording() {
    let _guard = lock();
    let (out, status) = recording("syntax_membership_and_identity");
    assert_eq!(status, "ok");
    for env in RUNS {
        let output = native(
            &source::source_of("syntax_membership_and_identity"),
            "membership_native",
            env,
        );
        assert_eq!(
            output.status.code(),
            Some(0),
            "stderr: {}",
            stderr_of(&output)
        );
        assert_eq!(
            stdout_of(&output),
            out,
            "env {env:?}, stderr: {}",
            stderr_of(&output)
        );
    }
}

#[test]
fn lists_equality_runs_natively_against_its_recording() {
    let _guard = lock();
    let (out, status) = recording("lists_equality");
    assert_eq!(status, "ok");
    for env in RUNS {
        let output = native(&source::source_of("lists_equality"), "equality_native", env);
        assert_eq!(
            output.status.code(),
            Some(0),
            "stderr: {}",
            stderr_of(&output)
        );
        assert_eq!(
            stdout_of(&output),
            out,
            "env {env:?}, stderr: {}",
            stderr_of(&output)
        );
    }
}

/// Every form on one program: a list, its alias, a dict and a built string.
#[test]
fn every_form_of_the_slice_prints_its_answer_natively() {
    let _guard = lock();
    let program = "\
xs = [1, 2]
? 2 in xs
? 3 not in xs
? xs == [1, 2]
? xs != [1, 2]
let a = xs
? a is xs
? a is not xs
? [1, [2]] == [1, [2]]
d = {\"k\": 1}
? \"k\" in d
? \"z\" not in d
s = \"ca\" + \"t\"
? \"at\" in s
? \"at\" not in s
? 1 == 1.0
? null is null
";
    let expected =
        "true\ntrue\ntrue\nfalse\ntrue\nfalse\ntrue\ntrue\ntrue\ntrue\nfalse\ntrue\ntrue\n";
    for env in RUNS {
        let output = native(program, "every_form", env);
        assert_eq!(
            output.status.code(),
            Some(0),
            "env {env:?}, stderr: {}",
            stderr_of(&output)
        );
        assert_eq!(
            stdout_of(&output),
            expected,
            "env {env:?}, stderr: {}",
            stderr_of(&output)
        );
    }
}
