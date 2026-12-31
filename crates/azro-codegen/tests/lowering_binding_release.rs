//! The lowered text of the store of a value built by the module body into a
//! module-level binding (AZ-0177): the slot of the maker of the value is
//! released right after the store, on each path that carries a handle, once
//! the binding roots the value (in the continuation of the service, after
//! its status), and each release is followed by the store of the handle that
//! names no slot into the slot it freed. A store of a value without a
//! handle names no release, a value the module body reads again after its
//! store keeps its slot, and a store in a loop names none. The native runs
//! bind that the value stays readable through its binding, however many
//! times it is read, and, under a hook that names each handle, that a handle
//! is released exactly once.

#![cfg(feature = "llvm23-1")]

mod common;

use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::Mutex;

use azro_codegen::abi::{self, PROGRAM_ENTRY, R19_RELEASE_HANDLE};
use azro_codegen::compile_source;
use azro_codegen::link::{c_compiler, link_executable, locate_runtime_staticlib};
use common::source;
use common::{PROGRAM_LIMIT_SECONDS, run_program_with_env};

static LLVM: Mutex<()> = Mutex::new(());

fn lock() -> std::sync::MutexGuard<'static, ()> {
    LLVM.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// The blocks of a lowered function, each with its label, the labels of its
/// predecessors as LLVM prints them, and its lines. LLVM omits the label of
/// the entry block of a function, whose lines go to the bucket the `define`
/// line opens.
fn blocks(text: &str) -> Vec<(String, Vec<String>, Vec<&str>)> {
    let mut blocks: Vec<(String, Vec<String>, Vec<&str>)> = Vec::new();
    for line in text.lines() {
        if line.is_empty() || line.starts_with(';') {
            continue;
        }
        if line.starts_with("define ") {
            blocks.push(("(the entry block)".to_owned(), Vec::new(), Vec::new()));
            continue;
        }
        if !line.starts_with([' ', '\t']) {
            if let Some((label, _)) = line.split_once(':')
                && !label.is_empty()
                && label.chars().all(|character| {
                    character.is_ascii_alphanumeric() || "_.$-".contains(character)
                })
            {
                let preds = line
                    .rsplit_once("preds = ")
                    .map_or_else(Vec::new, |(_, rest)| {
                        rest.split(',')
                            .map(|pred| pred.trim().trim_start_matches('%').to_owned())
                            .collect()
                    });
                blocks.push((format!("{label}:"), preds, Vec::new()));
            }
            continue;
        }
        if let Some((_, _, lines)) = blocks.last_mut() {
            lines.push(line.trim_start());
        }
    }
    blocks
}

/// The text of the module body of the lowered `text`: the program entry.
fn body_of(text: &str) -> String {
    let starts =
        |line: &str| line.starts_with("define ") && line.contains(&format!("@{PROGRAM_ENTRY}"));
    let at = text
        .lines()
        .position(starts)
        .unwrap_or_else(|| panic!("no program entry in:\n{text}"));
    let end = text
        .lines()
        .skip(at + 1)
        .position(|line| line.starts_with("define ") || line.starts_with("declare "))
        .map_or(text.lines().count(), |end| at + 1 + end);
    text.lines()
        .skip(at)
        .take(end - at)
        .collect::<Vec<_>>()
        .join("\n")
}

/// The lowered text before the pipeline of the program `source`, named
/// `tag`.
fn lowered(source: &str, tag: &str) -> String {
    let options = source::options(tag);
    let compiled = compile_source(source, tag, &options)
        .unwrap_or_else(|error| panic!("{tag}: the source does not compile: {error}"));
    let text = compiled.ir_before;
    let _ = std::fs::remove_dir_all(&options.out_dir);
    text
}

/// The calls of R19 among `lines`.
fn releases(lines: &[&str]) -> usize {
    lines
        .iter()
        .filter(|line| line.contains(&format!("@{R19_RELEASE_HANDLE}")))
        .count()
}

/// The calls of R19 among `lines` that the next line follows with the store
/// of no handle into a slot of `slots`: a release followed by its store.
fn releases_followed_by_their_store(lines: &[&str], slots: &str) -> usize {
    lines
        .windows(2)
        .filter(|pair| {
            pair[0].contains(&format!("@{R19_RELEASE_HANDLE}"))
                && pair[1].starts_with("store i64 0,")
                && pair[1].contains(&format!("ptr %{slots}"))
        })
        .count()
}

/// The number of handles each block of the module body `body` that returns
/// releases before its `ret`, in the order of the text.
fn exits(body: &str) -> Vec<usize> {
    blocks(body)
        .into_iter()
        .filter(|(_, _, lines)| lines.iter().any(|line| line.starts_with("ret")))
        .map(|(_, _, lines)| releases(&lines))
        .collect()
}

/// Compiles `source` (named `tag`), links it with the runtime and runs it
/// with `env` added to its environment.
fn native(source: &str, tag: &str, env: &[(&str, &str)]) -> Output {
    let options = source::options(tag);
    let program = options.out_dir.join("program");
    let compiled = compile_source(source, tag, &options)
        .unwrap_or_else(|error| panic!("{tag}: the source does not compile: {error}"));
    let runtime = locate_runtime_staticlib().expect("the runtime static library");
    link_executable(&compiled.object_path, &runtime, &program)
        .unwrap_or_else(|error| panic!("{tag}: the link failed: {error:?}"));
    let output = run_program_with_env(&program, PROGRAM_LIMIT_SECONDS, env)
        .unwrap_or_else(|error| panic!("{tag}: the program does not run: {error}"));
    let _ = std::fs::remove_dir_all(&options.out_dir);
    output
}

fn stdout_of(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).replace('\r', "")
}

fn stderr_of(output: &Output) -> String {
    String::from_utf8_lossy(&output.stderr).replace('\r', "")
}

/// The environments a program runs in: alone, and under the test hook of
/// the heap, which collects before every allocation.
const RUNS: [&[(&str, &str)]; 2] = [&[], &[("AZRO_HEAP_COLLECT_BEFORE_ALLOC", "1")]];

/// The hook of the releases of the native runs, linked between the
/// generated code and the runtime through `--wrap`: every call of R19 of
/// the generated code is announced on stderr with the handle it names.
const HOOK: &str = r#"
#include <stdint.h>
#include <stdio.h>

int32_t __real_azro_rt_release_handle(void *ctx, int64_t handle);

int32_t __wrap_azro_rt_release_handle(void *ctx, int64_t handle)
{
    fprintf(stderr, "handle-release %lld\n", (long long) handle);
    return __real_azro_rt_release_handle(ctx, handle);
}
"#;

/// Links `compiled` with the runtime and [`HOOK`], the link of
/// [`native`] with the object of the hook and its `--wrap` option.
fn link_hooked(
    compiled: &azro_codegen::CompiledSlice,
    options: &azro_codegen::CompileOptions,
) -> PathBuf {
    let dir = &options.out_dir;
    let shim = dir.join("handle_hook.c");
    let shim_object = dir.join("handle_hook.o");
    std::fs::write(&shim, HOOK).expect("the hook is written");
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
    let program = dir.join("program.hooked");
    let linked = Command::new(&compiler)
        .arg(&compiled.object_path)
        .arg(&shim_object)
        .arg("-Wl,--wrap=azro_rt_release_handle")
        .arg(runtime)
        .arg("-o")
        .arg(&program)
        .arg("-lpthread")
        .arg("-ldl")
        .arg("-lm")
        .arg(format!("-Wl,--undefined={}", abi::ABI_VERSION_SYMBOL))
        .output()
        .expect("the C compiler runs");
    assert!(
        linked.status.success(),
        "the link with the hook failed: {}",
        String::from_utf8_lossy(&linked.stderr)
    );
    program
}

/// A list built by the module body and bound is released by its store: the
/// continuation of the service of the store into the slot of the binding and
/// the continuation of the registration each hold one release of R19
/// followed by the store of no handle into the slot of the list; no block of
/// the paths of the store itself releases, since the service must succeed
/// first. The store of the scalar that follows names none. The slot is
/// still released by each exit of the module body, where it names no handle
/// from then on.
#[test]
fn a_store_of_a_built_value_releases_the_slot_of_its_maker_right_after_it() {
    let _guard = lock();
    let body = body_of(&lowered(
        "xs = [1, 2]\nxs = 5\nfn f()\n    ? xs\nf()\n? xs\n",
        "binding_release_text",
    ));
    let mut continuations = Vec::new();
    for (label, preds, lines) in blocks(&body) {
        let on_a_path = label.starts_with("global.");
        if on_a_path {
            assert_eq!(releases(&lines), 0, "{label}: a path of the store:\n{body}");
        }
        if releases_followed_by_their_store(&lines, "list.handle.") > 0 {
            assert!(
                preds.iter().any(|pred| {
                    pred.starts_with("global.store") || pred.starts_with("global.register")
                }),
                "{label} ({preds:?}): a release outside the continuation of the service:\n{body}"
            );
            continuations.push(label);
        }
    }
    assert_eq!(
        continuations.len(),
        2,
        "the store into the slot and the registration:\n{body}"
    );
    assert_eq!(
        exits(&body),
        vec![1, 1],
        "one slot, one release on each exit:\n{body}"
    );
}

/// A scalar carries no handle: its store opens no slot and names no release
/// anywhere in the module body, which holds no slot to release either.
#[test]
fn a_store_of_a_scalar_names_no_release() {
    let _guard = lock();
    let body = body_of(&lowered(
        "x = 1\nfn f()\n    ? x\n? f()\n",
        "binding_release_scalar",
    ));
    assert!(!body.contains(R19_RELEASE_HANDLE), "{body}");
}

/// A value the module body reads again after its store keeps its slot: the
/// store of the list into `ys` is followed by no release, and the two slots
/// of the module body (the list and the call of `f`) are released by the
/// exits alone.
#[test]
fn a_value_read_after_its_store_keeps_its_slot() {
    let _guard = lock();
    let body = body_of(&lowered(
        "xs = [1]\nys = xs\nxs = 0\n? ys\nfn f()\n    return ys\n? f()\n",
        "binding_release_kept",
    ));
    for (_, _, lines) in blocks(&body) {
        assert_eq!(
            releases_followed_by_their_store(&lines, "list.handle."),
            0,
            "no release after the store:\n{body}"
        );
    }
    assert_eq!(
        exits(&body),
        vec![2, 2],
        "the list and the call, on each exit:\n{body}"
    );
}

/// A store that stands in a loop names no release: the loop rule frees the
/// slot of the concatenation of the body before its next store (AZ-0154).
#[test]
fn a_store_in_a_loop_names_no_release() {
    let _guard = lock();
    let body = body_of(&lowered(
        "s = \"a\" + \"b\"\nlet i = 0\nwhile i < 3\n    s = \"c\" + \"d\"\n    i = i + 1\n\
         fn f()\n    return len(s)\n? f()\n",
        "binding_release_loop",
    ));
    for (_, _, lines) in blocks(&body) {
        assert_eq!(
            releases_followed_by_their_store(&lines, "concat.handle."),
            0,
            "no release after a store:\n{body}"
        );
    }
}

/// A value built by the module body and bound stays readable through its
/// binding after the release of the slot of its maker: a function reads it
/// twice, the binding takes a scalar and then another list (its slot is
/// emptied and taken again), a second binding keeps the closure it received
/// when the first binding takes another one. A function reads a binding as
/// the kind of its last store, so each program ends on a store of the kind
/// it reads. Alone and under the hook of the collector, where a pause
/// precedes every allocation.
#[test]
fn a_bound_value_stays_readable_through_its_binding_after_the_release_of_its_maker() {
    let _guard = lock();
    for (name, source, expected) in [
        (
            "read_twice",
            "xs = [1, 2]\nfn f()\n    ? xs\n    ? xs\nf()\nxs = 5\nxs = [3, 4]\nf()\n? xs\n",
            "[1, 2]\n[1, 2]\n[3, 4]\n[3, 4]\n[3, 4]\n",
        ),
        (
            "two_bindings",
            "fn make(n)\n    return x => x + n\ng = make(2)\nh = g\ng = make(3)\n\
             fn f()\n    return g(1) + h(1)\n? f()\n",
            "7\n",
        ),
    ] {
        for env in RUNS {
            let tag = if env.is_empty() {
                format!("binding_release_{name}")
            } else {
                format!("binding_release_{name}_hook")
            };
            let output = native(source, &tag, env);
            assert_eq!(stdout_of(&output), expected, "{tag}: {output:?}");
            assert_eq!(stderr_of(&output), "", "{tag}");
            assert_eq!(output.status.code(), Some(0), "{tag}");
        }
    }
}

/// Each handle is released exactly once (AZ-0177): a binding takes a list
/// twice, a scalar and a list again (the slot is emptied and taken again),
/// and a function prints the binding after each store of a list. Under the
/// hook, the handle of each list is named by one line, that of the release
/// of its store, and the three slots of the module body are released empty
/// at its exit: three lines name no handle. The store of the scalar
/// releases nothing.
#[test]
fn each_handle_of_a_value_bound_by_the_module_body_is_released_once() {
    let _guard = lock();
    let source = "xs = [1]\nxs = [2]\nfn f()\n    ? xs\nf()\nxs = 5\nxs = [3]\nf()\n";
    let options = source::options("binding_release_count");
    let compiled =
        compile_source(source, "binding_release_count", &options).expect("the source compiles");
    let program = link_hooked(&compiled, &options);
    for env in RUNS {
        let output =
            run_program_with_env(&program, PROGRAM_LIMIT_SECONDS, env).expect("the program runs");
        assert_eq!(stdout_of(&output), "[2]\n[3]\n", "{output:?}");
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        let stderr = stderr_of(&output);
        let mut handles: Vec<i64> = Vec::new();
        for line in stderr.lines() {
            let Some(handle) = line
                .strip_prefix("handle-release ")
                .and_then(|rest| rest.parse::<i64>().ok())
            else {
                panic!("a line of another kind on stderr: {stderr}");
            };
            handles.push(handle);
        }
        // A line per handle at the store of each list, and the three slots
        // of the module body, empty, at its exit; the status says no handle
        // was released twice.
        assert_eq!(handles.len(), 6, "{stderr}");
        assert!(handles[..3].iter().all(|handle| *handle != 0), "{stderr}");
        assert_eq!(&handles[3..], &[0, 0, 0], "{stderr}");
    }
    let _ = std::fs::remove_dir_all(&options.out_dir);
}
