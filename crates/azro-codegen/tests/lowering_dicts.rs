//! The lowering of the dict forms with LLVM 23.1 (`llvm23-1`; AZ-0099,
//! slice 4d): the lowered text of the corpus case `dicts` names R28 six
//! times (six literals, the nested one counted twice), R30 six times (five
//! reads and the nested lookup), R31 twice, R29 twice and R32 twice, and no
//! concatenation of strings; every exit of the module body releases the
//! twelve handles of its six dicts and its six reads through R19 (the rule
//! of the handle); a dict crosses a boundary of function as a list does
//! (D-C10): an argument keeps the handle of its caller, a returned box
//! transfers its release to the receiver, a received dict a callee returns
//! is not taken by the function that received it, and the corpus cases of
//! the dict run natively against the runtime, with and without the
//! collections of the test hook.
#![cfg(feature = "llvm23-1")]

mod common;

use std::sync::Mutex;

use azro_codegen::abi;
use azro_codegen::link::{link_executable, locate_runtime_staticlib};
use azro_codegen::{CompileOptions, Optimization, compile_slice, compile_source};
use azro_ir::{Kind, Type};
use common::source;
use common::{FnBuilder, PROGRAM_LIMIT_SECONDS, module, run_program_with_env};

/// LLVM's target initialisation is not a per-context service: the tests of
/// this binary take this lock so that they do not initialise it concurrently.
static LLVM: Mutex<()> = Mutex::new(());

fn lock() -> std::sync::MutexGuard<'static, ()> {
    LLVM.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

fn options(tag: &str, line: u32) -> CompileOptions {
    CompileOptions {
        optimization: Optimization::None,
        out_dir: std::env::temp_dir()
            .join(format!("azro-dicts-{tag}-{}-{line}", std::process::id())),
        stem: tag.to_owned(),
        target_triple: None,
    }
}

fn lowered(case: &str, tag: &str, line: u32) -> String {
    let options = options(tag, line);
    let compiled = compile_source(&source::source_of(case), case, &options)
        .unwrap_or_else(|error| panic!("{case}: does not compile: {error} ({error:?})"));
    let _ = std::fs::remove_dir_all(&options.out_dir);
    compiled.ir_before
}

fn count_text(text: &str, needle: &str) -> usize {
    text.lines().filter(|line| line.contains(needle)).count()
}

/// The text of a module as LLVM prints it, split into its blocks: `(label,
/// lines)`, as the test of the lists reads them.
fn blocks(text: &str) -> Vec<(String, Vec<&str>)> {
    let mut blocks: Vec<(String, Vec<&str>)> = Vec::new();
    for line in text.lines() {
        if line.is_empty() || line.starts_with(';') {
            continue;
        }
        if line.starts_with("define ") {
            blocks.push(("(the entry block)".to_owned(), Vec::new()));
            continue;
        }
        if !line.starts_with([' ', '\t']) {
            if let Some((label, _)) = line.split_once(':')
                && !label.is_empty()
                && label.chars().all(|character| {
                    character.is_ascii_alphanumeric() || "_.$-".contains(character)
                })
            {
                blocks.push((format!("{label}:"), Vec::new()));
            }
            continue;
        }
        if let Some((_, lines)) = blocks.last_mut() {
            lines.push(line.trim_start());
        }
    }
    blocks
}

fn count(lines: &[&str], needle: &str) -> usize {
    lines.iter().filter(|line| line.contains(needle)).count()
}

/// The handle slots of the frame in `text`: an `alloca i64` of the entry
/// block followed by the store of no handle into it. An error return
/// releases each of them (rule M5).
fn slot_count(text: &str) -> usize {
    text.lines()
        .zip(text.lines().skip(1))
        .filter(|(alloca, stored)| {
            alloca.contains("alloca i64") && stored.trim_start().starts_with("store i64 0, ptr %")
        })
        .count()
}

/// The releases among `lines` that empty a slot: each is followed by the
/// store into the slot it frees, the loop rule (AZ-0154), the store into a
/// binding (AZ-0177) or the end of the statement of a temporary (AZ-0184).
fn emptied_pairs(lines: &[&str]) -> usize {
    lines
        .windows(2)
        .filter(|pair| {
            pair[0].contains(&format!("@{}", abi::R19_RELEASE_HANDLE))
                && pair[1].starts_with("store i64 ")
        })
        .count()
}

/// Every block of `text` that returns releases exactly the handles still
/// live at its exit, and no other block releases any; at least `exits` blocks
/// return (the pipeline may merge blocks, so the count is asserted on the IR
/// before it alone). `handles` is that number at a return. The error return
/// (`b_err`, the block of error handling) releases every slot of the frame,
/// [`slot_count`] of them: an error edge may stop a statement before its
/// temporary is released (A10). A release that empties a slot
/// ([`emptied_pairs`]) counts for no exit: a temporary released at the end
/// of its statement is released there and nowhere else (AZ-0184).
fn every_exit_releases(text: &str, handles: usize, exits: usize) {
    let slots = slot_count(text);
    let mut exits_seen = 0;
    for (label, lines) in blocks(text) {
        let releases = count(&lines, &format!("call i32 @{}", abi::R19_RELEASE_HANDLE));
        let emptied = emptied_pairs(&lines);
        let returns = lines.iter().filter(|line| line.starts_with("ret")).count();
        if returns == 0 {
            assert_eq!(
                releases, emptied,
                "{label}: a block that does not exit releases only before a store"
            );
            continue;
        }
        exits_seen += 1;
        assert_eq!(returns, 1, "{label}: one return per exit block");
        let live = if label == "b_err:" { slots } else { handles };
        assert_eq!(
            releases - emptied,
            live,
            "{label}: every exit releases the handles still live at the exit ({slots} slots)"
        );
        let last_release = lines
            .iter()
            .rposition(|line| line.contains(&format!("@{}", abi::R19_RELEASE_HANDLE)));
        let ret_at = lines
            .iter()
            .position(|line| line.starts_with("ret"))
            .expect("the ret");
        assert!(
            last_release.is_none_or(|at| at < ret_at),
            "{label}: the releases precede the return"
        );
    }
    assert!(
        exits_seen >= exits,
        "{exits_seen} blocks return, at least {exits} expected: {text}"
    );
}

/// The corpus cases of the dict, with the output the corpus records.
const CASES: [&str; 7] = [
    "dicts",
    "dict_missing_key",
    "dict_multi_key_lookups",
    "syntax_dict_attribute_access",
    "dict_argument",
    "dict_return",
    "dict_return_owned",
];

/// The lowered text of `dicts` before the pipeline: the calls of R28 to R32
/// as the translation counts them, the declarations of the five services, no
/// concatenation, and twelve releases before each return of the body.
#[test]
fn the_lowered_text_of_dicts_names_the_dict_services_as_counted() {
    let _guard = lock();
    let text = lowered("dicts", "dicts_text", line!());
    for (service, calls) in [
        (abi::R28_DICT_NEW, 6),
        (abi::R30_DICT_GET, 6),
        (abi::R31_DICT_SET, 2),
        (abi::R29_DICT_LEN, 2),
        (abi::R32_DICT_HAS, 2),
        (abi::R18_STR_CONCAT, 0),
        (abi::R23_LIST_NEW, 0),
    ] {
        assert_eq!(
            count_text(&text, &format!("call i32 @{service}")),
            calls,
            "{service} in:\n{text}"
        );
    }
    for line in text.lines().filter(|line| line.contains("azro_str_concat")) {
        assert!(line.starts_with(abi::R18_DECLARE), "{line}");
    }
    for declaration in [
        abi::R28_DECLARE,
        abi::R29_DECLARE,
        abi::R30_DECLARE,
        abi::R31_DECLARE,
        abi::R32_DECLARE,
    ] {
        assert!(text.contains(declaration), "{declaration} in:\n{text}");
    }
    // Six dicts and six reads: twelve handle slots. Ten of them are
    // temporaries, released at the end of their statement (AZ-0184); the two
    // dicts a name reads again, `person` and the nested one, are released by
    // the normal return, and every slot by the error return, before its `ret`.
    every_exit_releases(&text, 2, 2);
}

/// The lowered text of the three cases of a boundary of function: no list is
/// built, and the dict services alone are named except in the arms of the
/// dispatches. A subscript on a box the IR does not state the kind of (a
/// `dict` parameter, a dict a callee returned) is lowered as a dispatch on
/// the kind byte (AZ-0099, TYPES-19; the decision (333)): its arm of a list
/// names the list service once. So the calls of a list service are counted
/// per subscript of that kind: the store through the `dict` parameter of
/// `add` (`dict_argument`); the two reads of the dict `build` returned
/// (`dict_return`); the two reads of the dicts `choose` returned
/// (`dict_return_owned`).
#[test]
fn the_lowered_text_of_the_boundary_cases_names_a_list_service_in_the_dispatch_arm_alone() {
    let _guard = lock();
    for (case, list_get, list_set) in [
        ("dict_argument", 0, 1),
        ("dict_return", 2, 0),
        ("dict_return_owned", 2, 0),
    ] {
        let text = lowered(case, case, line!());
        for (service, calls) in [
            (abi::R23_LIST_NEW, 0),
            (abi::R25_LIST_GET, list_get),
            (abi::R26_LIST_SET, list_set),
            (abi::R27_LIST_APPEND, 0),
        ] {
            assert_eq!(
                count_text(&text, &format!("call i32 @{service}")),
                calls,
                "{service} in {case}:\n{text}"
            );
        }
        assert!(
            count_text(&text, &format!("call i32 @{}", abi::R28_DICT_NEW)) >= 1,
            "{case}:\n{text}"
        );
    }
}

fn native_source(case: &str, tag: &str, env: &[(&str, &str)]) -> std::process::Output {
    let options = CompileOptions {
        optimization: Optimization::Default,
        out_dir: std::env::temp_dir().join(format!("azro-dicts-{tag}-{}", std::process::id())),
        stem: tag.to_owned(),
        target_triple: None,
    };
    let compiled = compile_source(&source::source_of(case), case, &options)
        .unwrap_or_else(|error| panic!("{case}: does not compile: {error} ({error:?})"));
    let runtime = locate_runtime_staticlib().expect("the runtime static library");
    let program = options.out_dir.join("program");
    link_executable(&compiled.object_path, &runtime, &program)
        .unwrap_or_else(|error| panic!("{tag}: the link failed: {error:?}"));
    let output = run_program_with_env(&program, PROGRAM_LIMIT_SECONDS, env)
        .unwrap_or_else(|error| panic!("{tag}: the program does not run: {error:?}"));
    let _ = std::fs::remove_dir_all(&options.out_dir);
    output
}

fn stdout_of(output: &std::process::Output) -> String {
    String::from_utf8_lossy(&output.stdout).replace('\r', "")
}

fn stderr_of(output: &std::process::Output) -> String {
    String::from_utf8_lossy(&output.stderr).replace('\r', "")
}

/// The environments a program runs in: alone, and under the test hook of
/// the heap, which collects before every allocation.
const RUNS: [&[(&str, &str)]; 2] = [&[], &[("AZRO_HEAP_COLLECT_BEFORE_ALLOC", "1")]];

/// The output the corpus records for each case that prints (`dicts.az`
/// prints single-key dicts alone: the order of several keys is not compared).
const RECORDED: [(&str, &str); 6] = [
    (
        "dicts",
        "{'name': 'Ada'}\nAda\n1\nBob\n2\n36\ntrue\nfalse\n{}\n{1: 'one'}\none\n7\n",
    ),
    (
        "dict_multi_key_lookups",
        "3\n1\n2\n3\ntrue\nfalse\n6\n20\n3\n",
    ),
    ("syntax_dict_attribute_access", "3\n"),
    ("dict_argument", "3\n3\n"),
    ("dict_return", "2\n5\n6\n"),
    ("dict_return_owned", "1\n9\n1\n"),
];

/// Every corpus case of the dict runs natively against its recording, alone
/// and under the hook of the collector, which moves the dict and the values
/// its entries name before every allocation; the absent key stops the
/// program with the recorded error.
#[test]
fn the_dict_cases_run_natively_under_the_hook() {
    let _guard = lock();
    for case in CASES {
        for env in RUNS {
            let output = native_source(case, case, env);
            let stderr = stderr_of(&output);
            if case == "dict_missing_key" {
                assert_eq!(stdout_of(&output), "", "{case}: {stderr}");
                assert_eq!(output.status.code(), Some(1), "{case}: {stderr}");
                assert_eq!(stderr, "error: key not found: `z`\n", "{case}");
            } else {
                assert_eq!(
                    stdout_of(&output),
                    RECORDED
                        .iter()
                        .find(|(name, _)| *name == case)
                        .expect("recorded")
                        .1,
                    "{case}: {stderr}"
                );
                assert_eq!(output.status.code(), Some(0), "{case}: {stderr}");
                assert!(stderr.is_empty(), "{case}: {stderr}");
            }
        }
    }
}

/// What a block that returns does: `Value` returns a box the function
/// computed, `Error` the all-zero box of an error return (4.1), `Nothing`
/// no value at all.
#[derive(Debug, PartialEq)]
enum Exit {
    Value,
    Error,
    Nothing,
}

/// Every block of `text` that returns, with the number of handles it
/// releases before it and what it returns.
fn exits(text: &str) -> Vec<(usize, Exit)> {
    blocks(text)
        .into_iter()
        .filter_map(|(_, lines)| {
            let ret = lines.iter().find(|line| line.starts_with("ret"))?;
            let exit = if ret.contains("zeroinitializer") {
                Exit::Error
            } else if ret.trim() == "ret void" {
                Exit::Nothing
            } else {
                Exit::Value
            };
            Some((
                count(&lines, &format!("call i32 @{}", abi::R19_RELEASE_HANDLE)),
                exit,
            ))
        })
        .collect()
}

/// A hand-built module compiled to its text before the pipeline.
fn lowered_ir(ir: &azro_ir::Module, tag: &str, line: u32) -> String {
    azro_ir::verify::verify_module(ir).expect("the module is valid Typed IR");
    let options = options(tag, line);
    let compiled = compile_slice(ir, &options)
        .unwrap_or_else(|error| panic!("{tag}: does not lower: {error} ({error:?})"));
    let _ = std::fs::remove_dir_all(&options.out_dir);
    compiled.ir_before
}

/// The text of one function of a lowered module, from its `define` to the
/// line before the next one; the module body is the program entry.
fn function_text(text: &str, module: &str, function: &str) -> String {
    let mangled = if function == "module" {
        abi::PROGRAM_ENTRY.to_owned()
    } else {
        abi::mangle_function(module, function)
    };
    let starts = |line: &str| line.starts_with("define ") && line.contains(&format!("@{mangled}"));
    let at = text
        .lines()
        .position(starts)
        .unwrap_or_else(|| panic!("no function {mangled} in:\n{text}"));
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

/// A subscript on a box whose kind the IR does not state is a dispatch on
/// the kind byte (AZ-0099, TYPES-19; the decision (333)): the corpus case
/// `dict_key_type_error` reads `d["a"]["b"]` on a value of a dict, so its
/// lowered text declares R37 and calls it once, on the branch of the kinds
/// the language does not index; the dispatch compares the kind byte with
/// `AZVK_DICT`, then with `AZVK_LIST`, `AZVK_STR_STATIC` and `AZVK_STR`, and
/// holds a dict branch (R30 once more) and a list branch (R25, with the key
/// read as an `int` through R16).
#[test]
fn a_subscript_on_a_box_of_an_unstated_kind_dispatches_on_its_kind_byte() {
    let _guard = lock();
    let text = lowered("dict_key_type_error", "kind-dispatch", line!());
    assert!(
        text.contains("declare i32 @azro_err_not_indexable(ptr, ptr, i8)"),
        "{text}"
    );
    for (service, calls) in [
        ("azro_err_not_indexable", 1),
        (abi::R30_DICT_GET, 2),
        (abi::R25_LIST_GET, 1),
        ("azro_err_type_check", 1),
    ] {
        assert_eq!(
            count_text(&text, &format!("call i32 @{service}")),
            calls,
            "{service} in:\n{text}"
        );
    }
    // The kind byte against 7 (`AZVK_DICT`), 6 (`AZVK_LIST`), 4
    // (`AZVK_STR_STATIC`) and 17 (`AZVK_STR`).
    for kind in [Kind::Dict, Kind::List, Kind::StrStatic, Kind::Str] {
        let suffix = format!(", {}", abi::kind_code(kind));
        assert!(
            text.lines().any(|line| {
                line.starts_with("  %")
                    && line.contains(" = icmp eq i64 ")
                    && line.ends_with(&suffix)
            }),
            "no comparison of the kind byte with {kind:?} in:\n{text}"
        );
    }
}

/// A dict passed as an argument keeps the handle of its caller (D-C10,
/// AZ-0099 slice 4d): the callee releases nothing of it and the caller its
/// own handle; a value read from the dict, which may carry a handle, crosses
/// as well.
#[test]
fn a_dict_passed_as_an_argument_keeps_the_handle_of_its_caller() {
    let _guard = lock();
    for (tag, read) in [("dict_argument", false), ("dict_read_argument", true)] {
        let mut g = FnBuilder::new("g", &[("x", Type::Dynamic)], Type::None);
        g.ret(None);
        let mut f = FnBuilder::new("module", &[], Type::None);
        let one = f.cint(1);
        let boxed = f.boxed(&one, Type::Dynamic);
        let key = f.cstr("k");
        let key = f.boxed(&key, Type::Dynamic);
        let dict = f.dict_new(&[&key], &[&boxed]);
        let argument = if read {
            f.dict_get(&dict, &key)
        } else {
            dict.clone()
        };
        f.call("g", &[&argument], Type::None);
        f.ret(None);
        let text = lowered_ir(&module(tag, vec![f.finish(), g.finish()]), tag, line!());
        let own = if read { 2 } else { 1 };
        let counts: Vec<usize> = exits(&text)
            .into_iter()
            .map(|(releases, _)| releases)
            .collect();
        assert!(
            counts
                .iter()
                .all(|releases| *releases == 0 || *releases == own),
            "{tag}: the callee releases nothing and the caller its {own} handles: {counts:?}\n{text}"
        );
        assert!(
            counts.contains(&0) && counts.contains(&own),
            "{tag}: {counts:?}\n{text}"
        );
        let g_text = function_text(&text, tag, "g");
        for (releases, _) in exits(&g_text) {
            assert_eq!(releases, 0, "{tag}: the callee owns no slot:\n{g_text}");
        }
    }
}

/// A dict returned transfers its release to the caller (D-C10): the callee
/// does not release, at the `ret` that returns it, the handle of the box it
/// returns and releases the other; its error returns release everything
/// (A10); the caller holds one slot for the call, whether it keeps the
/// returned box or discards it, and releases it on each of its exits.
#[test]
fn a_returned_dict_transfers_its_release_to_the_caller() {
    let _guard = lock();
    let mut g = FnBuilder::new("g", &[], Type::Dynamic);
    let one = g.cint(1);
    let boxed = g.boxed(&one, Type::Dynamic);
    let key = g.cstr("k");
    let key = g.boxed(&key, Type::Dynamic);
    let returned = g.dict_new(&[&key], &[&boxed]);
    let _other = g.dict_new(&[&key], &[&boxed]);
    g.ret(Some(&returned));
    let mut f = FnBuilder::new("module", &[], Type::None);
    // The caller discards the returned box: its slot exists and is released.
    let _discarded = f.call("g", &[], Type::Dynamic);
    f.ret(None);
    let text = lowered_ir(
        &module("dict_returned", vec![f.finish(), g.finish()]),
        "dict_returned",
        line!(),
    );
    let mut seen = [false; 3];
    let mut everything = false;
    for (releases, exit) in exits(&text) {
        let at = match exit {
            Exit::Value => {
                assert_eq!(
                    releases, 1,
                    "the callee keeps the handle of the returned dict and releases the other"
                );
                0
            }
            Exit::Error => {
                // The error edge releases everything (A10); the exit the
                // call-depth bracket takes at the entry releases nothing.
                assert!(
                    releases == 0 || releases == 2,
                    "an error return releases everything or, at the entry, nothing: {releases}"
                );
                everything |= releases == 2;
                1
            }
            Exit::Nothing => {
                assert_eq!(releases, 1, "the caller releases the slot of the call");
                2
            }
        };
        seen[at] = true;
    }
    assert!(
        seen.iter().all(|seen| *seen) && everything,
        "a value return, an error return that releases everything and a return of the caller:\n{text}"
    );
}

/// A dict a function received and got back from a callee without keeping it
/// (D-C10): the comparison of the returned handle covers the parameters of
/// type `dynamic`, so the slot of the call takes none; the callee and the
/// function that received the dict release nothing.
#[test]
fn a_received_dict_a_callee_returns_is_not_taken_by_the_function_that_received_it() {
    let _guard = lock();
    let d = azro_ir::ValueId::new("d".to_owned());
    let mut echo = FnBuilder::new("echo", &[("d", Type::Dynamic)], Type::Dynamic);
    echo.ret(Some(&d));
    let mut sink = FnBuilder::new("sink", &[("d", Type::Dynamic)], Type::Int);
    let _discarded = sink.call("echo", &[&d], Type::Dynamic);
    let zero = sink.cint(0);
    sink.ret(Some(&zero));
    let mut body = FnBuilder::new("module", &[], Type::None);
    let one = body.cint(1);
    let boxed = body.boxed(&one, Type::Dynamic);
    let key = body.cstr("k");
    let key = body.boxed(&key, Type::Dynamic);
    let dict = body.dict_new(&[&key], &[&boxed]);
    let _count = body.call("sink", &[&dict], Type::Int);
    body.ret(None);
    let text = lowered_ir(
        &module(
            "dict_received",
            vec![body.finish(), sink.finish(), echo.finish()],
        ),
        "dict_received",
        line!(),
    );
    // The callee `echo` transfers the handle of the dict it returns: its
    // exits release nothing. `sink` holds one slot, that of the call, in which
    // the comparison of the returned handle with the parameter leaves the
    // handle that names no slot.
    let echo_text = function_text(&text, "dict_received", "echo");
    for (releases, _) in exits(&echo_text) {
        assert_eq!(releases, 0, "echo owns no slot:\n{echo_text}");
    }
    // The comparison of the two handles is emitted in `sink`.
    let sink_text = function_text(&text, "dict_received", "sink");
    // Fifteen since AZ-0158: the handle a box carries is read through a
    // function box flagged as a closure, through a tuple box (AZ-0159) and
    // through a class box or an instance box too (AZ-0158): six kinds per
    // box and the comparison of the two handles.
    assert_eq!(
        count_text(&sink_text, "icmp eq i64"),
        15,
        "six kinds per box and the comparison of the two handles:\n{sink_text}"
    );
    // The fourth `select` masks a global handle (AZ-0149): a returned box
    // carries one when a module-level binding holds its value, and the
    // caller takes no global handle over; the `icmp ne i64` beside it is
    // not counted here.
    assert_eq!(count_text(&sink_text, "select i1"), 4, "{sink_text}");
    // The body owns one slot, its dict.
    for (releases, _) in exits(&function_text(&text, "dict_received", "module")) {
        assert!(releases == 0 || releases == 1, "the body:\n{text}");
    }
}
