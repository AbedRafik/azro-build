//! The lowering of the list forms with LLVM 23.1 (`llvm23-1`; AZ-0099,
//! slice 4b): the lowered text of the corpus case `lists` names R23 six
//! times (the lines 3, 11, 12 and three literals of the line 13: the
//! amendment A8 of the plan and the decision (185) of the Director), R25 five
//! times, R26 once and R24 once, and no concatenation of strings; every exit
//! of the module body releases the eleven handles of its six lists and its
//! five reads through R19 (the rule of the handle); a float index is checked
//! through R16 before R25; a list crosses a boundary of function under
//! D-C10 (AZ-0099, slice 4c): an argument keeps the handle of its caller, a
//! returned box transfers its release to the receiver, and the programs of
//! the corpus that pass, return, iterate and discard lists run natively
//! against the runtime, with and without the collections of the test hook.
#![cfg(feature = "llvm23-1")]

mod common;

use std::sync::Mutex;

use azro_codegen::abi;
use azro_codegen::link::{link_executable, locate_runtime_staticlib};
use azro_codegen::{CompileOptions, Optimization, compile_slice, compile_source};
use azro_ir::Type;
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
            .join(format!("azro-lists-{tag}-{}-{line}", std::process::id())),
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
/// lines)`. A label is a line without indentation whose first token ends
/// with `:`, as LLVM prints it, with or without its comment of predecessors;
/// LLVM omits the label of the entry block of a function, whose lines go to
/// the bucket a `define` line opens.
pub(crate) fn blocks(text: &str) -> Vec<(String, Vec<&str>)> {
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

/// The lowered text of `lists` before the pipeline: the calls of R23 to R27
/// as the plan counts them, the declarations of the six services, no
/// concatenation, and the two lists a name reads again released by the normal return of the body and every slot by its error return (AZ-0184).
#[test]
fn the_lowered_text_of_lists_names_the_list_services_as_counted() {
    let _guard = lock();
    let text = lowered("lists", "lists_text", line!());
    for (service, calls) in [
        (abi::R23_LIST_NEW, 6),
        (abi::R25_LIST_GET, 5),
        (abi::R26_LIST_SET, 1),
        (abi::R24_LIST_LEN, 1),
        (abi::R27_LIST_APPEND, 0),
        (abi::R18_STR_CONCAT, 0),
    ] {
        assert_eq!(
            count_text(&text, &format!("call i32 @{service}")),
            calls,
            "{service} in:\n{text}"
        );
    }
    // No concatenation is built: the ABI declares R18 for every module, so
    // the name of the service appears in its declaration alone.
    for line in text.lines().filter(|line| line.contains("azro_str_concat")) {
        assert!(line.starts_with(abi::R18_DECLARE), "{line}");
    }
    for declaration in [
        abi::R16_DECLARE,
        abi::R23_DECLARE,
        abi::R24_DECLARE,
        abi::R25_DECLARE,
        abi::R26_DECLARE,
        abi::R27_DECLARE,
    ] {
        assert!(text.contains(declaration), "{declaration} in:\n{text}");
    }
    // Six lists and five reads: eleven handle slots. Nine of them are
    // temporaries, released at the end of their statement (AZ-0184); the two
    // lists a name reads again, `nums` and `nested`, are released by the
    // normal return, and every slot by the error return, before its `ret`.
    every_exit_releases(&text, 2, 2);
}

/// A float index is checked through R16 before the read: the recorded text
/// of `list_index_type_error` comes from the annotation check.
#[test]
fn an_index_that_is_not_an_int_is_checked_through_r16_before_r25() {
    let _guard = lock();
    let text = lowered("list_index_type_error", "lists_index", line!());
    assert_eq!(
        count_text(&text, &format!("call i32 @{}", abi::R16_ERR_TYPE_CHECK)),
        1,
        "{text}"
    );
    assert_eq!(
        count_text(&text, &format!("call i32 @{}", abi::R25_LIST_GET)),
        1,
        "{text}"
    );
    let checked = text
        .find(&format!("@{}", abi::R16_ERR_TYPE_CHECK))
        .expect("R16");
    let read = text.find(&format!("@{}", abi::R25_LIST_GET)).expect("R25");
    assert!(checked < read, "R16 precedes R25:\n{text}");
}

/// `list_append`: one call of R27 and one of R23; the handle of the list is
/// released on each exit.
#[test]
fn list_append_calls_r27_once() {
    let _guard = lock();
    let text = lowered("list_append", "lists_append", line!());
    assert_eq!(
        count_text(&text, &format!("call i32 @{}", abi::R23_LIST_NEW)),
        1,
        "{text}"
    );
    assert_eq!(
        count_text(&text, &format!("call i32 @{}", abi::R27_LIST_APPEND)),
        1,
        "{text}"
    );
    every_exit_releases(&text, 1, 2);
}

/// The lowered text of `tuples` (AZ-0159): R45 once per tuple literal of the
/// case (seven: the module body holds one and the two lines of a nested tuple
/// hold two each), R24 once for `len`, R25 for each read by an index, and the
/// declaration of R45 in the module.
#[test]
fn the_lowered_text_of_tuples_names_r45_and_the_list_services() {
    let _guard = lock();
    let text = lowered("tuples", "tuples", line!());
    assert!(text.contains(abi::R45_DECLARE), "{text}");
    assert_eq!(
        count_text(&text, &format!("call i32 @{}", abi::R45_TUPLE_NEW)),
        7,
        "{text}"
    );
    assert_eq!(
        count_text(&text, &format!("call i32 @{}", abi::R24_LIST_LEN)),
        1,
        "{text}"
    );
    assert!(
        count_text(&text, &format!("call i32 @{}", abi::R25_LIST_GET)) >= 4,
        "{text}"
    );
}

/// The lowered text of `for_list` (AZ-0099, slice 4c): R24 once, before the
/// header of the loop, R25 once, at the start of its body, and R16 once. The
/// addition `total += n` takes an element the analysis does not prove beside
/// a scalar: since AZ-0354 it is one call of R12 on the two boxes, whose
/// result the loop carries (B-73), and R16 reads that carried box as the
/// `int` of the next iteration. Three handles are released on each exit:
/// the list, the element, and the result of R12, which may be a built string
/// (B-74) and has a slot like every maker; the loop rule releases that slot
/// before the store of the next iteration.
#[test]
fn the_lowered_text_of_for_list_names_r24_once_and_r25_once() {
    let _guard = lock();
    let text = lowered("for_list", "for_list_text", line!());
    for (service, calls) in [
        (abi::R24_LIST_LEN, 1),
        (abi::R25_LIST_GET, 1),
        (abi::R16_ERR_TYPE_CHECK, 1),
        (abi::R23_LIST_NEW, 1),
    ] {
        assert_eq!(
            count_text(&text, &format!("call i32 @{service}")),
            calls,
            "{service} in:\n{text}"
        );
    }
    assert_eq!(
        count_text(&text, &format!("call i32 @{}", abi::R12_DY_BINOP)),
        1,
        "the addition of the loop goes through R12 once:\n{text}"
    );
    every_exit_releases(&text, 3, 2);
}

/// A program of the corpus compiled from source, linked with the runtime
/// and run with `env` in its environment.
fn native_source(case: &str, tag: &str, env: &[(&str, &str)]) -> std::process::Output {
    let options = CompileOptions {
        optimization: Optimization::Default,
        out_dir: std::env::temp_dir().join(format!("azro-lists-{tag}-{}", std::process::id())),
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
        .unwrap_or_else(|error| panic!("{tag}: the program does not run: {error}"));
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

/// A list a function received and got back from a callee without keeping it
/// (D-C10, AZ-0099): the function does not own that list, and a `list`
/// parameter is in no slot of its frame, so the comparison of the returned
/// handle covers the parameters of type `dynamic` as well. The handle the
/// callee returns is the one the parameter carries: the slot of the call
/// takes none, and the owner of the list reads it after the return.
#[test]
fn a_received_list_a_callee_returns_is_not_taken_by_the_function_that_received_it() {
    let _guard = lock();
    let xs = azro_ir::ValueId::new("xs".to_owned());
    let mut echo = FnBuilder::new("echo", &[("xs", Type::Dynamic)], Type::Dynamic);
    echo.ret(Some(&xs));
    let mut sink = FnBuilder::new("sink", &[("xs", Type::Dynamic)], Type::Int);
    let _discarded = sink.call("echo", &[&xs], Type::Dynamic);
    let zero = sink.cint(0);
    sink.ret(Some(&zero));
    let mut body = FnBuilder::new("module", &[], Type::None);
    let one = body.cint(1);
    let boxed = body.boxed(&one, Type::Dynamic);
    let list = body.list_new(&[&boxed]);
    let _count = body.call("sink", &[&list], Type::Int);
    body.ret(None);
    let text = lowered_ir(
        &module(
            "list_received",
            vec![body.finish(), sink.finish(), echo.finish()],
        ),
        "list_received",
        line!(),
    );
    let sink = function_text(&text, "list_received", "sink");
    // Two boxes give the handle they carry: the box the callee returned and
    // the parameter; the second is compared with the first, and the select
    // keeps the returned handle unless they are equal.
    // Four since AZ-0066, slice 2: a function box flagged as a closure
    // carries a handle too (two more `and`s).
    assert_eq!(
        count_text(&sink, "and i64"),
        4,
        "the returned box and the received parameter each give their kind:\n{sink}"
    );
    assert_eq!(
        count_text(&sink, "extractvalue"),
        4,
        "two kinds and two payloads:\n{sink}"
    );
    // Fifteen since AZ-0158: a tuple box carries a handle too (AZ-0159), as
    // a class box and an instance box do (AZ-0158) and a function box flagged
    // as a closure does (AZ-0066, slice 2): six kinds per box and the
    // comparison of the two handles.
    assert_eq!(
        count_text(&sink, "icmp eq i64"),
        15,
        "six kinds per box and the comparison of the two handles:\n{sink}"
    );
    // The fourth `select` masks a global handle (AZ-0149): a returned box
    // carries one when a module-level binding holds its value, and the
    // caller takes no global handle over; the `icmp ne i64` beside it is
    // not counted here.
    assert_eq!(
        count_text(&sink, "select i1"),
        4,
        "the handle of each box and the transfer of the one returned:\n{sink}"
    );
    // The callee `echo` transfers the handle of the list it returns: its
    // value exit releases nothing (the parameter is in no slot), and its
    // error exit releases nothing either.
    let echo = function_text(&text, "list_received", "echo");
    for (releases, _) in exits(&echo) {
        assert_eq!(releases, 0, "echo owns no slot:\n{echo}");
    }
    // The body owns one slot, its list (a call whose result is an int opens
    // none), and releases it on its exit.
    for (releases, _) in exits(&function_text(&text, "list_received", "module")) {
        assert!(releases == 0 || releases == 1, "the body:\n{text}");
    }
}

/// The corpus cases of a received list: the function that received the list
/// and got it back from a callee without keeping it releases nothing of it,
/// and the owner reads its list after the return; alone and under the hook
/// of the collector, which would reuse a released slot at once.
#[test]
fn an_owner_reads_its_list_after_a_callee_returned_it_to_a_function_that_discarded_it() {
    let _guard = lock();
    for (case, expected) in [
        ("list_return_received", "[1, 2]\n[3]\n"),
        ("list_return_branch", "[1, 2]\n[7]\n[1, 2]\n"),
    ] {
        for env in RUNS {
            let output = native_source(case, case, env);
            assert_eq!(
                stdout_of(&output),
                expected,
                "{case}: stderr: {}",
                stderr_of(&output)
            );
            assert_eq!(
                output.status.code(),
                Some(0),
                "{case}: stderr: {}",
                stderr_of(&output)
            );
        }
    }
}

/// A list passed as an argument keeps the handle of its caller (D-C10,
/// AZ-0099 slice 4c): the lowering no longer refuses it, and a read element,
/// which may carry a handle, crosses as well. The callee releases the
/// handles it registered alone (none here), and the caller its own.
#[test]
fn a_list_passed_as_an_argument_keeps_the_handle_of_its_caller() {
    let _guard = lock();
    for (tag, element) in [("list_argument", false), ("read_argument", true)] {
        let mut g = FnBuilder::new("g", &[("x", Type::Dynamic)], Type::None);
        g.ret(None);
        let mut f = FnBuilder::new("module", &[], Type::None);
        let one = f.cint(1);
        let boxed = f.boxed(&one, Type::Dynamic);
        let list = f.list_new(&[&boxed]);
        let argument = if element {
            let zero = f.cint(0);
            f.list_get(&list, &zero)
        } else {
            list.clone()
        };
        f.call("g", &[&argument], Type::None);
        f.ret(None);
        let text = lowered_ir(&module(tag, vec![f.finish(), g.finish()]), tag, line!());
        let own = if element { 2 } else { 1 };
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
    }
}

/// A list returned transfers its release to the caller (D-C10): the callee
/// does not release, at the `ret` that returns it, the handle of the box it
/// returns and releases the others; its error returns release everything
/// (A10); the caller holds one slot for the call, whether it keeps the
/// returned box or discards it, and releases it on each of its exits.
#[test]
fn a_returned_list_transfers_its_release_to_the_caller() {
    let _guard = lock();
    let mut g = FnBuilder::new("g", &[], Type::Dynamic);
    let one = g.cint(1);
    let boxed = g.boxed(&one, Type::Dynamic);
    let returned = g.list_new(&[&boxed]);
    let _other = g.list_new(&[&boxed]);
    g.ret(Some(&returned));
    let mut f = FnBuilder::new("module", &[], Type::None);
    // The caller discards the returned box: its slot exists and is released.
    let _discarded = f.call("g", &[], Type::Dynamic);
    f.ret(None);
    let text = lowered_ir(
        &module("list_returned", vec![f.finish(), g.finish()]),
        "list_returned",
        line!(),
    );
    let mut seen = [false; 3];
    let mut everything = false;
    for (releases, exit) in exits(&text) {
        let at = match exit {
            Exit::Value => {
                assert_eq!(
                    releases, 1,
                    "the callee keeps the handle of the returned list and releases the other"
                );
                0
            }
            Exit::Error => {
                // The error edge releases everything (A10); the exit the
                // call-depth bracket takes at the entry releases nothing, since
                // no handle is registered yet.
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

/// A list passed to a function that appends to it: the caller reads the
/// change after the return.
#[test]
fn a_list_passed_to_a_function_is_changed_and_read_after_the_return() {
    let _guard = lock();
    for env in RUNS {
        let output = native_source("list_argument", "list_argument", env);
        assert_eq!(stdout_of(&output), "4\n", "stderr: {}", stderr_of(&output));
        assert_eq!(
            output.status.code(),
            Some(0),
            "stderr: {}",
            stderr_of(&output)
        );
    }
}

/// A list built by a callee is used after the return: its length, a loop
/// over it inside a function that receives it, and its print; the transfer
/// holds through two functions, and a list the caller owns and gets back is
/// released once.
#[test]
fn a_list_built_by_a_callee_is_used_after_the_return() {
    let _guard = lock();
    for (case, expected) in [
        ("list_return", "2\n5\n6\n2\n[5, 6]\n"),
        ("list_return_chain", "[7]\n"),
        ("list_return_owned", "[1]\n[9]\n[1]\n"),
    ] {
        for env in RUNS {
            let output = native_source(case, case, env);
            assert_eq!(
                stdout_of(&output),
                expected,
                "{case}: stderr: {}",
                stderr_of(&output)
            );
            assert_eq!(
                output.status.code(),
                Some(0),
                "{case}: stderr: {}",
                stderr_of(&output)
            );
        }
    }
    // The caller of `choose` owns three slots (its list and the two calls):
    // the handle of the list it got back stays in the slot of its list, and
    // the slot of that call holds none.
    let text = lowered("list_return_owned", "list_return_owned_text", line!());
    for (releases, exit) in exits(&text) {
        match exit {
            Exit::Nothing => assert_eq!(releases, 3, "the caller:\n{text}"),
            Exit::Value => assert!(
                releases <= 1,
                "the callee releases at most its own list:\n{text}"
            ),
            Exit::Error => assert!(
                releases <= 1,
                "the callee releases at most its own list (nothing at the exit the call-depth \
                 bracket takes at the entry):\n{text}"
            ),
        }
    }
}

/// A list a function builds through 100,000 appends in a loop reaches its
/// caller whole under the hook of the collector, which collects before every
/// allocation.
#[test]
fn a_list_built_in_a_loop_of_100_000_iterations_reaches_the_caller_under_the_hook() {
    let _guard = lock();
    let output = native_source(
        "list_return_loop",
        "list_return_loop",
        &[("AZRO_HEAP_COLLECT_BEFORE_ALLOC", "1")],
    );
    assert_eq!(
        stdout_of(&output),
        "100000\n",
        "stderr: {}",
        stderr_of(&output)
    );
    assert_eq!(
        output.status.code(),
        Some(0),
        "stderr: {}",
        stderr_of(&output)
    );
}

/// A callee that created a handle and returns on an error releases it: its
/// error return releases every slot (A10), and the program ends with the
/// recorded error.
#[test]
fn a_callee_that_created_a_handle_and_returns_on_an_error_releases_it() {
    let _guard = lock();
    let text = lowered("list_return_error", "list_return_error_text", line!());
    assert!(
        exits(&text)
            .iter()
            .any(|(releases, exit)| *exit == Exit::Error && *releases == 2),
        "the callee releases the list it built and the slot of the read that failed:\n{text}"
    );
    let output = native_source("list_return_error", "list_return_error", &[]);
    assert!(
        stderr_of(&output).contains("index out of range: 5, length 2"),
        "stderr: {}",
        stderr_of(&output)
    );
    assert_ne!(output.status.code(), Some(0));
    assert!(output.stdout.is_empty(), "stderr: {}", stderr_of(&output));
}

/// A scalar passed to a parameter annotated `list` (VERIFY-48, C2 of
/// AZ-0099; VERIFY-49, F2): the verifier of the Typed IR refuses the bare
/// scalar by name before the lowering, with the type error `expected list,
/// got int` (`list_forms.rs` of `azro-ir`). Before, the verifier admitted it
/// and the lowering boxed it at the call, and the list service refused the
/// box at run time with an internal error; the boxing stays in the lowering
/// as its safety net, which no verified module reaches. A box passed to the
/// same parameter is taken as it is, and a scalar passed to a scalar
/// parameter stays bare.
#[test]
fn a_scalar_passed_to_a_box_parameter_is_refused_before_the_lowering() {
    let _guard = lock();
    let mut g = FnBuilder::new("g", &[("xs", Type::Dynamic)], Type::None);
    g.ret(None);
    let mut body = FnBuilder::new("module", &[], Type::None);
    let five = body.cint(5);
    body.call("g", &[&five], Type::None);
    body.ret(None);
    let report =
        azro_ir::verify::verify_module(&module("scalar_boxed", vec![body.finish(), g.finish()]))
            .expect_err("a bare scalar is refused for a box parameter");
    assert_eq!(report.id, "V2", "{report}");
    assert!(
        report.message.contains("expected list or dict, got int"),
        "{report}"
    );
    // A box passed to the same parameter is taken as it is, and a scalar
    // passed to a scalar parameter stays bare.
    let mut g = FnBuilder::new("g", &[("xs", Type::Dynamic)], Type::None);
    g.ret(None);
    let mut h = FnBuilder::new("h", &[("n", Type::Int)], Type::None);
    h.ret(None);
    let mut body = FnBuilder::new("module", &[], Type::None);
    let one = body.cint(1);
    let boxed = body.boxed(&one, Type::Dynamic);
    body.call("g", &[&boxed], Type::None);
    let two = body.cint(2);
    body.call("h", &[&two], Type::None);
    body.ret(None);
    lowered_ir(
        &module("as_declared", vec![body.finish(), g.finish(), h.finish()]),
        "as_declared",
        line!(),
    );
}

/// A `ret` of a scalar in a function whose result is a box (VERIFY-48, C3 of
/// AZ-0099): the function returns an element on one path and `0` on another;
/// the scalar is boxed at its `ret`, where the verifier of LLVM refused it
/// before, and every exit of the function returns a box.
#[test]
fn a_scalar_returned_where_the_function_declares_a_box_is_boxed_at_the_ret() {
    let _guard = lock();
    let xs = azro_ir::ValueId::new("xs".to_owned());
    let flag = azro_ir::ValueId::new("flag".to_owned());
    let mut f = FnBuilder::new(
        "f",
        &[("xs", Type::Dynamic), ("flag", Type::Bool)],
        Type::Dynamic,
    );
    f.br(&flag, ("then", &[]), ("else", &[]));
    f.block("then", &[]);
    let zero = f.cint(0);
    let element = f.list_get(&xs, &zero);
    f.ret(Some(&element));
    f.block("else", &[]);
    let zero = f.cint(0);
    f.ret(Some(&zero));
    let text = lowered_ir(
        &module("scalar_returned", vec![f.finish()]),
        "scalar_returned",
        line!(),
    );
    let f = function_text(&text, "scalar_returned", "f");
    let returns: Vec<&str> = f
        .lines()
        .map(str::trim_start)
        .filter(|line| line.starts_with("ret "))
        .collect();
    assert_eq!(
        returns.len(),
        4,
        "an exit per path, the error exit and the exit of the depth bracket:\n{f}"
    );
    for ret in &returns {
        assert!(
            ret.starts_with("ret %azro.value "),
            "every exit returns a box:\n{ret}\n{f}"
        );
    }
    // The corpus case of the review (p6): a function that returns an element
    // or `0`, read as a box by its caller.
    for env in RUNS {
        let output = native_source("list_return_element", "list_return_element", env);
        assert_eq!(
            stdout_of(&output),
            "6\n0\n",
            "stderr: {}",
            stderr_of(&output)
        );
        assert_eq!(
            output.status.code(),
            Some(0),
            "stderr: {}",
            stderr_of(&output)
        );
    }
}

/// An element of another kind beside a scalar stops the program with a type
/// error (VERIFY-48, C5 of AZ-0099). Since AZ-0354 the addition of the
/// scalar and the unproved element is one call of R12, which answers the
/// text of the table of R10 for an `int` and a `str` — the text of the
/// corpus case `int_add_type_error` — where the unboxing of the base through
/// R16 answered `expected int, got str`.
#[test]
fn an_element_of_another_kind_beside_a_scalar_stops_with_the_type_error() {
    let _guard = lock();
    for env in RUNS {
        let output = native_source("list_element_type_error", "list_element_type_error", env);
        assert_eq!(
            stderr_of(&output),
            "error: type error: unsupported operator on int and str: Add\n",
            "stdout: {}",
            stdout_of(&output)
        );
        assert_eq!(output.status.code(), Some(1));
        assert!(output.stdout.is_empty());
    }
}
