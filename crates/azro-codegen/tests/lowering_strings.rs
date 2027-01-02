//! The lowering of the concatenation of two strings with LLVM 23.1
//! (`llvm23-1`; AZ-0099, slice 3): the IR names R18 `azro_str_concat` and
//! R19 `azro_rt_release_handle`, every exit of a function releases the handles
//! it registered, a built string crosses a function boundary as the rule of
//! the handle says (AZ-0140: the callee releases nothing for an argument, a
//! returned box takes the release of its handle over to the caller), any
//! other `dyn.binop` stays refused, and the compiled programs run against the
//! runtime static library: the result prints, concatenates again, survives
//! the collections the test hook of the heap forces, and is released on the
//! error edge and on an early return.
//!
//! The Typed IR is hand-built with [`common::FnBuilder`], in the shape the
//! typed frontend builds `+` on two `str` values: each operand boxed to
//! `dynamic`, then `dyn.binop AZOP_ADD` on the two boxes (4.11).

#![cfg(feature = "llvm23-1")]
mod common;

use std::path::PathBuf;
use std::process::Command;
use std::sync::Mutex;

use azro_codegen::abi;
use azro_codegen::abi::R18_STR_CONCAT;
use azro_codegen::abi::R19_RELEASE_HANDLE;
use azro_codegen::abi::R33_LIST_HAS;
use azro_codegen::abi::R36_STR_CONTAINS;
use azro_codegen::abi::R50_INSTANCE_CALL;
use azro_codegen::abi::R55_STR_REPEAT;
use azro_codegen::abi::R60_STR_UPPER;
use azro_codegen::abi::R61_STR_SPLIT;
use azro_codegen::abi::R62_STR_FIND;
use azro_codegen::abi::R64_INT_CHR;
use azro_codegen::abi::R65_INT_HEX;
use azro_codegen::compile_source;
use azro_codegen::link::{c_compiler, link_executable, locate_runtime_staticlib};
use azro_codegen::{CompileOptions, Optimization, compile_slice};
use azro_ir::{Module, OperatorCode, Type, ValueId};
use common::source;
use common::{FnBuilder, PROGRAM_LIMIT_SECONDS, module, run_program, run_program_with_env};

/// LLVM's target initialisation is not a per-context service: the tests of
/// this binary take this lock so that they do not initialise it concurrently.
static LLVM: Mutex<()> = Mutex::new(());

fn lock() -> std::sync::MutexGuard<'static, ()> {
    LLVM.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

fn options(tag: &str, optimization: Optimization) -> CompileOptions {
    CompileOptions {
        optimization,
        out_dir: std::env::temp_dir().join(format!("azro-strings-{tag}-{}", std::process::id())),
        stem: tag.to_owned(),
        target_triple: None,
    }
}

/// `? "a" + "b"` at the top level: two literals boxed, concatenated, printed.
fn print_concat(f: &mut FnBuilder, left: &str, right: &str) {
    let a = f.cstr(left);
    let b = f.cstr(right);
    let c = f.str_concat(&a, &b);
    f.print(&c);
}

/// The text of a module as LLVM prints it, split into its blocks: `(label,
/// lines)`. A label is a line without indentation whose first token ends
/// with `:`, as LLVM prints it, with or without its comment of predecessors;
/// LLVM omits the label of the entry block of a function, whose lines go to
/// the bucket a `define` line opens.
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

/// Compiles `ir`, checks its two IR texts and runs the program.
fn native(ir: &Module, tag: &str, env: &[(&str, &str)]) -> std::process::Output {
    let options = options(tag, Optimization::Default);
    let compiled = compile_slice(ir, &options)
        .unwrap_or_else(|error| panic!("{tag}: does not compile: {error} ({error:?})"));
    let runtime = locate_runtime_staticlib().expect("the runtime static library");
    let program = options.out_dir.join("program");
    link_executable(&compiled.object_path, &runtime, &program)
        .unwrap_or_else(|error| panic!("{tag}: the link failed: {error:?}"));
    run_program_with_env(&program, PROGRAM_LIMIT_SECONDS, env)
        .unwrap_or_else(|error| panic!("{tag}: the program does not run: {error}"))
}

fn stdout_of(output: &std::process::Output) -> String {
    String::from_utf8_lossy(&output.stdout).replace('\r', "")
}

fn stderr_of(output: &std::process::Output) -> String {
    String::from_utf8_lossy(&output.stderr).replace('\r', "")
}

/// The declarations of 6.2, the call of R18, the print through R3, and the
/// release of the one handle on the normal return and on the error edge.
#[test]
fn the_concatenation_calls_r18_prints_through_r3_and_every_exit_releases_through_r19() {
    let _guard = lock();
    let mut f = FnBuilder::new("module", &[], Type::None);
    print_concat(&mut f, "a", "b");
    f.ret(None);
    let ir = module("concat_print", vec![f.finish()]);
    for optimization in [Optimization::None, Optimization::Default] {
        let options = options("concat_print", optimization);
        let compiled = compile_slice(&ir, &options).expect("the module lowers");
        let before = compiled.ir_before.clone();
        let after = compiled.ir_after.clone();
        for text in [&before, &after] {
            assert!(text.contains(abi::R18_DECLARE), "{text}");
            assert!(text.contains(abi::R19_DECLARE), "{text}");
            assert_eq!(
                count_text(text, &format!("call i32 @{}", abi::R18_STR_CONCAT)),
                1,
                "{text}"
            );
            assert_eq!(
                count_text(text, &format!("call i32 @{}", abi::R3_PRINT_VALUE)),
                1,
                "{text}"
            );
            if text.as_str() == before.as_str() {
                every_exit_releases(text, 0, 2);
            } else {
                // The pipeline merges the releases at the end of a statement
                // into the release of the return that follows them.
                every_exit_releases(text, 1, 0);
            }
        }
        let _ = std::fs::remove_dir_all(&options.out_dir);
    }
}

fn count_text(text: &str, needle: &str) -> usize {
    text.lines().filter(|line| line.contains(needle)).count()
}

/// A result that concatenates again, in both operand positions: three
/// concatenations, three temporaries released together at the end of the
/// last statement that reads them (AZ-0184), three prints, the error return
/// releasing the three slots and the return nothing.
#[test]
fn a_managed_string_concatenates_again_and_every_exit_releases_both_handles() {
    let _guard = lock();
    let mut f = FnBuilder::new("module", &[], Type::None);
    let a = f.cstr("a");
    let b = f.cstr("b");
    let s = f.str_concat(&a, &b);
    let boxed_a = f.boxed(&a, Type::Dynamic);
    let boxed_b = f.boxed(&b, Type::Dynamic);
    let t = f.str_add(&s, &boxed_a);
    let u = f.str_add(&boxed_b, &s);
    f.print(&t);
    f.print(&u);
    f.print(&s);
    f.ret(None);
    let ir = module("concat_chain", vec![f.finish()]);
    let options = options("concat_chain", Optimization::Default);
    let compiled = compile_slice(&ir, &options).expect("the module lowers");
    for text in [&compiled.ir_before, &compiled.ir_after] {
        assert_eq!(
            count_text(text, &format!("call i32 @{}", abi::R18_STR_CONCAT)),
            3,
            "{text}"
        );
        assert_eq!(
            count_text(text, &format!("call i32 @{}", abi::R3_PRINT_VALUE)),
            3,
            "{text}"
        );
        if text.as_str() == compiled.ir_before.as_str() {
            every_exit_releases(text, 0, 2);
        } else {
            // The pipeline merges the releases at the end of a statement
            // into the release of the return that follows them.
            every_exit_releases(text, 3, 0);
        }
    }
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// An early `return` in one branch and the error edge: three exits, each
/// releasing the handle, also the exit of the branch that did not build it.
#[test]
fn an_early_return_and_the_error_edge_release_the_handle() {
    let _guard = lock();
    let mut f = FnBuilder::new("module", &[], Type::None);
    let a = f.cstr("a");
    let s = f.str_concat(&a, &a);
    let cond = f.cbool(true);
    f.br(&cond, ("then", &[]), ("else", &[]));
    f.block("then", &[]);
    f.ret(None);
    f.block("else", &[]);
    f.print(&s);
    f.ret(None);
    let ir = module("concat_early", vec![f.finish()]);
    let options = options("concat_early", Optimization::Default);
    let compiled = compile_slice(&ir, &options).expect("the module lowers");
    every_exit_releases(&compiled.ir_before, 1, 3);
    every_exit_releases(&compiled.ir_after, 1, 0);
    let _ = std::fs::remove_dir_all(&options.out_dir);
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
/// releases before it, what it returns and its label.
fn exits_of(text: &str) -> Vec<(usize, Exit, String)> {
    blocks(text)
        .into_iter()
        .filter_map(|(label, lines)| {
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
                label,
            ))
        })
        .collect()
}

/// A hand-built module compiled to its text before the pipeline.
fn lowered_ir(ir: &Module, tag: &str) -> String {
    let options = options(tag, Optimization::None);
    let compiled = compile_slice(ir, &options)
        .unwrap_or_else(|error| panic!("{tag}: does not lower: {error} ({error:?})"));
    let _ = std::fs::remove_dir_all(&options.out_dir);
    compiled.ir_before
}

/// A built string crosses a function boundary as the rule of the handle says
/// (AZ-0140, the contract): an argument keeps the handle of its caller, which
/// releases it on each of its exits, and the callee releases nothing for it;
/// a returned box takes the release of its handle over to the caller: the
/// callee does not release, at the `ret` that returns it, the handle of the
/// box it returns and releases the others, its error returns release
/// everything (A10), and the caller holds one slot for the call and releases
/// it on its exit. Before the slice the lowering refused both.
#[test]
fn a_built_string_crosses_a_function_boundary_as_the_rule_of_the_handle_says() {
    let _guard = lock();
    // The argument: the callee holds no slot and releases nothing; the
    // caller releases its own handle on its exit.
    let mut g = FnBuilder::new("g", &[("x", Type::Dynamic)], Type::None);
    g.ret(None);
    let mut f = FnBuilder::new("module", &[], Type::None);
    let a = f.cstr("a");
    let s = f.str_concat(&a, &a);
    f.print(&s);
    f.call("g", &[&s], Type::None);
    f.ret(None);
    let text = lowered_ir(
        &module("concat_argument", vec![f.finish(), g.finish()]),
        "concat_argument",
    );
    let callee = function_text(&text, "g");
    assert!(
        !callee.contains("alloca i64, ptr %concat.handle."),
        "the callee opens no slot for its argument:\n{callee}"
    );
    for (releases, _, label) in exits_of(callee) {
        assert_eq!(
            releases, 0,
            "{label}: the callee releases nothing:\n{callee}"
        );
    }
    let caller = function_text(&text, "main");
    let exits = exits_of(caller);
    assert!(
        !exits.is_empty() && exits.iter().all(|(releases, _, _)| *releases == 1),
        "every exit of the caller releases the handle it owns once:\n{caller}"
    );

    // The returned value: the callee keeps the handle of the returned box
    // and releases the other; the caller holds one slot for the call.
    let mut g = FnBuilder::new("g", &[], Type::Dynamic);
    let a = g.cstr("a");
    let returned = g.str_concat(&a, &a);
    let other = g.str_concat(&a, &a);
    g.print(&other);
    g.ret(Some(&returned));
    let mut f = FnBuilder::new("module", &[], Type::None);
    let back = f.call("g", &[], Type::Dynamic);
    f.print(&back);
    f.ret(None);
    let text = lowered_ir(
        &module("concat_returned", vec![f.finish(), g.finish()]),
        "concat_returned",
    );
    let callee = function_text(&text, "g");
    assert_eq!(
        count_text(callee, &format!("call i32 @{}", abi::R18_STR_CONCAT)),
        2,
        "two concatenations in the callee:\n{callee}"
    );
    let mut everything = false;
    let mut kept = false;
    for (releases, exit, label) in exits_of(callee) {
        match exit {
            Exit::Value => {
                assert_eq!(
                    releases, 1,
                    "the returned handle stays, the other is released:\n{callee}"
                );
                kept = true;
            }
            Exit::Error => {
                // The error edge releases everything (A10); the exit of the
                // call-depth bracket at the entry releases nothing.
                assert!(
                    releases == 0 || releases == 2,
                    "{label}: {releases}\n{callee}"
                );
                everything |= releases == 2;
            }
            Exit::Nothing => panic!("the callee returns a box:\n{callee}"),
        }
    }
    assert!(
        kept && everything,
        "a value exit and an error exit:\n{callee}"
    );
    let caller = function_text(&text, "main");
    // The builder may give the name of the slot a suffix.
    let call_slots = caller
        .lines()
        .filter(|line| line.contains("= alloca i64") && line.contains("%call.handle."))
        .count();
    assert_eq!(
        call_slots, 1,
        "one slot for the handle the call brings back:\n{caller}"
    );
    // The module body holds no call bracket: its exits are its `ret` and
    // the error edge of the call and of the print, each releasing the slot.
    let exits = exits_of(caller);
    assert!(
        !exits.is_empty()
            && exits
                .iter()
                .all(|(releases, exit, _)| *releases == 1 && *exit == Exit::Nothing),
        "every exit of the caller releases the handle of the returned box once:\n{caller}"
    );
}

/// The environments a program runs in: alone, and under the test hook of
/// the heap, which collects before every allocation: a handle released too
/// early loses its object there, and a handle released twice is the error 7
/// of R19 on the error stream.
const RUNS: [&[(&str, &str)]; 2] = [&[], &[("AZRO_HEAP_COLLECT_BEFORE_ALLOC", "1")]];

/// The programs of the contract, from source (AZ-0140): a built string
/// passed to a callee that concatenates its `str` parameter; a built string
/// a callee returns, printed, concatenated again, compared and bound by its
/// caller; both, through a function that receives one, passes it on and
/// returns it. A `str` parameter compares through R22, since its box may be
/// a built string, where the result of a function that returns a literal
/// still compares inline (3.4).
#[test]
fn a_built_string_crosses_a_function_boundary_and_runs_natively() {
    let _guard = lock();
    let runtime = locate_runtime_staticlib().expect("the runtime static library");
    for (tag, source, expected) in [
        (
            "concat_passed",
            "fn f(x: str):\n    ? x + \"!\"\nfn h():\n    s = \"a\" + \"b\"\n    f(s)\n    ? s\n    return 1\n? h()\n",
            "ab!\nab\n1\n",
        ),
        (
            "concat_returned",
            "fn g():\n    return \"a\" + \"b\"\n? g()\n? g() + \"!\"\n? g() == \"ab\"\nt = g()\n? t\n",
            "ab\nab!\ntrue\nab\n",
        ),
        (
            "concat_both",
            "fn g():\n    return \"a\" + \"b\"\nfn f(x: str):\n    ? x + \"!\"\n    return 0\n\
             fn k():\n    t = g()\n    f(t)\n    ? t\n    return t\n? k()\n? k() == \"ab\"\n",
            "ab!\nab\nab\nab!\nab\ntrue\n",
        ),
        (
            "concat_str_parameter_compares",
            "fn f(x: str):\n    return x == \"ab\"\n? f(\"a\" + \"b\")\n? f(\"x\")\n",
            "true\nfalse\n",
        ),
    ] {
        for env in RUNS {
            let options = source::options(tag);
            let compiled = compile_source(source, tag, &options)
                .unwrap_or_else(|error| panic!("{tag}: the source does not compile: {error}"));
            let program = options.out_dir.join("program");
            link_executable(&compiled.object_path, &runtime, &program)
                .unwrap_or_else(|error| panic!("{tag}: the link failed: {error:?}"));
            let output = run_program_with_env(&program, PROGRAM_LIMIT_SECONDS, env)
                .unwrap_or_else(|error| panic!("{tag}: the program does not run: {error}"));
            assert_eq!(
                stdout_of(&output),
                expected,
                "{tag} under {env:?}, stderr: {}",
                String::from_utf8_lossy(&output.stderr)
            );
            assert_eq!(
                output.status.code(),
                Some(0),
                "{tag} under {env:?}: a handle released twice is the error 7 of R19: {}",
                String::from_utf8_lossy(&output.stderr)
            );
            assert!(
                output.stderr.is_empty(),
                "{tag} under {env:?}: the error stream of a program that ends"
            );
            let _ = std::fs::remove_dir_all(&options.out_dir);
        }
    }

    // A `str` parameter may be a built string: its comparison goes through
    // R22 and reads no byte inline; a `str` a function returns from a
    // literal is static and compares inline, with `memcmp` and no service.
    let options = source::options("concat_str_parameter_text");
    let compiled = compile_source(
        "fn f(x: str):\n    return x == \"ab\"\n? f(\"x\")\n",
        "concat_str_parameter_text",
        &options,
    )
    .expect("the source compiles");
    let callee = function_text(&compiled.ir_before, "f");
    assert_eq!(
        count_text(callee, &format!("call i64 @{}", abi::R22_STR_CMP)),
        1,
        "the parameter compares through R22:\n{callee}"
    );
    assert!(
        !callee.contains("@memcmp"),
        "no byte is read inline:\n{callee}"
    );
    let _ = std::fs::remove_dir_all(&options.out_dir);
    let options = source::options("concat_static_result_text");
    let compiled = compile_source(
        "fn pick(n):\n    if n:\n        return \"zed\"\n    return \"abc\"\n? pick(0) == \"abc\"\n",
        "concat_static_result_text",
        &options,
    )
    .expect("the source compiles");
    let text = &compiled.ir_before;
    assert!(
        text.contains("call i32 @memcmp"),
        "two static strings compare inline:\n{text}"
    );
    assert!(
        !text.contains(&format!("call i64 @{}", abi::R22_STR_CMP)),
        "no service for two static strings:\n{text}"
    );
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// A `dyn.binop` the plan proves no concatenation is the dynamic operation of
/// AZ-0354: one call of R12, which decides by the kinds at run time — the
/// addition of a box of an `int` and a string box, the addition of a box a
/// callee returns on an edge the analysis does not prove and a literal, and
/// a subtraction of two string boxes. The lowering refused the three forms
/// before the slice (AZ-0140, AZ-0343); R18 builds none of them.
#[test]
fn a_dynamic_addition_that_is_not_a_concatenation_lowers_through_r12() {
    let _guard = lock();
    let options = options("concat_other", Optimization::None);
    let one_call_of_r12 = |text: &str| {
        assert_eq!(
            count_text(text, &format!("call i32 @{}", abi::R12_DY_BINOP)),
            1,
            "one call of R12:\n{text}"
        );
        // No concatenation is built: the ABI declares R18 for every module,
        // so the name of the service appears in its declaration alone.
        for line in text.lines().filter(|line| line.contains("azro_str_concat")) {
            assert!(line.starts_with(abi::R18_DECLARE), "{line}");
        }
    };
    let mut f = FnBuilder::new("module", &[], Type::None);
    let one = f.cint(1);
    let boxed_one = f.boxed(&one, Type::Dynamic);
    let a = f.cstr("a");
    let boxed_a = f.boxed(&a, Type::Dynamic);
    let c = f.dyn_binop(OperatorCode::Add, &boxed_one, &boxed_a);
    f.print(&c);
    f.ret(None);
    let compiled = compile_slice(&module("concat_other", vec![f.finish()]), &options)
        .expect("the dynamic addition compiles");
    one_call_of_r12(&compiled.ir_before);
    let _ = std::fs::remove_dir_all(&options.out_dir);
    // The addition of the result of a call that returns no string box on
    // every edge and a literal (AZ-0140): the analysis proves no
    // concatenation, so R12 decides at run time.
    let mut g = FnBuilder::new("g", &[], Type::Dynamic);
    let one = g.cint(1);
    let boxed_one = g.boxed(&one, Type::Dynamic);
    g.ret(Some(&boxed_one));
    let mut f = FnBuilder::new("module", &[], Type::None);
    let a = f.cstr("a");
    let boxed_a = f.boxed(&a, Type::Dynamic);
    let back = f.call("g", &[], Type::Dynamic);
    let c = f.str_add(&back, &boxed_a);
    f.print(&c);
    f.ret(None);
    let compiled = compile_slice(
        &module("concat_call_result", vec![f.finish(), g.finish()]),
        &options,
    )
    .expect("the addition of a box a callee returns compiles");
    one_call_of_r12(&compiled.ir_before);
    let _ = std::fs::remove_dir_all(&options.out_dir);

    // Any other operator on two string boxes takes the same call.
    let mut f = FnBuilder::new("module", &[], Type::None);
    let a = f.cstr("a");
    let b = f.cstr("b");
    let boxed_a = f.boxed(&a, Type::Dynamic);
    let boxed_b = f.boxed(&b, Type::Dynamic);
    let c = f.dyn_binop(OperatorCode::Sub, &boxed_a, &boxed_b);
    f.print(&c);
    f.ret(None);
    let compiled = compile_slice(&module("concat_sub", vec![f.finish()]), &options)
        .expect("a subtraction of two strings compiles through R12");
    one_call_of_r12(&compiled.ir_before);
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// The principal outcome from source: `? "a" + "b"` compiles through the
/// translation, builds the string on the managed heap, prints it, and the
/// program ends with an empty error stream; a chain of three literals and
/// the augmented assignment on a binding build two and one more strings.
#[test]
fn the_concatenation_compiles_from_source_and_runs_natively() {
    let _guard = lock();
    let runtime = locate_runtime_staticlib().expect("the runtime static library");
    for (tag, source, expected) in [
        ("concat_source_ab", "? \"a\" + \"b\"\n", "ab\n"),
        (
            "concat_source_chain",
            "? \"a\" + \"b\" + \"c\"\ns = \"x\"\ns += \"y\"\n? s + \"z\"\n",
            "abc\nxyz\n",
        ),
    ] {
        let options = source::options(tag);
        let compiled = compile_source(source, tag, &options)
            .unwrap_or_else(|error| panic!("{tag}: the source does not compile: {error}"));
        let program = options.out_dir.join("program");
        link_executable(&compiled.object_path, &runtime, &program)
            .unwrap_or_else(|error| panic!("{tag}: the link failed: {error:?}"));
        let output = run_program(&program, PROGRAM_LIMIT_SECONDS).expect("the program runs");
        assert_eq!(
            stdout_of(&output),
            expected,
            "stderr: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.status.code(), Some(0));
        assert!(
            output.stderr.is_empty(),
            "the error stream of a program that ends"
        );
    }
}

/// The compiled programs: the concatenation prints `ab`; a result
/// concatenates again in both positions; the test hook of the heap collects
/// before every allocation and the output is the same; an error after the
/// concatenation keeps its output and releases on the error edge; an early
/// `return` in a function releases its handle.
#[test]
fn the_concatenation_runs_natively() {
    let _guard = lock();
    let runtime = locate_runtime_staticlib().expect("the runtime static library");

    // `? "a" + "b"`.
    let mut f = FnBuilder::new("module", &[], Type::None);
    print_concat(&mut f, "a", "b");
    f.ret(None);
    let ir = module("concat_ab", vec![f.finish()]);
    let output = native(&ir, "concat_ab", &[]);
    assert_eq!(
        stdout_of(&output),
        "ab\n",
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.status.code(), Some(0));
    assert!(
        output.stderr.is_empty(),
        "the error stream of a program that ends"
    );

    // A chain, and the same program under the test hook of the heap.
    let chain = || {
        let mut f = FnBuilder::new("module", &[], Type::None);
        let a = f.cstr("a");
        let b = f.cstr("b");
        let s = f.str_concat(&a, &b);
        let boxed_a = f.boxed(&a, Type::Dynamic);
        let boxed_b = f.boxed(&b, Type::Dynamic);
        let t = f.str_add(&s, &boxed_a);
        let u = f.str_add(&boxed_b, &s);
        f.print(&t);
        f.print(&u);
        f.print(&s);
        f.ret(None);
        module("concat_chain", vec![f.finish()])
    };
    let output = native(&chain(), "concat_chain", &[]);
    assert_eq!(
        stdout_of(&output),
        "aba\nbab\nab\n",
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.status.code(), Some(0));
    let output = native(
        &chain(),
        "concat_chain_gc",
        &[("AZRO_HEAP_COLLECT_BEFORE_ALLOC", "1")],
    );
    assert_eq!(
        stdout_of(&output),
        "aba\nbab\nab\n",
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.status.code(), Some(0));
    assert!(output.stderr.is_empty());

    // An error after the concatenation: the output stays, the error is
    // reported, and the handle is released on the error edge.
    let mut f = FnBuilder::new("module", &[], Type::None);
    print_concat(&mut f, "a", "b");
    let one = f.cint(1);
    let zero = f.cint(0);
    let quotient = f.ifloor_div(&one, &zero);
    f.print_int(&quotient);
    f.ret(None);
    let ir = module("concat_error", vec![f.finish()]);
    let output = native(&ir, "concat_error", &[]);
    assert_eq!(stdout_of(&output), "ab\n");
    assert_eq!(output.status.code(), Some(1));
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("arithmetic error: division by zero"),
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );

    // An early return inside a function: the handle of the branch is
    // released on its exit, and the other branch builds and prints its own.
    let mut g = FnBuilder::new("g", &[("n", Type::Int)], Type::None);
    let n = ValueId::new("n".to_owned());
    let cond = g.truthy(&n);
    g.br(&cond, ("then", &[]), ("else", &[]));
    g.block("then", &[]);
    print_concat(&mut g, "a", "b");
    g.ret(None);
    g.block("else", &[]);
    print_concat(&mut g, "c", "d");
    g.ret(None);
    let g = g.finish();
    let mut f = FnBuilder::new("module", &[], Type::None);
    let one = f.cint(1);
    f.call("g", &[&one], Type::None);
    let zero = f.cint(0);
    f.call("g", &[&zero], Type::None);
    f.ret(None);
    let ir = module("concat_function", vec![f.finish(), g]);
    let options = options("concat_function", Optimization::Default);
    let compiled = compile_slice(&ir, &options).expect("the module lowers");
    let program: PathBuf = options.out_dir.join("program");
    link_executable(&compiled.object_path, &runtime, &program).expect("the link");
    let output = run_program(&program, PROGRAM_LIMIT_SECONDS).expect("the program runs");
    assert_eq!(
        stdout_of(&output),
        "ab\ncd\n",
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.status.code(), Some(0));
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// The text of the function `name` of a lowered module, from its `define` to
/// its closing brace.
fn function_text<'t>(text: &'t str, name: &str) -> &'t str {
    // The `define` line of the function, not a call of it in an earlier one.
    // The backend mangles the name (`@azro_fn_<n>_<module>_<n>_<name>`), so
    // the line is the one whose name ends in `_<name>(`. The module body is
    // the one exception: it lowers to the program entry `azro_program_main`
    // (`abi::PROGRAM_ENTRY`), the only export of the object, whatever the
    // name of its module; its line names `@azro_program_main(`, with no
    // mangling and no separator before the name.
    let needle = if name == "module" {
        format!("@{}(", abi::PROGRAM_ENTRY)
    } else {
        format!("_{name}(")
    };
    let start = text
        .lines()
        .position(|line| line.starts_with("define ") && line.contains(&needle))
        .unwrap_or_else(|| panic!("no function `{name}` in the module: {text}"));
    let offset: usize = text.lines().take(start).map(|line| line.len() + 1).sum();
    let end = offset + text[offset..].find("\n}").expect("the end of the function") + 2;
    &text[offset..end]
}

/// A function builds a string at run time and the handle of that string is
/// released exactly once at each of its exits (AZ-0140, slice (c); the
/// principal outcome). The function holds a concatenation and no other raising
/// instruction: before the slice its translation had no `err` block and the
/// verifier refused it (V6). Its lowering names R18 once, one handle slot for
/// the result, and R19 at each exit: the `ret` of the function and the `err`
/// block R18's status reaches. The three programs of the slice compile from
/// source and run natively against their output; the conditional expression
/// merging a built string and a literal, and the loop building a string from
/// a literal, were refused by the translation before the slice.
///
/// The conditional expression takes a condition that is not a constant, so
/// that each of its arms runs (VERIFY-51, F7): the built string through one,
/// the literal through the other.
const CONDITIONAL: &str = "s = \"a\" + \"b\"\nn = 0\nd = s if n < 1 else \"x\"\ne = s if n > 1 else \"x\"\n\
                           ? d == \"ab\"\n? e + \"!\"\n";
const LOOP: &str =
    "s = \"a\"\nn = 0\nwhile n < 2:\n    s = s + \"b\"\n    n = n + 1\n? s == \"abb\"\n? s\n";

#[test]
fn a_function_builds_a_string_and_releases_its_handle_at_each_exit() {
    let _guard = lock();
    let runtime = locate_runtime_staticlib().expect("the runtime static library");
    let function = "fn f(n):\n    s = \"a\" + \"b\"\n    if s == \"ab\":\n        n = n + 1\n    return n\n\
                    ? f(0)\n? f(1)\n";
    for (tag, source, expected) in [
        ("concat_in_function", function, "1\n2\n"),
        ("concat_conditional_literal", CONDITIONAL, "true\nx!\n"),
        ("concat_loop_literal", LOOP, "true\nabb\n"),
    ] {
        let options = source::options(tag);
        let compiled = compile_source(source, tag, &options)
            .unwrap_or_else(|error| panic!("{tag}: the source does not compile: {error}"));
        let program = options.out_dir.join("program");
        link_executable(&compiled.object_path, &runtime, &program)
            .unwrap_or_else(|error| panic!("{tag}: the link failed: {error:?}"));
        let output = run_program(&program, PROGRAM_LIMIT_SECONDS).expect("the program runs");
        assert_eq!(
            stdout_of(&output),
            expected,
            "{tag}, stderr: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.status.code(), Some(0), "{tag}");
        assert!(
            output.stderr.is_empty(),
            "{tag}: the error stream of a program that ends"
        );
        let _ = std::fs::remove_dir_all(&options.out_dir);
    }

    // The lowered text of the function, before the pipeline alone (the
    // pipeline may merge blocks): R18 once, its handle slot, and R19 at each
    // of its exits, the `err` block included.
    let options = source::options("concat_in_function_text");
    let compiled =
        compile_source(function, "concat_in_function_text", &options).expect("the source compiles");
    let text = function_text(&compiled.ir_before, "f");
    assert!(
        compiled.ir_before.contains(abi::R18_DECLARE)
            && compiled.ir_before.contains(abi::R19_DECLARE),
        "the declarations of R18 and R19"
    );
    assert_eq!(
        count_text(text, &format!("call i32 @{}", abi::R18_STR_CONCAT)),
        1,
        "R18 once: {text}"
    );
    // One handle slot, an `alloca i64` of the entry block named by its prefix,
    // holding the handle of the concatenation or no handle.
    let slots: Vec<&str> = text
        .lines()
        .filter(|line| line.contains("%concat.handle.") && line.contains("alloca i64"))
        .collect();
    assert_eq!(
        slots.len(),
        1,
        "the handle slot of the concatenation: {text}"
    );
    // Each exit of the function releases the handle exactly once: the `ret`
    // of the function and the error edge of R18. The depth check of the
    // prologue exits before the slot is created and releases nothing; no
    // other block releases.
    // The slot holds no handle before the concatenation runs (VERIFY-51, F7):
    // the entry block stores 0 into it.
    assert!(
        text.contains(&format!("store i64 0, ptr %{}", handle_slots(text)[0])),
        "the store of 0 into the slot: {text}"
    );
    assert_eq!(
        releasing_exits(text, 1),
        2,
        "the ret and the error edge, each releasing once: {text}"
    );
    let _ = std::fs::remove_dir_all(&options.out_dir);

    // The module body of the second and third programs (VERIFY-51, condition
    // 3): one slot per concatenation, and every exit of the module body
    // releases each of them once before it returns.
    for (tag, source, slots, live) in [
        ("concat_conditional_text", CONDITIONAL, 2, 1),
        ("concat_loop_text", LOOP, 1, 1),
    ] {
        let options = source::options(tag);
        let compiled = compile_source(source, tag, &options).expect("the source compiles");
        let text = function_text(&compiled.ir_before, "main");
        assert_eq!(
            handle_slots(text).len(),
            slots,
            "{tag}: one slot per concatenation: {text}"
        );
        assert!(
            // The conditional expression prints a concatenation built and
            // dropped on the spot: its slot is released at the end of that
            // statement (AZ-0184), and the return releases the first string
            // alone, which a name reads again. The loop follows the loop rule.
            releasing_exits(text, live) >= 1,
            "{tag}: the exit of the module body releases: {text}"
        );
        let _ = std::fs::remove_dir_all(&options.out_dir);
    }
}

/// The names of the handle slots of `text`: the `alloca i64` of the entry
/// block named by the prefix of the concatenation.
fn handle_slots(text: &str) -> Vec<&str> {
    text.lines()
        .filter(|line| line.contains("alloca i64") && line.contains("%concat.handle."))
        .filter_map(|line| {
            line.split_whitespace()
                .next()
                .map(|first| first.trim_start_matches('%'))
        })
        .collect()
}

/// The exits of `text` that release: every block that returns releases
/// exactly the handles still live at its exit, `handles` of them, or every
/// slot of the frame ([`slot_count`]) at the error return of `b_err` (A10),
/// except the exit of the depth check of the prologue, which precedes the
/// slots and releases nothing; no other block releases. A release that empties
/// a slot ([`emptied_pairs`]) counts for no exit. The count of the exits that
/// release.
fn releasing_exits(text: &str, handles: usize) -> usize {
    let slots = slot_count(text);
    let mut releasing = 0;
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
        if label == "depth_fail:" {
            assert_eq!(
                releases, 0,
                "{label}: the prologue exits before the slot holds a handle"
            );
            continue;
        }
        let live = if label == "b_err:" { slots } else { handles };
        assert_eq!(
            releases - emptied,
            live,
            "{label}: the exit releases the handles still live ({slots} slots): {text}"
        );
        releasing += 1;
    }
    releasing
}

/// An exit before the concatenation (VERIFY-51, condition 2): the function
/// returns before its concatenation on one path. The slot is created in the
/// entry block and holds 0 there; that exit releases the 0, which R19
/// accepts, and the program ends without a fault. The one `ret` before the
/// call of R18 is that exit; it releases once, as the exits after it do.
#[test]
fn an_exit_before_the_concatenation_releases_the_handle_the_slot_holds() {
    let _guard = lock();
    let runtime = locate_runtime_staticlib().expect("the runtime static library");
    let source = "fn f(n):\n    if n:\n        return 0\n    s = \"a\" + \"b\"\n    ? s\n    return 1\n\
                  ? f(1)\n? f(0)\n";
    let options = source::options("concat_exit_before");
    let compiled =
        compile_source(source, "concat_exit_before", &options).expect("the source compiles");
    let text = function_text(&compiled.ir_before, "f");
    let slots = handle_slots(text);
    assert_eq!(slots.len(), 1, "one handle slot: {text}");
    let stored_zero = text
        .lines()
        .position(|line| line.contains(&format!("store i64 0, ptr %{}", slots[0])))
        .expect("the store of 0 into the slot");
    let concat = text
        .lines()
        .position(|line| line.contains(&format!("call i32 @{}", abi::R18_STR_CONCAT)))
        .expect("the call of R18");
    assert!(stored_zero < concat, "the slot holds 0 before R18: {text}");
    let before = text.lines().take(concat).collect::<Vec<_>>().join("\n");
    assert_eq!(
        before
            .lines()
            .filter(|line| line.trim_start().starts_with("ret "))
            .count(),
        1,
        "one exit precedes the concatenation: {text}"
    );
    assert_eq!(
        releasing_exits(text, 1),
        3,
        "the exit before, the ret and the error edge, each releasing once: {text}"
    );
    let program = options.out_dir.join("program");
    link_executable(&compiled.object_path, &runtime, &program).expect("the link");
    let output = run_program(&program, PROGRAM_LIMIT_SECONDS).expect("the program runs");
    assert_eq!(
        stdout_of(&output),
        "0\nab\n1\n",
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.status.code(), Some(0));
    assert!(output.stderr.is_empty());
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// A built string beside a value of another kind in a conditional expression
/// (AZ-0140; F3 of VERIFY-51): the arm of the other kind crosses its edge as
/// the box its own block builds, and the print takes the merge as it is.
/// Before the repair the translation lost that box and the verifier refused
/// the program. The union of two scalars lowers the same way. A built string
/// beside a value that is a box already (F2 of VERIFY-55), the union of a
/// nested conditional expression: the box crosses its edge as it is, and the
/// print takes either side of the merge.
#[test]
fn an_arm_of_another_kind_is_boxed_in_its_own_block_and_prints() {
    let _guard = lock();
    let runtime = locate_runtime_staticlib().expect("the runtime static library");
    let source = "s = \"a\" + \"b\"\nn = 0\n? s if n else 5\n? 5 if n else s\n? s if 1 else 5\n\
                  ? 1.5 if 1 else 5\n? s if 1 else (1 if 1 else 1.5)\n\
                  ? s if 0 else (1 if 0 else 1.5)\n";
    let options = source::options("concat_other_arm");
    let compiled =
        compile_source(source, "concat_other_arm", &options).expect("the source compiles");
    let program = options.out_dir.join("program");
    link_executable(&compiled.object_path, &runtime, &program).expect("the link");
    let output = run_program(&program, PROGRAM_LIMIT_SECONDS).expect("the program runs");
    assert_eq!(
        stdout_of(&output),
        "5\nab\nab\n1.5\nab\n1.5\n",
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.status.code(), Some(0));
    assert!(output.stderr.is_empty());
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// A function that returns a conditional expression of a union (AZ-0140; F3
/// of VERIFY-58): its result is a box, so the call brings a handle back, and
/// the lowering creates the slot of that handle as it does for a `dynamic`
/// result. Before the repair the slot was created for a `dynamic` result
/// alone, and the lowering refused the program ("a list form has no handle
/// slot: the plan and the lowering differ"). The result printed as it comes
/// back, and assigned first, at the top level and inside a function that
/// prints it and returns `1`.
#[test]
fn a_function_returning_a_conditional_expression_of_a_union_prints_each_arm() {
    let _guard = lock();
    let runtime = locate_runtime_staticlib().expect("the runtime static library");
    for (tag, source, expected) in [
        (
            "union_call_printed",
            "fn f(n):\n    return 1 if n else 1.5\n? f(1)\n? f(0)\n",
            "1\n1.5\n",
        ),
        (
            "union_call_assigned",
            "fn f(n):\n    return 1 if n else 1.5\nd = f(1)\n? d\nd = f(0)\n? d\n\
             fn g(n):\n    d = f(n)\n    ? d\n    return 1\n? g(1)\n? g(0)\n",
            "1\n1.5\n1\n1\n1.5\n1\n",
        ),
    ] {
        let options = source::options(tag);
        let compiled = compile_source(source, tag, &options)
            .unwrap_or_else(|error| panic!("{tag}: the source does not compile: {error}"));
        let program = options.out_dir.join("program");
        link_executable(&compiled.object_path, &runtime, &program)
            .unwrap_or_else(|error| panic!("{tag}: the link failed: {error:?}"));
        let output = run_program(&program, PROGRAM_LIMIT_SECONDS).expect("the program runs");
        assert_eq!(
            stdout_of(&output),
            expected,
            "stderr: {}",
            String::from_utf8_lossy(&output.stderr)
        );
        assert_eq!(output.status.code(), Some(0));
        assert!(output.stderr.is_empty());
        let _ = std::fs::remove_dir_all(&options.out_dir);
    }
}

/// The same call inside a `mem explicit` function is refused by name by the
/// translation (AZ-0145; the decision (226) of the Director: the call path
/// of an explicit program does no work of the collector): the result of `f`
/// is a box, a managed object. The lowering refuses the instruction again
/// should it ever reach it (`explicit_refuses_managed_instruction.rs`).
#[test]
fn a_call_returning_a_union_inside_a_mem_explicit_function_is_refused_by_name() {
    let _guard = lock();
    let source = "fn f(n):\n    return 1 if n else 1.5\nfn g(n) mem explicit -> int:\n    d = f(n)\n    \
                  ? d\n    return 1\n? g(1)\n? g(0)\n";
    let options = source::options("union_call_explicit");
    let error = compile_source(source, "union_call_explicit", &options)
        .expect_err("the translation refuses the call");
    let text = error.to_string();
    assert!(
        text.contains("a call of `f` returning a value of several possible types inside a `mem explicit` function")
            && text.contains("E-MEM-MANAGED"),
        "{text}"
    );
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// The hook of the native runs of the rule of the handle, linked between the
/// generated code and the runtime through `--wrap`: every concatenation and
/// every call of R19 of the generated code is announced on stderr.
const HANDLE_HOOK: &str = r#"
#include <stdint.h>
#include <stdio.h>

int32_t __real_azro_str_concat(void *ctx, const void *a, const void *b, void *out);
int32_t __real_azro_rt_release_handle(void *ctx, int64_t handle);

int32_t __wrap_azro_str_concat(void *ctx, const void *a, const void *b, void *out)
{
    fputs("concat\n", stderr);
    return __real_azro_str_concat(ctx, a, b, out);
}

int32_t __wrap_azro_rt_release_handle(void *ctx, int64_t handle)
{
    fputs("handle-release\n", stderr);
    return __real_azro_rt_release_handle(ctx, handle);
}
"#;

/// Links `compiled` with the runtime and [`HANDLE_HOOK`]: the link of
/// [`link_executable`] with the object of the hook and its two `--wrap`
/// options. The path of the program comes back.
fn link_hooked(compiled: &azro_codegen::CompiledSlice, options: &CompileOptions) -> PathBuf {
    let dir = &options.out_dir;
    let shim = dir.join("handle_hook.c");
    let shim_object = dir.join("handle_hook.o");
    std::fs::write(&shim, HANDLE_HOOK).expect("the hook is written");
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
        .arg("-Wl,--wrap=azro_str_concat")
        .arg("-Wl,--wrap=azro_rt_release_handle")
        .arg(&runtime)
        .arg("-o")
        .arg(&program)
        .arg("-lpthread")
        .arg("-ldl")
        .arg("-lm")
        .output()
        .expect("the C compiler runs");
    assert!(
        linked.status.success(),
        "the link with the hook failed: {}",
        String::from_utf8_lossy(&linked.stderr)
    );
    program
}

/// C1 of the review VERIFY-64 (AZ-0140): a `ret` whose box may carry the
/// handle of one of several slots. Before, every kept slot stayed in place
/// and the caller took the release of the carried handle alone over: four
/// concatenations and two releases of handles, the other string of each call
/// never released. Each kept slot is now released unless it holds the handle
/// the returned box carries, under the comparison of `take_returned_handle`:
/// one release per concatenation, and both strings print. The twin: a box
/// the caller owns, passed to a callee and returned by it; the slot of the
/// argument holds the handle the returned box carries and stays in place.
#[test]
fn a_ret_of_a_merge_of_two_built_strings_releases_the_handle_the_box_does_not_carry() {
    let _guard = lock();
    let source = "fn g(n):\n    s = \"a\" + \"b\"\n    t = \"c\" + \"d\"\n    \
                  return s if n else t\n? g(1)\n? g(0)\n";
    let options = source::options("concat_merge_ret");
    let compiled =
        compile_source(source, "concat_merge_ret", &options).expect("the source compiles");
    let g = function_text(&compiled.ir_before, "g");
    let release = format!("call i32 @{}", R19_RELEASE_HANDLE);
    assert_eq!(
        count_text(g, &format!("call i32 @{}", R18_STR_CONCAT)),
        2,
        "{g}"
    );
    // The error return releases both slots; the `ret` of the merge releases
    // each slot under a comparison with the handle the box carries, in a
    // block of its own, and the block that returns releases nothing. Since
    // the slice 4f of AZ-0099 each arm also releases, on entry, the slot of
    // the string the other arm returns: two calls more.
    assert_eq!(count_text(g, &release), 6, "{g}");
    let exits = exits_of(g);
    assert!(
        exits
            .iter()
            .filter(|(_, exit, _)| *exit == Exit::Value)
            .all(|(releases, _, _)| *releases == 0),
        "the block that returns the box releases nothing:\n{g}"
    );
    assert_eq!(
        exits
            .iter()
            .filter(|(_, exit, _)| *exit == Exit::Value)
            .count(),
        1,
        "one exit returns the box: {g}"
    );
    assert!(
        exits
            .iter()
            .any(|(releases, exit, _)| *exit == Exit::Error && *releases == 2),
        "the error return releases everything:\n{g}"
    );
    // Two comparisons of a slot with the carried handle, one per kept slot,
    // each branching to a block that releases and a block that keeps, and
    // the release of each in a block of its own.
    assert_eq!(
        g.lines()
            .filter(|line| line.contains(", label %ret.kept."))
            .count(),
        2,
        "{g}"
    );
    let compared: Vec<(String, Vec<&str>)> = blocks(g)
        .into_iter()
        .filter(|(label, _)| label.starts_with("ret.release."))
        .collect();
    assert_eq!(compared.len(), 2, "{g}");
    for (label, lines) in &compared {
        assert_eq!(count(lines, &release), 1, "{label}: {g}");
    }
    for env in RUNS {
        let output = run_program_with_env(
            &link_hooked(&compiled, &options),
            PROGRAM_LIMIT_SECONDS,
            env,
        )
        .expect("the program runs");
        assert_eq!(
            stdout_of(&output),
            "ab\ncd\n",
            "stderr: {}",
            stderr_of(&output)
        );
        assert_eq!(
            output.status.code(),
            Some(0),
            "stderr: {}",
            stderr_of(&output)
        );
        let stderr = stderr_of(&output);
        assert_eq!(stderr.matches("concat\n").count(), 4, "{stderr}");
        // One release per concatenation and, since the slice 4f of AZ-0099,
        // one call of R19 per call on the slot the arm emptied, which the
        // service accepts.
        assert_eq!(
            stderr.matches("handle-release\n").count(),
            6,
            "one release per concatenation and one on an empty slot per call: {stderr}"
        );
        assert_eq!(
            stderr
                .replace("concat\n", "")
                .replace("handle-release\n", ""),
            "",
            "{stderr}"
        );
    }
    let _ = std::fs::remove_dir_all(&options.out_dir);

    // The twin: the caller owns the box and returns the box the callee gives
    // back; the handle stays in the slot of the argument, which the `ret`
    // keeps, and the caller's caller releases it once.
    let source = "fn g(x: str):\n    return x\nfn k():\n    x = \"a\" + \"b\"\n    \
                  s = g(x)\n    return s\n? k()\n? k() == \"ab\"\n";
    let options = source::options("concat_returned_owned");
    let compiled =
        compile_source(source, "concat_returned_owned", &options).expect("the source compiles");
    for env in RUNS {
        let output = run_program_with_env(
            &link_hooked(&compiled, &options),
            PROGRAM_LIMIT_SECONDS,
            env,
        )
        .expect("the program runs");
        assert_eq!(
            stdout_of(&output),
            "ab\ntrue\n",
            "stderr: {}",
            stderr_of(&output)
        );
        assert_eq!(
            output.status.code(),
            Some(0),
            "stderr: {}",
            stderr_of(&output)
        );
        let stderr = stderr_of(&output);
        assert_eq!(stderr.matches("concat\n").count(), 2, "{stderr}");
        assert_eq!(
            stderr.matches("handle-release\n").count(),
            4,
            "the empty slot of each call and the handle of each string, once: {stderr}"
        );
        assert_eq!(
            stderr
                .replace("concat\n", "")
                .replace("handle-release\n", ""),
            "",
            "{stderr}"
        );
    }
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// The stores of a handle into a slot whose name starts with `slot`: the
/// zero of the prologue and the store of the instruction.
fn stores_into(text: &str, slot: &str) -> usize {
    text.lines()
        .filter(|line| {
            line.trim_start().starts_with("store i64 ") && line.contains(&format!("ptr %{slot}"))
        })
        .count()
}

/// The stores of [`stores_into`] whose previous line is a call of R19: the
/// handle of the execution before, released right before the store (AZ-0154).
/// The call is matched anywhere in its line, named or not.
fn stores_after_a_release(text: &str, slot: &str) -> usize {
    text.lines()
        .zip(text.lines().skip(1))
        .filter(|(previous, store)| {
            previous.contains(&format!("@{}", R19_RELEASE_HANDLE))
                && store.trim_start().starts_with("store i64 ")
                && store.contains(&format!("ptr %{slot}"))
        })
        .count()
}

/// The calls of R19 of `text`, anywhere in their line.
fn releases(text: &str) -> usize {
    text.lines()
        .filter(|line| line.contains(&format!("@{}", R19_RELEASE_HANDLE)))
        .count()
}

/// AZ-0154 (C2 of the review VERIFY-73, the program of V73-3): a list
/// literal built again in a loop releases the handle of the iteration before
/// right before its store. Before, the one slot of the literal kept every
/// list of the loop reachable until the end of the thread.
#[test]
fn a_list_literal_built_again_in_a_loop_releases_the_handle_of_the_iteration_before() {
    let _guard = lock();
    let source = "let i = 0\nwhile i < 3\n    let xs = [i, i]\n    ? xs\n    i = i + 1\n";
    let options = source::options("loop_list_release");
    let compiled =
        compile_source(source, "loop_list_release", &options).expect("the source compiles");
    let body = function_text(&compiled.ir_before, "main");
    // The zero of the prologue and the handle of the literal: two stores,
    // the second alone after a release; the two exits release the slot.
    assert_eq!(stores_into(body, "list.handle."), 2, "{body}");
    assert_eq!(stores_after_a_release(body, "list.handle."), 1, "{body}");
    assert_eq!(releases(body), 3, "{body}");
    for env in RUNS {
        let output = run_program_with_env(
            &link_hooked(&compiled, &options),
            PROGRAM_LIMIT_SECONDS,
            env,
        )
        .expect("the program runs");
        assert_eq!(
            stdout_of(&output),
            "[0, 0]\n[1, 1]\n[2, 2]\n",
            "stderr: {}",
            stderr_of(&output)
        );
        assert_eq!(
            output.status.code(),
            Some(0),
            "stderr: {}",
            stderr_of(&output)
        );
        let stderr = stderr_of(&output);
        // Observed (the lab run 52886403043): one release per iteration, three,
        // and one at the exit of the module body: four.
        assert_eq!(stderr.matches("handle-release\n").count(), 4, "{stderr}");
        assert_eq!(stderr.replace("handle-release\n", ""), "", "{stderr}");
    }
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// AZ-0154 (C1 of the review VERIFY-73, the binding test of V72-2): a direct
/// call whose result is a function value, run again in a loop, has one slot
/// `call.handle.` whose store of the handle it takes over is preceded by a
/// release of the handle of the iteration before. The call through its
/// result has a slot too (AZ-0066): the function holds the two.
#[test]
fn a_call_whose_result_is_overwritten_in_a_loop_releases_the_handle_before_its_take_over() {
    let _guard = lock();
    let source = "fn make(n)\n    return () => n\nfn run()\n    let i = 0\n    while i < 3\n        \
                  let g = make(i)\n        ? g()\n        i = i + 1\nrun()\n";
    let options = source::options("loop_call_release");
    let compiled =
        compile_source(source, "loop_call_release", &options).expect("the source compiles");
    let run = function_text(&compiled.ir_before, "run");
    assert_eq!(
        run.lines()
            .filter(|line| line.contains("alloca i64") && line.contains("call.handle."))
            .count(),
        2,
        "{run}"
    );
    // The zero of the prologue and the take-over, per slot: four stores, two
    // after a release, one per call of the body; the two exits release the
    // two slots: six calls of R19 in all. Since the slice 4f of AZ-0099 the
    // two slots are also released at their last use after the print of the
    // body, each followed by the store of no handle: two stores and two
    // calls more.
    assert_eq!(stores_into(run, "call.handle."), 6, "{run}");
    assert_eq!(stores_after_a_release(run, "call.handle."), 4, "{run}");
    assert_eq!(releases(run), 8, "{run}");
    for env in RUNS {
        let output = run_program_with_env(
            &link_hooked(&compiled, &options),
            PROGRAM_LIMIT_SECONDS,
            env,
        )
        .expect("the program runs");
        assert_eq!(
            stdout_of(&output),
            "0\n1\n2\n",
            "stderr: {}",
            stderr_of(&output)
        );
        assert_eq!(
            output.status.code(),
            Some(0),
            "stderr: {}",
            stderr_of(&output)
        );
        let stderr = stderr_of(&output);
        // Observed (the lab run 52886403043): eleven lines, each prescribed:
        // the two slots of `run` release once per iteration in the loop (six),
        // once per iteration at their last use (six, the slice 4f of AZ-0099)
        // and once at its exit (two), and the lifted lambda releases the slot
        // of its read of `n` at each of its three exits (three), as before.
        assert_eq!(stderr.matches("handle-release\n").count(), 17, "{stderr}");
        assert_eq!(stderr.replace("handle-release\n", ""), "", "{stderr}");
    }
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// A call whose callee returns a static string carries no handle, in a loop
/// as elsewhere: the module body opens no slot for it, and the loop rule
/// and the exits name no release (AZ-0196). The plan of the loop rule named
/// the call without a slot before its repair; the lowering consults that
/// plan only for a maker whose slot exists, so the lowered text never
/// released a slot that was not allocated.
#[test]
fn a_str_call_of_a_static_callee_in_a_loop_opens_no_slot_and_names_no_release() {
    let _guard = lock();
    let source = "fn pick(n)\n    if n\n        return \"zed\"\n    return \"abc\"\nlet i = 0\nwhile i < 3\n    \
                  let s = pick(i)\n    ? s\n    i = i + 1\n";
    let options = source::options("loop_str_call_static");
    let compiled =
        compile_source(source, "loop_str_call_static", &options).expect("the source compiles");
    let text = function_text(&compiled.ir_before, "module");
    assert!(
        !text.contains("call.handle."),
        "no slot for the result of the call:\n{text}"
    );
    assert_eq!(releases(text), 0, "no handle, no release:\n{text}");
    let program = options.out_dir.join("program");
    let runtime = locate_runtime_staticlib().expect("the runtime static library");
    link_executable(&compiled.object_path, &runtime, &program).expect("the link");
    let output = run_program(&program, PROGRAM_LIMIT_SECONDS).expect("the program runs");
    assert_eq!(
        stdout_of(&output),
        "abc\nzed\nzed\n",
        "stderr: {}",
        stderr_of(&output)
    );
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// AZ-0154: a `for` body inside a function holding a list literal and a
/// read of a dict by a key: each store of the body into the slot of its
/// instruction is preceded by the release of the handle of the iteration
/// before.
#[test]
fn a_for_body_holding_a_list_literal_and_a_dict_read_releases_before_each_store() {
    let _guard = lock();
    let source = "fn run()\n    let d = {1: 10, 2: 20, 3: 30}\n    let total = 0\n    \
                  for x in [1, 2, 3]\n        let xs = [x]\n        let v = d[x]\n        \
                  total = total + v\n    return total\n? run()\n";
    let options = source::options("for_body_release");
    let compiled =
        compile_source(source, "for_body_release", &options).expect("the source compiles");
    let run = function_text(&compiled.ir_before, "run");
    // The element of the `for` and the literal of the body store into a
    // `list.handle.` slot after a release; the read of the dict into a
    // `dict.handle.` slot after one. The list of the `for` and the dict are
    // built before the loop: their stores release nothing. Since the slice
    // 4f of AZ-0099 the element, the literal and the read are also released
    // at their last use in the body, each followed by the store of no handle.
    assert_eq!(stores_after_a_release(run, "list.handle."), 4, "{run}");
    assert_eq!(stores_after_a_release(run, "dict.handle."), 2, "{run}");
    for env in RUNS {
        let output = run_program_with_env(
            &link_hooked(&compiled, &options),
            PROGRAM_LIMIT_SECONDS,
            env,
        )
        .expect("the program runs");
        assert_eq!(stdout_of(&output), "60\n", "stderr: {}", stderr_of(&output));
        assert_eq!(
            output.status.code(),
            Some(0),
            "stderr: {}",
            stderr_of(&output)
        );
        assert_eq!(
            stderr_of(&output).replace("handle-release\n", ""),
            "",
            "{}",
            stderr_of(&output)
        );
    }
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// The calls of `service` in the blocks of `text` whose label starts with
/// `prefix` (AZ-0160): the IR counts them per block, since a store site
/// names one call of the store with the payload of the value and one with
/// no handle.
fn calls_in_blocks(text: &str, prefix: &str, service: &str) -> usize {
    blocks(text)
        .into_iter()
        .filter(|(label, _)| label.starts_with(prefix))
        .map(|(_, lines)| count(&lines, &format!("call i32 @{service}(")))
        .sum()
}

/// AZ-0149 and AZ-0160: the store of a module-level binding in the lowered
/// text. A value that carries a handle of the heap (a closure, a list, a
/// dict, a built string) is registered in the global root table by the FIRST
/// store of its binding: one call of `azro_rt_global_register`, which keeps
/// the handle in the private word `azro.global.handle.<slot>` of the binding.
/// Every later store of the binding is one call of `azro_rt_global_store` into
/// that slot, in the block `global.store` of its site; a box that carries no
/// handle (a scalar, a static string, a function value built by `fn.ref`)
/// empties the slot of a binding that owns one, in the block `global.empty`
/// of its site, and is stored as it is otherwise. Each site names both calls,
/// since the kind of the box decides at run time; a site whose operand is
/// built by `fn.ref` names the registration and the store never. Before
/// AZ-0160 every store registered a slot of its own and nothing released the
/// first.
///
/// The shapes are those of C1 of the review VERIFY-77: a `let` of a call
/// result a function reads, a binding of each arm of an `if`, a
/// destructuring (one site per name), a binding of a file that imports a
/// module, a store in a loop (one site, executed per iteration) and a
/// rebinding. Each program has a function that reads the binding: a name no
/// function reads is a local of the module body, which stores no slot.
#[test]
fn a_module_level_binding_registers_once_and_stores_into_its_slot_afterwards() {
    let _guard = lock();
    let make = "fn make(n)\n    return x => x + n\n";
    let reader = "fn f()\n    return g(1)\n? f()\n";
    // (tag, source, registrations, stores into the slot, stores that empty
    // the slot, words of a global handle declared)
    for (tag, source, registrations, stores, empties, words) in [
        (
            "binding_closure_registered",
            format!("{make}g = make(2)\n{reader}"),
            1,
            1,
            1,
            1,
        ),
        (
            "binding_closure_reassigned",
            format!("{make}g = make(2)\ng = make(3)\n{reader}"),
            2,
            2,
            2,
            1,
        ),
        // At run time one registration and three stores for three
        // reassignments: the second, the third and the fourth store take the
        // slot the first registered.
        (
            "binding_closure_reassigned_three_times",
            format!("{make}g = make(2)\ng = make(3)\ng = make(4)\ng = make(5)\n{reader}"),
            4,
            4,
            4,
            1,
        ),
        (
            "binding_let_call_result",
            format!("{make}let g = make(2)\n{reader}"),
            1,
            1,
            1,
            1,
        ),
        (
            "binding_conditional",
            format!("{make}if true\n    g = make(2)\nelse\n    g = make(3)\n{reader}"),
            2,
            2,
            2,
            1,
        ),
        (
            "binding_destructuring",
            format!(
                "{make}let [g, h] = [make(2), make(3)]\nfn f()\n    return g(1) + h(1)\n? f()\n"
            ),
            2,
            2,
            2,
            2,
        ),
        (
            "binding_import",
            format!(
                "import math\n{make}g = make(2)\nfn f()\n    return g(1)\n? math.sqrt(16)\n? f()\n"
            ),
            1,
            1,
            1,
            1,
        ),
        (
            "binding_store_in_a_loop",
            "s = \"a\" + \"b\"\nlet i = 0\nwhile i < 3\n    s = \"c\" + \"d\"\n    i = i + 1\n\
             fn f()\n    return len(s)\n? f()\n"
                .to_owned(),
            2,
            2,
            2,
            1,
        ),
        // The store inside `f` binds a local: the module body alone stores,
        // once; `h` reads the binding.
        (
            "binding_store_inside_a_function",
            format!(
                "{make}g = make(2)\nfn f()\n    g = make(3)\n    return g(1)\nfn h()\n    \
                 return g(1)\n? f()\n? h()\n"
            ),
            1,
            1,
            1,
            1,
        ),
        // A lambda that captures nothing is a function value built by
        // `fn.ref`, which carries no handle by construction: no registration
        // and no kind test; the site still names the store that empties a
        // slot, for a binding that owned one before.
        (
            "binding_lambda_not_registered",
            "h = x => x * 2\nfn f()\n    return h(1)\n? f()\n".to_owned(),
            0,
            0,
            1,
            1,
        ),
        // A binding that takes a value without a handle after one with a
        // handle: the second site empties the slot at run time.
        (
            "binding_list_then_scalar",
            "xs = [1, 2]\nxs = 5\nfn f()\n    ? xs\nf()\n? xs\n".to_owned(),
            2,
            2,
            2,
            1,
        ),
    ] {
        let options = source::options(tag);
        let compiled = compile_source(&source, tag, &options).expect("the source compiles");
        let text = &compiled.ir_before;
        let body = function_text(text, "module");
        // A call of a service assigns its status: the line names the call
        // after its result; the declaration of the module names no call.
        assert_eq!(
            body.matches("call i32 @azro_rt_global_register(").count(),
            registrations,
            "{tag}: the registrations of the module body\n{body}"
        );
        assert_eq!(
            body.matches("call i32 @azro_rt_global_store(").count(),
            stores + empties,
            "{tag}: the stores of the module body\n{body}"
        );
        assert_eq!(
            calls_in_blocks(body, "global.store", "azro_rt_global_store"),
            stores,
            "{tag}: the stores into the slot of the binding\n{body}"
        );
        assert_eq!(
            calls_in_blocks(body, "global.empty", "azro_rt_global_store"),
            empties,
            "{tag}: the stores that empty the slot\n{body}"
        );
        // The word of the global handle of each binding of the program: one
        // private global per binding, written by the registration of a site
        // alone.
        let declared = text
            .lines()
            .filter(|line| line.starts_with("@azro.global.handle.") && line.contains(" = "))
            .count();
        assert_eq!(declared, words, "{tag}:\n{text}");
        let written = body
            .lines()
            .filter(|line| {
                line.trim_start().starts_with("store i64 ") && line.contains("@azro.global.handle.")
            })
            .count();
        assert_eq!(
            written, registrations,
            "{tag}: the registration alone writes the word\n{body}"
        );
        // No function other than the module body names either service: a
        // function reads the binding through its LLVM global alone. The
        // module body is the program entry; every other function is mangled.
        for function in text.split("define ").skip(1) {
            let name = function
                .split('@')
                .nth(1)
                .and_then(|rest| rest.split('(').next())
                .unwrap_or("");
            if name == abi::PROGRAM_ENTRY {
                continue;
            }
            assert!(
                !function.contains("azro_rt_global"),
                "{tag}: @{name} names a service of the global root table\n{function}"
            );
        }
        let _ = std::fs::remove_dir_all(&options.out_dir);
    }
    // A module without a module-level slot declares neither service and no
    // word of a global handle: its LLVM module is unchanged.
    let options = source::options("binding_none");
    let compiled =
        compile_source("let x = 1\n? x\n", "binding_none", &options).expect("the source compiles");
    let text = &compiled.ir_before;
    assert!(!text.contains("azro_rt_global"), "{text}");
    assert!(!text.contains("azro.global.handle."), "{text}");
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

// The forms of the error text (AZ-0157): the lowered text of a guarded call
// and of the three services the forms call. The module is hand-built: the
// translation of the statements is not part of this slice.

/// A module with a guarded call whose catch block reads the code, takes the
/// text and re-raises the error, and a function that raises a value.
fn errors_module() -> Module {
    let at = azro_ir::SourceLoc::new(1, 1);
    let ins = |result: Option<&str>, ty: Option<Type>, op: azro_ir::Op| azro_ir::Instruction {
        result: result.map(ValueId::from),
        ty,
        op,
        loc: at,
    };
    let block = |label: &str, instrs: Vec<azro_ir::Instruction>, term: azro_ir::Terminator| {
        azro_ir::Block {
            label: azro_ir::Label::from(label),
            params: vec![],
            instrs,
            term,
        }
    };
    let ret = || azro_ir::Terminator::Ret {
        value: None,
        loc: at,
    };
    let function = |name: &str, blocks: Vec<azro_ir::Block>| azro_ir::Function {
        name: azro_ir::FnName::from(name),
        params: vec![],
        result: Type::None,
        loc: Some(at),
        slots: vec![],
        blocks,
    };
    Module {
        classes: vec![],
        name: "errors".to_owned(),
        slots: vec![],
        functions: vec![
            function("g", vec![block("entry", vec![], ret())]),
            function(
                "f",
                vec![
                    block(
                        "entry",
                        vec![ins(
                            Some("r"),
                            Some(Type::None),
                            azro_ir::Op::Call {
                                callee: azro_ir::FnName::from("g"),
                                args: vec![],
                                catch: Some(azro_ir::Label::from("c")),
                            },
                        )],
                        ret(),
                    ),
                    block(
                        "c",
                        vec![
                            ins(Some("k"), None, azro_ir::Op::ErrCode),
                            ins(Some("e"), None, azro_ir::Op::ErrTake),
                        ],
                        azro_ir::Terminator::RaiseErr {
                            code: ValueId::from("k"),
                            text: ValueId::from("e"),
                            loc: at,
                        },
                    ),
                    block("err", vec![], azro_ir::Terminator::RetErr),
                ],
            ),
            function(
                "h",
                vec![
                    block(
                        "entry",
                        vec![
                            azro_ir::Instruction {
                                result: Some(ValueId::from("a")),
                                ty: None,
                                op: azro_ir::Op::ConstInt(3),
                                loc: at,
                            },
                            ins(
                                Some("ab"),
                                Some(Type::Dynamic),
                                azro_ir::Op::Box {
                                    operand: ValueId::from("a"),
                                },
                            ),
                        ],
                        azro_ir::Terminator::RaiseValue {
                            value: ValueId::from("ab"),
                            loc: at,
                        },
                    ),
                    block("err", vec![], azro_ir::Terminator::RetErr),
                ],
            ),
        ],
    }
}

fn lowered_errors_text() -> String {
    let _guard = lock();
    let ir = errors_module();
    let options = options("errors_forms", Optimization::Default);
    let compiled = compile_slice(&ir, &options).expect("the module lowers");
    assert!(
        compiled.ir_before.contains("_g(ptr %0)"),
        "{}",
        compiled.ir_before
    );
    compiled.ir_before
}

#[test]
fn a_guarded_call_branches_to_its_catch_target_instead_of_the_error_block() {
    let text = lowered_errors_text();
    let lines: Vec<&str> = text.lines().map(str::trim_start).collect();
    let call = lines
        .iter()
        .position(|line| line.starts_with("call void @azro_fn_") && line.contains("_g("))
        .expect("the call of @g");
    let branch = lines[call..]
        .iter()
        .find(|line| line.starts_with("br i1 "))
        .expect("the conditional branch after the call");
    let labels: Vec<&str> = branch.split("label ").skip(1).map(str::trim).collect();
    assert_eq!(labels.len(), 2, "{branch}");
    // The error goes to the catch target `c`, never to the error block.
    // The lowering prefixes the label of a block with `b_`.
    assert!(labels[0].starts_with("%b_c"), "{branch}");
    assert!(!branch.contains("err"), "{branch}");
}

/// AZ-0157: the lowered text of a `try` translated from source. With a
/// `catch` clause the call of the lifted body branches to its catch target,
/// which takes the error through R42; with `finally` alone the catch target
/// restores the error through R43; `raise` calls R44.
#[test]
fn a_try_from_source_lowers_to_a_guarded_call_a_take_and_a_restore() {
    let _guard = lock();
    let lowered = |tag: &str, source: &str| {
        let options = source::options(tag);
        let compiled = compile_source(source, tag, &options)
            .unwrap_or_else(|error| panic!("{tag}: the source does not compile: {error}"));
        let _ = std::fs::remove_dir_all(&options.out_dir);
        compiled.ir_before
    };
    let caught = lowered("try_source_caught", "try\n    ? 1 // 0\ncatch e\n    ? e\n");
    let branch = caught
        .lines()
        .map(str::trim_start)
        .skip_while(|line| !line.starts_with("call void @azro_fn_") || !line.contains("_try_"))
        .find(|line| line.starts_with("br i1 "))
        .expect("the branch after the guarded call");
    assert!(!branch.contains("err"), "{branch}");
    assert_eq!(
        count_text(&caught, "call i32 @azro_err_take(ptr"),
        1,
        "{caught}"
    );
    assert_eq!(count_text(&caught, "call i32 @azro_err_restore(ptr"), 0);
    let restored = lowered(
        "try_source_finally",
        "try\n    ? 1 // 0\nfinally\n    ? \"done\"\n",
    );
    assert_eq!(count_text(&restored, "call i32 @azro_err_take(ptr"), 1);
    assert_eq!(count_text(&restored, "call i32 @azro_err_restore(ptr"), 1);
    let raised = lowered("raise_source", "raise \"negative\"\n");
    assert_eq!(count_text(&raised, "call i32 @azro_err_raise_value(ptr"), 1);
}

#[test]
fn the_forms_of_the_error_text_call_their_services_with_the_right_arguments() {
    let text = lowered_errors_text();
    assert!(text.contains(abi::R42_DECLARE), "{text}");
    assert!(text.contains(abi::R43_DECLARE), "{text}");
    assert!(text.contains(abi::R44_DECLARE), "{text}");
    assert_eq!(
        count_text(&text, "call i32 @azro_err_take(ptr"),
        1,
        "{text}"
    );
    assert_eq!(
        count_text(&text, "call i32 @azro_err_restore(ptr"),
        1,
        "{text}"
    );
    assert_eq!(
        count_text(&text, "call i32 @azro_err_raise_value(ptr"),
        1,
        "{text}"
    );
    // The restore hands the code as an i32 after the context; the raise of a
    // value hands the box alone.
    let restore = text
        .lines()
        .find(|line| line.contains("call i32 @azro_err_restore("))
        .expect("the call of R43");
    assert!(restore.contains(", i32 "), "{restore}");
    // `err.code` is a load at offset 0 of the thread state, widened to an int.
    assert!(text.contains("sext i32 "), "{text}");
}

/// The text the take builds is a managed string: its handle is registered
/// for the whole function, so the error edge of a body releases it through
/// R19 (rule M5). The catch block takes the error and returns at once: the
/// text is a temporary of its statement, released at its end (AZ-0184), and
/// the returns release nothing of it. The body is the module body, which has
/// no call-depth bracket: its exits are the normal return, the catch block
/// and the error edge.
#[test]
fn every_exit_of_the_body_that_takes_the_error_releases_the_handle_of_the_take() {
    let _guard = lock();
    let ir = errors_module();
    let mut body = azro_ir::Function {
        name: azro_ir::FnName::from("module"),
        ..ir.functions[1].clone()
    };
    let catch = body
        .blocks
        .iter_mut()
        .find(|block| block.label.as_str() == "c")
        .expect("the catch block");
    let loc = catch.instrs[0].loc;
    catch.term = azro_ir::Terminator::Ret { value: None, loc };
    let module = Module {
        functions: vec![ir.functions[0].clone(), body],
        ..ir
    };
    let options = options("take_release", Optimization::Default);
    let compiled = compile_slice(&module, &options).expect("the module lowers");
    let _ = std::fs::remove_dir_all(&options.out_dir);
    let text = &compiled.ir_before;
    assert_eq!(count_text(text, "call i32 @azro_err_take(ptr"), 1, "{text}");
    // The lines of the module body: from its `define` to the next one.
    let start = text
        .lines()
        .position(|line| line.starts_with("define ") && line.contains("@azro_program_main("))
        .expect("the define of the module body");
    let end = text
        .lines()
        .skip(start + 1)
        .position(|line| line.starts_with("define "))
        .map_or(text.lines().count(), |end| start + 1 + end);
    let lowered = text
        .lines()
        .take(end)
        .skip(start)
        .collect::<Vec<_>>()
        .join("\n");
    every_exit_releases(&lowered, 0, 3);
}

/// AZ-0161: an interpolated string from source lowers to one call of R51 per
/// part the translation does not know to be a string and one call of R18 per
/// join. `? $"1 + 2 = ${1 + 2}"` spells the int through R51 and joins the
/// literal to its text; `? $"a $"` is a `const.str` and calls neither;
/// `? $"($name)"` on a module-level binding spells the binding through R51
/// and joins three pieces. The service is declared once.
#[test]
fn the_interpolated_string_calls_r51_once_per_spelled_part_and_r18_once_per_join() {
    let _guard = lock();
    let options = source::options("interp_text");
    let compiled = compile_source(
        "? $\"1 + 2 = ${1 + 2}\"\n? $\"a $\"\nname = \"world\"\n? $\"($name)\"\n",
        "interp_text",
        &options,
    )
    .expect("the source compiles");
    let text = &compiled.ir_before;
    assert_eq!(
        count_text(text, &format!("call i32 @{}", abi::R51_VALUE_TEXT)),
        2,
        "one call of R51 per spelled part:\n{text}"
    );
    assert_eq!(
        count_text(text, &format!("call i32 @{}", R18_STR_CONCAT)),
        3,
        "one call of R18 per join:\n{text}"
    );
    assert_eq!(
        count_text(text, &format!("declare i32 @{}", abi::R51_VALUE_TEXT)),
        1,
        "{text}"
    );
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// The three operands of a conditional branch ending a block: its condition,
/// the label taken when the condition holds and the label taken otherwise.
fn branch<'t>(label: &str, terminator: &'t str) -> (&'t str, &'t str, &'t str) {
    let rest = terminator.strip_prefix("br i1 ").unwrap_or_else(|| {
        panic!("the block {label} does not end in a conditional branch: {terminator}")
    });
    let mut operands = rest.split(", label %");
    (
        operands.next().unwrap_or_default(),
        operands.next().unwrap_or_default(),
        operands.next().unwrap_or_default(),
    )
}

/// The private word of the global root table the condition `on` of a branch
/// ends a block with, as the lowering writes it when the branch decides on the
/// handle a module-level binding owns: `on` is a value defined by
/// `icmp ne i64 <X>, 0` where `<X>` is defined by a load of one
/// `@azro.global.handle.<word>` of the module; `None` when the condition is
/// anything else. The block is found by its own condition: the names of two
/// blocks are never compared (a site writes its block `global.plain` before
/// its block `global.carry`, and two sites of one binding name two loads).
fn handle_word_of(lines: &[&str], on: &str) -> Option<String> {
    if !on.starts_with('%') {
        return None;
    }
    let compare = format!("{on} = icmp ne i64 ");
    let compared = lines
        .iter()
        .copied()
        .find(|line| line.starts_with(&compare))?;
    let loaded = compared.strip_prefix(&compare)?.strip_suffix(", 0")?;
    let load = format!("{loaded} = load i64, ptr @azro.global.handle.");
    let line = lines.iter().copied().find(|line| line.starts_with(&load))?;
    // The word ends at the alignment that follows it (`global.g, align 4`).
    let word = line[load.len()..].split(',').next().unwrap_or_default();
    Some(word.trim().to_owned())
}

/// AZ-0160 (C5 of the review VERIFY-81): each branch on the slot of a
/// module-level binding is taken on the handle the binding owns, by a
/// condition of its own. In the block `global.plain` of a store site (a box
/// that carries no handle empties the slot the binding owns or is stored as
/// it is) and in the block `global.carry` (a box that carries a handle takes
/// the slot or registers one), the operand of the `br i1` is defined by the
/// comparison of the private word of the binding with zero, and that word
/// alone is loaded: no constant reaches a `br i1`. A branch on a constant
/// changes which values stay rooted and which service runs, and no other
/// call of the text changes: the condition alone binds it. Every site has a
/// block `global.plain`; a site whose operand is built by `fn.ref` carries
/// no handle by construction and has no block `global.carry`.
#[test]
fn a_store_of_a_module_level_binding_branches_on_the_handle_of_its_slot() {
    let _guard = lock();
    let make = "fn make(n)\n    return x => x + n\n";
    // (tag, source, blocks `global.plain`, blocks `global.carry`, declared words)
    for (tag, source, plains, carries, words) in [
        (
            "list_then_scalar",
            "xs = [1, 2]\nxs = 5\nfn f()\n    return xs\n? f()\n".to_owned(),
            2,
            2,
            1,
        ),
        (
            "scalar_then_list",
            "xs = 5\nxs = [1, 2]\nfn f()\n    return xs\n? f()\n".to_owned(),
            2,
            2,
            1,
        ),
        // A lambda that captures nothing is built by `fn.ref`: its site has
        // no kind test and no block `global.carry`.
        (
            "lambda_then_scalar",
            "h = x => x * 2\nh = 5\nfn f()\n    return h\n? f()\n".to_owned(),
            2,
            1,
            1,
        ),
        (
            "closure_then_scalar",
            format!("{make}g = make(2)\ng = 5\nfn f()\n    return g\n? f()\n"),
            2,
            2,
            1,
        ),
        // A destructuring binds two bindings: four sites over two words. A
        // function reads a binding through a form that accepts any kind: a
        // call of a binding that holds an `int` is refused by the translation.
        (
            "two_bindings",
            format!(
                "{make}let [g, h] = [make(2), make(3)]\ng = 5\nh = 5\nfn f()\n    return g + h\n? f()\n"
            ),
            4,
            4,
            2,
        ),
    ] {
        let options = source::options(tag);
        let compiled = compile_source(&source, tag, &options).expect("the source compiles");
        let text = &compiled.ir_before;
        let body = function_text(text, "module");
        let lines: Vec<&str> = body.lines().map(str::trim_start).collect();
        // The private word of every module-level binding of the program.
        let declared: Vec<&str> = text
            .lines()
            .filter(|line| line.starts_with("@azro.global.handle.") && line.contains(" = "))
            .map(|line| {
                line.strip_prefix("@azro.global.handle.")
                    .and_then(|rest| rest.split_once(" = "))
                    .map_or("", |(word, _)| word)
            })
            .collect();
        assert_eq!(declared.len(), words, "{tag}: the words declared\n{text}");
        let mut loaded = Vec::new();
        let mut plain = 0;
        let mut carry = 0;
        for (label, block_lines) in blocks(body) {
            let Some(terminator) = block_lines.last().copied() else {
                continue;
            };
            let site = label.starts_with("global.plain") || label.starts_with("global.carry");
            if !site {
                continue;
            }
            let (on, taken, other) = branch(&label, terminator);
            if label.starts_with("global.plain") {
                assert!(
                    taken.starts_with("global.empty") && other.starts_with("global.as.is"),
                    "{tag}: {terminator}\n{body}"
                );
                plain += 1;
            } else {
                assert!(
                    taken.starts_with("global.store") && other.starts_with("global.register"),
                    "{tag}: {terminator}\n{body}"
                );
                carry += 1;
            }
            let word = handle_word_of(&lines, on).unwrap_or_else(|| {
                panic!(
                    "{tag}: the block {label} does not branch on the handle the binding owns: {terminator}\n{body}"
                )
            });
            assert!(
                declared.contains(&word.as_str()),
                "{tag}: the block {label} branches on {word}, the word of no binding of the program\n{body}"
            );
            loaded.push(word);
        }
        assert_eq!(plain, plains, "{tag}: the blocks `global.plain`\n{body}");
        assert_eq!(carry, carries, "{tag}: the blocks `global.carry`\n{body}");
        for word in declared {
            assert!(
                loaded.iter().any(|loaded| loaded.as_str() == word),
                "{tag}: no branch loads the word {word}\n{body}"
            );
        }
    }
}

/// AZ-0171: the five methods of a string lower to one call of their entry
/// each — R60 for `upper`, R61 for `split`, R62 for `find` and R55 for
/// `repeat` — and `contains` to one call of R36, the membership of `part in
/// s`: never to R33, the membership in a list, nor to R50, the call of a
/// method of an instance. The receiver and the argument of a call that are
/// calls themselves are called before the service, the receiver first.
#[test]
fn the_methods_of_a_string_call_their_entry_once_after_their_operands() {
    let _guard = lock();
    let tag = "string_methods_text";
    let options = source::options(tag);
    let compiled = compile_source(
        "fn part()\n    return \"b\"\nfn whole()\n    return \"abc\"\n\
         ? whole().find(part())\n? whole().split(part())\n? whole().contains(part())\n\
         ? \"abc\".upper()\n? \"ab\".repeat(2)\n",
        tag,
        &options,
    )
    .expect("the source compiles");
    let text = &compiled.ir_before;
    for service in [
        R60_STR_UPPER,
        R61_STR_SPLIT,
        R62_STR_FIND,
        R55_STR_REPEAT,
        R36_STR_CONTAINS,
    ] {
        assert_eq!(
            count_text(text, &format!("call i32 @{service}")),
            1,
            "one call of {service}:\n{text}"
        );
        assert_eq!(
            count_text(text, &format!("declare i32 @{service}")),
            1,
            "{service} is declared once:\n{text}"
        );
    }
    // The membership in a list and the call of a method of an instance are
    // declared with every service and never called.
    assert_eq!(
        count_text(text, &format!("call i32 @{R33_LIST_HAS}")),
        0,
        "{text}"
    );
    assert_eq!(
        count_text(text, &format!("call i32 @{R50_INSTANCE_CALL}")),
        0,
        "{text}"
    );
    let _ = std::fs::remove_dir_all(&options.out_dir);
    // The receiver's call precedes the argument's, which precedes the
    // service, on each line.
    let body = function_text(text, "module");
    let at =
        |needle: &str| -> Vec<usize> { body.match_indices(needle).map(|(at, _)| at).collect() };
    let whole = at(&format!("@{}", abi::mangle_function(tag, "whole")));
    let part = at(&format!("@{}", abi::mangle_function(tag, "part")));
    let find = at(&format!("call i32 @{R62_STR_FIND}"));
    let split = at(&format!("call i32 @{R61_STR_SPLIT}"));
    let contains = at(&format!("call i32 @{R36_STR_CONTAINS}"));
    assert_eq!((whole.len(), part.len()), (3, 3), "{body}");
    assert!(
        whole[0] < part[0]
            && part[0] < find[0]
            && find[0] < whole[1]
            && whole[1] < part[1]
            && part[1] < split[0]
            && split[0] < whole[2]
            && whole[2] < part[2]
            && part[2] < contains[0],
        "{body}"
    );
}

/// AZ-0171: `str.upper` and `str.split` are managed boxes whose handle the
/// function releases at each of its exits, as `str.get` is; `str.find`
/// carries no handle.
#[test]
fn the_upper_and_the_split_of_a_string_release_their_handle_at_each_exit() {
    let _guard = lock();
    let options = source::options("string_methods_handles");
    let compiled = compile_source(
        "fn f(s: str)\n    ? s.upper()\n    ? s.split(\",\")\n    ? s.find(\"b\")\n\
         f(\"a,b\")\n",
        "string_methods_handles",
        &options,
    )
    .expect("the source compiles");
    let text = &compiled.ir_before;
    let f = function_text(text, "f");
    // Two handle slots, one for `upper` and one for `split`: the return and
    // the error edge release both; the exit of the check of the depth of the
    // call at the entry, before a slot holds a handle, releases none; no exit
    // releases one alone.
    let exits = exits_of(f);
    let early = exits.iter().filter(|(releases, ..)| *releases == 0).count();
    let full = exits.iter().filter(|(releases, ..)| *releases == 2).count();
    assert_eq!(early, 1, "one exit releases none:\n{f}");
    assert!(full >= 2, "the return and the error edge:\n{f}");
    assert_eq!(exits.len(), early + full, "never one alone:\n{f}");
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// AZ-0325: `str.ord` is the call of R63; the `int64_t` it answers carries
/// no handle, so the function releases none for it.
#[test]
fn the_code_point_of_a_string_is_the_call_of_r63() {
    let _guard = lock();
    let options = source::options("string_ord");
    let compiled =
        compile_source("? ord(\"A\")\n", "string_ord", &options).expect("the source compiles");
    let text = &compiled.ir_before;
    assert!(text.contains("@azro_str_ord("), "{text}");
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// AZ-0342: `int.chr` and `int.hex` are the calls of R64 and R65; each result
/// is a managed string box whose handle the function releases at each of its
/// exits, as `str.upper` is. The two services take the marker of the ABI to
/// 1.6.
#[test]
fn the_string_of_a_code_point_and_of_an_int_are_the_calls_of_r64_and_r65() {
    let _guard = lock();
    let options = source::options("builtin_chr_hex_handles");
    let compiled = compile_source(
        "fn f(n)\n    ? chr(n)\n    ? hex(n)\nf(65)\n",
        "builtin_chr_hex_handles",
        &options,
    )
    .expect("the source compiles");
    let text = &compiled.ir_before;
    assert!(text.contains(&format!("@{R64_INT_CHR}(")), "{text}");
    assert!(text.contains(&format!("@{R65_INT_HEX}(")), "{text}");
    let f = function_text(text, "f");
    // Two handle slots, one for each result: the return and the error edge
    // release both; the exit of the check of the depth of the call at the
    // entry, before a slot holds a handle, releases none; no exit releases
    // one alone.
    let exits = exits_of(f);
    let early = exits.iter().filter(|(releases, ..)| *releases == 0).count();
    let full = exits.iter().filter(|(releases, ..)| *releases == 2).count();
    assert_eq!(early, 1, "one exit releases none:\n{f}");
    assert!(full >= 2, "the return and the error edge:\n{f}");
    assert_eq!(exits.len(), early + full, "never one alone:\n{f}");
    let _ = std::fs::remove_dir_all(&options.out_dir);
    // R10 (AZ-0343) took the marker to 1.7, R12 (AZ-0354) to 1.8, R11
    // and R15 (AZ-0360) to 1.9, R66 (AZ-0372) to 1.10 and the retirement of
    // R4 and R9 to 1.11.
    assert_eq!(abi::ABI_VERSION_1, 65_547);
}

/// The releases among the blocks of `text` that do not return and empty a
/// slot: a call of R19 followed by the store of no handle (the slice 4f).
fn emptied_outside_exits(text: &str) -> usize {
    blocks(text)
        .iter()
        .filter(|(_, lines)| !lines.iter().any(|line| line.starts_with("ret")))
        .map(|(_, lines)| emptied_pairs(lines))
        .sum()
}

/// AZ-0099, slice 4f: a concatenation and an interpolation built by a
/// function and read in one arm of a conditional are released after their
/// last read in that arm and on entry of the other arm, which reads nothing
/// of them; the exits still release the slots, which then name no handle,
/// and the program runs as before.
#[test]
fn a_concatenation_and_an_interpolation_are_released_at_their_last_use_on_each_arm() {
    let _guard = lock();
    let source = "fn f(c) -> int\n    let s = \"a\" + \"b\"\n    let t = $\"c=$c\"\n    if c\n        \
                  ? s\n        ? t\n    return 0\n? f(1)\n? f(0)\n";
    let options = source::options("last_use_strings");
    let compiled =
        compile_source(source, "last_use_strings", &options).expect("the source compiles");
    let f = function_text(&compiled.ir_before, "f");
    assert!(emptied_outside_exits(f) >= 3, "{f}");
    assert_eq!(releasing_exits(f, slot_count(f)), 2, "{f}");
    let program = options.out_dir.join("program");
    let runtime = locate_runtime_staticlib().expect("the runtime static library");
    link_executable(&compiled.object_path, &runtime, &program).expect("the link");
    let output = run_program(&program, PROGRAM_LIMIT_SECONDS).expect("the program runs");
    assert_eq!(
        stdout_of(&output),
        "ab\nc=1\n0\n0\n",
        "stderr: {}",
        stderr_of(&output)
    );
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// AZ-0099, slice 4f: a list literal and a dict literal built by a function
/// follow the same rule (the family of the lists; the helpers of the text
/// are those of this file).
#[test]
fn a_list_literal_and_a_dict_literal_are_released_at_their_last_use_on_each_arm() {
    let _guard = lock();
    let source = "fn f(c) -> int\n    let xs = [1, 2]\n    let d = {\"a\": 1}\n    if c\n        \
                  ? xs\n        ? d\n    return 0\n? f(1)\n? f(0)\n";
    let options = source::options("last_use_lists");
    let compiled = compile_source(source, "last_use_lists", &options).expect("the source compiles");
    let f = function_text(&compiled.ir_before, "f");
    assert!(emptied_outside_exits(f) >= 4, "{f}");
    assert_eq!(releasing_exits(f, slot_count(f)), 2, "{f}");
    let program = options.out_dir.join("program");
    let runtime = locate_runtime_staticlib().expect("the runtime static library");
    link_executable(&compiled.object_path, &runtime, &program).expect("the link");
    let output = run_program(&program, PROGRAM_LIMIT_SECONDS).expect("the program runs");
    assert_eq!(
        stdout_of(&output),
        "[1, 2]\n{'a': 1}\n0\n0\n",
        "stderr: {}",
        stderr_of(&output)
    );
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    let _ = std::fs::remove_dir_all(&options.out_dir);
}
