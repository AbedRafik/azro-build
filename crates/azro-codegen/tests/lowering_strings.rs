//! The lowering of the concatenation of two strings with LLVM 23.1
//! (`llvm23-1`; AZ-0099, slice 3): the IR names R18 `azro_str_concat` and
//! R19 `azro_rt_release_handle`, every exit of a function releases the handles
//! it registered, a managed string does not cross a function boundary, any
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
use std::sync::Mutex;

use azro_codegen::abi;
use azro_codegen::compile_source;
use azro_codegen::link::{link_executable, locate_runtime_staticlib};
use azro_codegen::{CodegenError, CompileOptions, LoweringError, Optimization, compile_slice};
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

/// Every block of `text` that returns releases exactly `handles` handles
/// before its `ret`, and no other block releases any; at least `exits` blocks
/// return (the pipeline may merge blocks, so the count is asserted on the IR
/// before it alone).
fn every_exit_releases(text: &str, handles: usize, exits: usize) {
    let mut exits_seen = 0;
    for (label, lines) in blocks(text) {
        let releases = count(&lines, &format!("call i32 @{}", abi::R19_RELEASE_HANDLE));
        let returns = lines.iter().filter(|line| line.starts_with("ret")).count();
        if returns == 0 {
            assert_eq!(
                releases, 0,
                "{label}: a block that does not exit releases nothing"
            );
            continue;
        }
        exits_seen += 1;
        assert_eq!(returns, 1, "{label}: one return per exit block");
        assert_eq!(
            releases, handles,
            "{label}: every exit releases every handle"
        );
        let last_release = lines
            .iter()
            .rposition(|line| line.contains(&format!("@{}", abi::R19_RELEASE_HANDLE)))
            .expect("a release");
        let ret_at = lines
            .iter()
            .position(|line| line.starts_with("ret"))
            .expect("the ret");
        assert!(
            last_release < ret_at,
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
            every_exit_releases(
                text,
                1,
                if text.as_str() == before.as_str() {
                    2
                } else {
                    0
                },
            );
        }
        let _ = std::fs::remove_dir_all(&options.out_dir);
    }
}

fn count_text(text: &str, needle: &str) -> usize {
    text.lines().filter(|line| line.contains(needle)).count()
}

/// A result that concatenates again, in both operand positions: two
/// concatenations, two handles, two prints, and two releases on every exit.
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
        every_exit_releases(
            text,
            3,
            if text.as_str() == compiled.ir_before.as_str() {
                2
            } else {
                0
            },
        );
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

/// A managed string is released on the exit of its function, so it cannot be
/// an argument or a returned value: refused, with the rule that refuses it.
#[test]
fn a_managed_string_does_not_cross_a_function_boundary() {
    let _guard = lock();
    let options = options("concat_boundary", Optimization::None);

    let mut g = FnBuilder::new("g", &[("x", Type::Dynamic)], Type::None);
    g.ret(None);
    let mut f = FnBuilder::new("module", &[], Type::None);
    let a = f.cstr("a");
    let s = f.str_concat(&a, &a);
    f.call("g", &[&s], Type::None);
    f.ret(None);
    let CodegenError::Lowering(LoweringError::Unsupported { reason, .. }) = compile_slice(
        &module("concat_argument", vec![f.finish(), g.finish()]),
        &options,
    )
    .expect_err("a managed string is not an argument") else {
        panic!("the lowering must refuse a managed string as an argument");
    };
    assert!(
        reason.contains("does not cross a function boundary"),
        "{reason}"
    );

    let mut g = FnBuilder::new("g", &[], Type::Dynamic);
    let a = g.cstr("a");
    let s = g.str_concat(&a, &a);
    g.ret(Some(&s));
    let mut f = FnBuilder::new("module", &[], Type::None);
    f.ret(None);
    let error = compile_slice(
        &module("concat_returned", vec![f.finish(), g.finish()]),
        &options,
    )
    .expect_err("a managed string is not returned");
    let CodegenError::Lowering(LoweringError::Unsupported { reason, .. }) = error else {
        panic!("the lowering must refuse a managed string as a returned value: {error:?}");
    };
    assert!(
        reason.contains("does not cross a function boundary"),
        "{reason}"
    );
}

/// A `dyn.binop Add` on an operand that is not a string box is the dynamic
/// operation the lowering refused before: still refused, with its rule.
#[test]
fn a_dynamic_addition_that_is_not_a_concatenation_stays_refused() {
    let _guard = lock();
    let options = options("concat_other", Optimization::None);
    let mut f = FnBuilder::new("module", &[], Type::None);
    let one = f.cint(1);
    let boxed_one = f.boxed(&one, Type::Dynamic);
    let a = f.cstr("a");
    let boxed_a = f.boxed(&a, Type::Dynamic);
    let c = f.dyn_binop(OperatorCode::Add, &boxed_one, &boxed_a);
    f.print(&c);
    f.ret(None);
    let error = compile_slice(&module("concat_other", vec![f.finish()]), &options)
        .expect_err("the dynamic addition is refused");
    let CodegenError::Lowering(LoweringError::Unsupported { reason, .. }) = error else {
        panic!("the lowering must refuse the dynamic addition: {error:?}");
    };
    assert!(reason.contains("dynamic operations"), "{reason}");

    // Any other operator on two string boxes is refused the same way.
    let mut f = FnBuilder::new("module", &[], Type::None);
    let a = f.cstr("a");
    let b = f.cstr("b");
    let boxed_a = f.boxed(&a, Type::Dynamic);
    let boxed_b = f.boxed(&b, Type::Dynamic);
    let c = f.dyn_binop(OperatorCode::Sub, &boxed_a, &boxed_b);
    f.print(&c);
    f.ret(None);
    assert!(
        compile_slice(&module("concat_sub", vec![f.finish()]), &options).is_err(),
        "a subtraction of two strings is not a concatenation"
    );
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
    // The `define` line of the function, not a call of it in an earlier one;
    // the backend mangles the name (`@azro_fn_<n>_<module>_<n>_<name>`), so
    // the line is the one whose name ends in `_<name>(`.
    let suffix = format!("_{name}(");
    let start = text
        .lines()
        .position(|line| line.starts_with("define ") && line.contains(&suffix))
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
    for (tag, source, slots) in [
        ("concat_conditional_text", CONDITIONAL, 2),
        ("concat_loop_text", LOOP, 1),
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
            releasing_exits(text, slots) >= 1,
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
/// exactly `handles` handles before its `ret`, except the exit of the depth
/// check of the prologue, which precedes the slots and releases nothing; no
/// other block releases. The count of the exits that release.
fn releasing_exits(text: &str, handles: usize) -> usize {
    let mut releasing = 0;
    for (label, lines) in blocks(text) {
        let releases = count(&lines, &format!("call i32 @{}", abi::R19_RELEASE_HANDLE));
        let returns = lines.iter().filter(|line| line.starts_with("ret")).count();
        if returns == 0 {
            assert_eq!(
                releases, 0,
                "{label}: a block that does not exit releases nothing"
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
        assert_eq!(
            releases, handles,
            "{label}: the exit releases each handle exactly once: {text}"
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
/// back, and assigned first, at the top level and inside a function.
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
            "1\n1.5\n1\n1.5\n",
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

/// The same call inside a `mem explicit` function is refused by the lowering
/// (AZ-0145; the decision (226) of the Director: the call path of an
/// explicit program does no work of the collector): a function published as
/// `mem explicit` holds no managed instruction, and a call whose result is a
/// box is one (`explicit_refuses_managed_instruction.rs`). The translation
/// admits the program, since the callee holds a `box` alone, which is not a
/// managed instruction; the refusal names the rule.
#[test]
fn a_call_returning_a_union_inside_a_mem_explicit_function_is_refused_by_the_lowering() {
    let _guard = lock();
    let source = "fn f(n):\n    return 1 if n else 1.5\nfn g(n) mem explicit -> int:\n    d = f(n)\n    \
                  ? d\n    return 1\n? g(1)\n? g(0)\n";
    let options = source::options("union_call_explicit");
    let error = compile_source(source, "union_call_explicit", &options)
        .expect_err("the lowering refuses the call");
    assert!(
        error
            .to_string()
            .contains("a managed instruction inside a function published as `mem explicit`"),
        "{error}"
    );
    let _ = std::fs::remove_dir_all(&options.out_dir);
}
