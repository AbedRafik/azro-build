//! The lowering of the comparison of a built string with LLVM 23.1
//! (`llvm23-1`; AZ-0140, the slice (a)): where at least one operand of one of
//! the six comparisons is a built string, the lowering calls R22
//! `azro_str_cmp` on the addresses of the two boxes and applies the predicate
//! to the order with one `icmp` with 0; it compares no byte and no length
//! itself. Two static strings keep the call of R17 `azro_str_cmp_static`, as
//! before.
//!
//! The lowering of a built operand waits for one row of the Typed IR verifier:
//! `seq` to `sge` admit two `str` operands (`azro-ir/src/verify.rs`), not the
//! two boxes the comparison needs, so the translation still refuses the
//! comparison of a built string by name and the lowering entry refuses the
//! Typed IR built here for it. The tests of that path are kept in this file
//! under `#[ignore]`, with the cause: they run, and the native programs print
//! the six results, once that row admits a box on either operand (the
//! attribute is then removed). The test that binds the refusal of today is
//! [`the_verifier_refuses_the_rows_on_two_boxes_today`].
//!
//! The Typed IR is hand-built with [`common::FnBuilder`], in the shape the
//! translation gives the comparison once the row is widened: a `str` operand
//! boxed to `dynamic`, the result of a concatenation as it is, then `seq`,
//! `sne`, `slt`, `sle`, `sgt` or `sge` on the two boxes.

#![cfg(feature = "llvm23-1")]

mod common;

use std::sync::Mutex;

use azro_codegen::abi;
use azro_codegen::compile_source;
use azro_codegen::link::{link_executable, locate_runtime_staticlib};
use azro_codegen::{CompileOptions, Optimization, compile_slice};
use azro_ir::{BinaryOp, Module, Type, ValueId};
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
        out_dir: std::env::temp_dir().join(format!("azro-cmp-{tag}-{}", std::process::id())),
        stem: tag.to_owned(),
        target_triple: None,
    }
}

fn count_text(text: &str, needle: &str) -> usize {
    text.lines().filter(|line| line.contains(needle)).count()
}

/// The text of a call of R22: the parenthesis keeps the calls of R17
/// (`azro_str_cmp_static`) apart.
fn r22_call() -> String {
    format!("call i64 @{}(", abi::R22_STR_CMP)
}

/// The six comparisons of `lhs` with `rhs`, each printed: `==`, `!=`, `<`,
/// `<=`, `>` and `>=`.
fn six_comparisons(f: &mut FnBuilder, lhs: &ValueId, rhs: &ValueId) {
    for op in [
        BinaryOp::SEq,
        BinaryOp::SNe,
        BinaryOp::SLt,
        BinaryOp::SLe,
        BinaryOp::SGt,
        BinaryOp::SGe,
    ] {
        let result = f.binary(op, lhs, rhs);
        f.print_bool(&result);
    }
}

/// `s = "a" + "b"` (built, `ab`), `t = s + "c"` (built, `abc`), then the
/// six comparisons of `s` with the static `abc`, of the static `abc` with
/// `s`, of `t` with `s` and of `s` with `s`.
fn comparisons_of_built_strings() -> Module {
    let mut f = FnBuilder::new("module", &[], Type::None);
    let a = f.cstr("a");
    let b = f.cstr("b");
    let s = f.str_concat(&a, &b);
    let c = f.cstr("c");
    let boxed_c = f.boxed(&c, Type::Dynamic);
    let t = f.str_add(&s, &boxed_c);
    let abc = f.cstr("abc");
    let boxed_abc = f.boxed(&abc, Type::Dynamic);
    six_comparisons(&mut f, &s, &boxed_abc);
    six_comparisons(&mut f, &boxed_abc, &s);
    six_comparisons(&mut f, &t, &s);
    six_comparisons(&mut f, &s, &s);
    f.ret(None);
    module("cmp_built", vec![f.finish()])
}

/// The output of [`comparisons_of_built_strings`]: the comparisons of the
/// interpreter on the texts `ab` and `abc`, in both orders, `abc` and `ab`,
/// and `ab` with itself.
const BUILT_OUTPUT: &str = "false\ntrue\ntrue\ntrue\nfalse\nfalse\n\
                            false\ntrue\nfalse\nfalse\ntrue\ntrue\n\
                            false\ntrue\nfalse\nfalse\ntrue\ntrue\n\
                            true\nfalse\nfalse\ntrue\nfalse\ntrue\n";

fn native(ir: &Module, tag: &str, env: &[(&str, &str)]) -> std::process::Output {
    let options = options(tag, Optimization::Default);
    let compiled = compile_slice(ir, &options)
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

fn stdout_of(output: &std::process::Output) -> String {
    String::from_utf8_lossy(&output.stdout).replace('\r', "")
}

fn assert_runs(output: &std::process::Output, expected: &str) {
    assert_eq!(
        stdout_of(output),
        expected,
        "stderr: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(output.status.code(), Some(0));
    assert!(
        output.stderr.is_empty(),
        "the error stream of a program that ends: {}",
        String::from_utf8_lossy(&output.stderr)
    );
}

/// A comparison with a built operand names R22, calls it once per comparison
/// with the addresses of two boxes stored in slots, never calls R17, and
/// applies each predicate to the order with one `icmp` with 0: no byte and no
/// length of a managed string is read by the generated code.
#[ignore = "the Typed IR verifier admits seq to sge on two str alone: the row must admit a box on either operand before this lowering runs (AZ-0140)"]
#[test]
fn a_comparison_with_a_built_operand_calls_r22_on_two_boxes_and_never_r17() {
    let _guard = lock();
    let ir = comparisons_of_built_strings();
    for optimization in [Optimization::None, Optimization::Default] {
        let options = options("cmp_built_ir", optimization);
        let compiled = compile_slice(&ir, &options).expect("the module lowers");
        for text in [&compiled.ir_before, &compiled.ir_after] {
            assert!(text.contains(abi::R22_DECLARE), "{text}");
            assert_eq!(
                count_text(text, r22_call().as_str()),
                24,
                "one call of R22 per comparison, before and after the pipeline\n{text}"
            );
            assert_eq!(
                count_text(text, &format!("call i64 @{}", abi::R17_STR_CMP_STATIC)),
                0,
                "two static strings alone call R17\n{text}"
            );
        }
        // Before the pipeline the shape is one to one: each comparison is a
        // call of R22 on two `alloca`s of the box and one `icmp` of the
        // returned order (an `i64`) with 0; the generated code builds no
        // address from an integer, which only the borrowed pair of R17 does.
        let before = &compiled.ir_before;
        let predicates = before
            .lines()
            .filter(|line| {
                line.contains(" icmp ")
                    && line.contains(" i64 ")
                    && line.trim_end().ends_with(", 0")
            })
            .count();
        assert_eq!(predicates, 24, "{before}");
        assert_eq!(count_text(before, "inttoptr"), 0, "{before}");
        // Each call receives the addresses of two slots of the box, one per
        // operand, as R18 receives its operands.
        let calls: Vec<&str> = before
            .lines()
            .filter(|line| line.contains(r22_call().as_str()))
            .collect();
        assert_eq!(calls.len(), 24, "{before}");
        assert!(
            calls
                .iter()
                .all(|line| line.contains("ptr %cmp.a.") && line.contains("ptr %cmp.b.")),
            "{before}"
        );
        let _ = std::fs::remove_dir_all(&options.out_dir);
    }
}

/// Two static strings keep exactly the lowering they had: one call of R17 on
/// the borrowed pairs and no call of R22.
#[test]
fn two_static_strings_keep_the_call_of_r17() {
    let _guard = lock();
    let mut f = FnBuilder::new("module", &[], Type::None);
    let ab = f.cstr("ab");
    let abc = f.cstr("abc");
    six_comparisons(&mut f, &ab, &abc);
    f.ret(None);
    let ir = module("cmp_static", vec![f.finish()]);
    let options = options("cmp_static", Optimization::None);
    let compiled = compile_slice(&ir, &options).expect("the module lowers");
    let text = &compiled.ir_before;
    assert_eq!(
        count_text(text, &format!("call i64 @{}", abi::R17_STR_CMP_STATIC)),
        6,
        "{text}"
    );
    assert_eq!(count_text(text, r22_call().as_str()), 0, "{text}");
    let predicates = text
        .lines()
        .filter(|line| {
            line.contains(" icmp ") && line.contains(" i64 ") && line.trim_end().ends_with(", 0")
        })
        .count();
    assert_eq!(predicates, 6, "{text}");
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// The program runs natively: the six operators answer as the interpreter
/// does, for a built and a static string in both positions and for two built
/// strings; with the test hook of the heap on, a collection precedes every
/// allocation and moves the strings, and the answers are the same, since R22
/// reads each managed operand through its handle at the call.
#[ignore = "the Typed IR verifier admits seq to sge on two str alone: the row must admit a box on either operand before this lowering runs (AZ-0140)"]
#[test]
fn the_comparison_of_built_strings_runs_natively() {
    let _guard = lock();
    let ir = comparisons_of_built_strings();
    let output = native(&ir, "cmp_built", &[]);
    assert_runs(&output, BUILT_OUTPUT);
    let output = native(
        &ir,
        "cmp_built_gc",
        &[("AZRO_HEAP_COLLECT_BEFORE_ALLOC", "1")],
    );
    assert_runs(&output, BUILT_OUTPUT);
}

/// The principal outcome from source: a program that builds two strings and
/// compares them with each of the six operators compiles through the native
/// entry, runs natively and prints the comparisons of the interpreter; a
/// built string compares with a literal in either position, and with itself.
#[ignore = "the Typed IR verifier admits seq to sge on two str alone: the row must admit a box on either operand before this lowering runs (AZ-0140)"]
#[test]
fn the_comparison_of_built_strings_compiles_from_source_and_runs_natively() {
    let _guard = lock();
    let runtime = locate_runtime_staticlib().expect("the runtime static library");
    let source = "s = \"a\" + \"b\"\nt = \"a\" + \"bc\"\n\
                  ? s == \"abc\"\n? s != \"abc\"\n? s < \"abc\"\n? s <= \"ab\"\n? s > \"ab\"\n? s >= \"abc\"\n\
                  ? \"abc\" == t\n? \"abc\" != t\n? \"abc\" < t\n? \"abc\" <= t\n? \"abc\" > t\n? \"abc\" >= t\n\
                  ? s == t\n? t == s\n? t == \"abc\"\n? s < t\n? s == s\n? s != s\n";
    let options = source::options("cmp_source");
    let compiled = compile_source(source, "cmp_source", &options)
        .unwrap_or_else(|error| panic!("the source does not compile: {error}"));
    let program = options.out_dir.join("program");
    link_executable(&compiled.object_path, &runtime, &program)
        .unwrap_or_else(|error| panic!("the link failed: {error:?}"));
    let output = run_program(&program, PROGRAM_LIMIT_SECONDS).expect("the program runs");
    assert_runs(
        &output,
        "false\ntrue\ntrue\ntrue\nfalse\nfalse\n\
         true\nfalse\nfalse\ntrue\nfalse\ntrue\n\
         false\nfalse\ntrue\ntrue\ntrue\nfalse\n",
    );
    let output = run_program_with_env(
        &program,
        PROGRAM_LIMIT_SECONDS,
        &[("AZRO_HEAP_COLLECT_BEFORE_ALLOC", "1")],
    )
    .expect("the program runs");
    assert_runs(
        &output,
        "false\ntrue\ntrue\ntrue\nfalse\nfalse\n\
         true\nfalse\nfalse\ntrue\nfalse\ntrue\n\
         false\nfalse\ntrue\ntrue\ntrue\nfalse\n",
    );
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// A comparison of a built string is a `bool` like any comparison: inside a
/// function it is the condition of a branch, and the function's exits (the
/// two branches and the error edge) release the handle it registered.
#[ignore = "the Typed IR verifier admits seq to sge on two str alone: the row must admit a box on either operand before this lowering runs (AZ-0140)"]
#[test]
fn a_built_string_compares_inside_a_condition_of_a_function() {
    let _guard = lock();
    let mut g = FnBuilder::new("g", &[("x", Type::Dynamic)], Type::None);
    let b = g.cstr("b");
    let boxed_b = g.boxed(&b, Type::Dynamic);
    let s = g.str_add(&ValueId::new("x".to_owned()), &boxed_b);
    let ab = g.cstr("ab");
    let boxed_ab = g.boxed(&ab, Type::Dynamic);
    let equal = g.binary(BinaryOp::SEq, &s, &boxed_ab);
    g.br(&equal, ("then", &[]), ("else", &[]));
    g.block("then", &[]);
    let yes = g.cstr("yes");
    g.print_str(&yes);
    g.ret(None);
    g.block("else", &[]);
    let no = g.cstr("no");
    g.print_str(&no);
    g.ret(None);
    let g = g.finish();
    let mut f = FnBuilder::new("module", &[], Type::None);
    let a = f.cstr("a");
    let boxed_a = f.boxed(&a, Type::Dynamic);
    f.call("g", &[&boxed_a], Type::None);
    let c = f.cstr("c");
    let boxed_c = f.boxed(&c, Type::Dynamic);
    f.call("g", &[&boxed_c], Type::None);
    f.ret(None);
    let ir = module("cmp_function", vec![f.finish(), g]);
    let options = options("cmp_function", Optimization::None);
    let compiled = compile_slice(&ir, &options).expect("the module lowers");
    assert_eq!(
        count_text(&compiled.ir_before, r22_call().as_str()),
        1,
        "{}",
        compiled.ir_before
    );
    // Three exits before the pipeline, each releasing the one handle.
    assert_eq!(
        count_text(
            &compiled.ir_before,
            &format!("call i32 @{}", abi::R19_RELEASE_HANDLE)
        ),
        3,
        "{}",
        compiled.ir_before
    );
    let runtime = locate_runtime_staticlib().expect("the runtime static library");
    let program = options.out_dir.join("program");
    link_executable(&compiled.object_path, &runtime, &program).expect("the link");
    let output = run_program(&program, PROGRAM_LIMIT_SECONDS).expect("the program runs");
    assert_runs(&output, "yes\nno\n");
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// The refusal of today, bound to its message: the Typed IR verifier refuses
/// the six rows on two boxes (`seq needs str`), so the lowering entry refuses
/// the module before anything is lowered. This test is removed with the
/// widening of the row, when the four ignored tests above run.
#[test]
fn the_verifier_refuses_the_rows_on_two_boxes_today() {
    let _guard = lock();
    let options = options("cmp_refused", Optimization::None);
    let error = compile_slice(&comparisons_of_built_strings(), &options)
        .expect_err("the verifier refuses the rows on two boxes today");
    let azro_codegen::CodegenError::Lowering(azro_codegen::LoweringError::TypedIr(report)) = &error
    else {
        panic!("the refusal must come from the Typed IR verifier: {error:?}");
    };
    assert!(
        report.contains("seq needs str for operand 1 and got dynamic"),
        "{report}"
    );
    assert_eq!(
        std::fs::read_dir(&options.out_dir)
            .map(|entries| entries.count())
            .unwrap_or(0),
        0,
        "a refused module leaves nothing behind"
    );
}
