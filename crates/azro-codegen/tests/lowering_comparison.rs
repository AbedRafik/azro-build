//! The lowering of the comparison of a built string with LLVM 23.1
//! (`llvm23-1`; AZ-0140, the slice (a)): where at least one operand of one of
//! the six comparisons is a box (`dynamic`), the lowering calls R22
//! `azro_str_cmp` on the addresses of the two boxes and applies the predicate
//! to the order with one `icmp` with 0; it compares no byte and no length
//! itself. Two `str` values, static strings, compare inline, with no
//! service (ABI 3.4): the byte lengths and `memcmp` on the shorter length.
//! The compiled programs run against the
//! runtime static library: the six operators answer as the interpreter does
//! on the two texts, for a built and a static string in both positions and
//! for two built strings, also when the test hook of the heap collects before
//! every allocation.
//!
//! The Typed IR is hand-built with [`common::FnBuilder`], in the shape the
//! native entry translates the comparison to: a `str` operand boxed to
//! `dynamic`, the result of a concatenation as it is, then `seq`, `sne`,
//! `slt`, `sle`, `sgt` or `sge` on the two boxes.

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
    native_at(ir, tag, Optimization::Default, env)
}

/// [`native`] at an optimisation level: without the pipeline the program is
/// the lowering itself, instruction for instruction.
fn native_at(
    ir: &Module,
    tag: &str,
    optimization: Optimization,
    env: &[(&str, &str)],
) -> std::process::Output {
    let options = options(tag, optimization);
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

/// The module function compares two static strings that cross a block edge,
/// each the box `AZVK_STR_STATIC` of a literal, with the six operators, each
/// result printed: the operands are phis, so nothing of the inline shape
/// folds before the pipeline, and the function is the export, which the
/// pipeline cannot drop.
fn comparisons_after_an_edge() -> Module {
    let mut f = FnBuilder::new("module", &[], Type::None);
    let a = f.cstr("ab");
    let b = f.cstr("abc");
    f.jump("next", &[&a, &b]);
    let next = f.block("next", &[("x", Type::Str), ("y", Type::Str)]);
    six_comparisons(&mut f, &next[0], &next[1]);
    f.ret(None);
    module("cmp_static", vec![f.finish()])
}

/// The text of the function `name` of an LLVM module, from its `define` to
/// its closing brace.
fn function<'a>(text: &'a str, name: &str) -> &'a str {
    let header = text
        .find(&format!(" @{name}("))
        .expect("the function is defined");
    let start = text[..header]
        .rfind("define ")
        .expect("the definition of the function");
    let end = text[start..]
        .find("\n}\n")
        .map_or(text.len(), |at| start + at + 2);
    &text[start..end]
}

/// Two static strings compare inline, with no service (ABI 3.4; AZ-0140,
/// decision (142)): no call of R17 and no call of R22, before and after the
/// pipeline. Before the pipeline the shape is one to one: each comparison
/// runs `memcmp` once, on the shorter length for `<`, `<=`, `>` and `>=` and
/// on the common length for `==` and `!=`, behind a branch on the equality of
/// the lengths; the byte lengths are compared, and each predicate applies to
/// the order with one `icmp` with 0. Under the pipeline LLVM folds and
/// expands what the operands let it; the text is printed for the record.
#[test]
fn two_static_strings_compare_inline_with_no_service() {
    let _guard = lock();
    let ir = comparisons_after_an_edge();
    for optimization in [Optimization::None, Optimization::Default] {
        let options = options("cmp_static_ir", optimization);
        let compiled = compile_slice(&ir, &options).expect("the module lowers");
        for text in [&compiled.ir_before, &compiled.ir_after] {
            assert!(
                !text.contains(abi::R17_STR_CMP_STATIC),
                "no call and no declaration of R17:\n{text}"
            );
            assert_eq!(count_text(text, r22_call().as_str()), 0, "{text}");
            let comparisons =
                count_text(text, "call i32 @memcmp(") + count_text(text, "call i32 @bcmp(");
            assert!(
                comparisons <= 6,
                "one byte comparison per comparison at most:\n{text}"
            );
        }
        // Before the pipeline the shape is one to one.
        let before = &compiled.ir_before;
        assert_eq!(
            count_text(before, "declare i32 @memcmp(ptr, ptr, i64)"),
            1,
            "{before}"
        );
        assert_eq!(count_text(before, "call i32 @memcmp("), 6, "{before}");
        // The lengths: compared for `==` and `!=`, ordered for the four rows.
        assert_eq!(count_text(before, " = icmp eq i64 "), 2, "{before}");
        assert_eq!(count_text(before, " = icmp slt i64 "), 5, "{before}");
        assert_eq!(count_text(before, " = icmp sgt i64 "), 5, "{before}");
        // The sign of `memcmp`: the order of the bytes where they differ.
        assert_eq!(count_text(before, " = icmp slt i32 "), 4, "{before}");
        assert_eq!(count_text(before, " = icmp sgt i32 "), 4, "{before}");
        assert_eq!(count_text(before, " = icmp eq i32 "), 1, "{before}");
        // The six prints test the status of R3 the same way.
        assert_eq!(count_text(before, " = icmp ne i32 "), 7, "{before}");
        // The shorter length, the order of the lengths and the order: five
        // `select` per row of order, printed with the type of its condition.
        assert_eq!(count_text(before, " = select i1 "), 20, "{before}");
        // `==` and `!=`: the branch and the `phi` of its two edges.
        assert_eq!(count_text(before, " = phi i1 "), 2, "{before}");
        // LLVM numbers the second name (`%str.len.eq1`): the label alone.
        assert_eq!(count_text(before, ", label %str.bytes."), 2, "{before}");
        // Each predicate of an order, once, on the order.
        for predicate in ["sle i64", "sge i64"] {
            assert_eq!(
                count_text(before, &format!(" = icmp {predicate} ")),
                1,
                "{before}"
            );
        }
        // The borrowed pairs come from the two boxes.
        assert_eq!(count_text(before, " = inttoptr i64 "), 12, "{before}");
        if matches!(optimization, Optimization::None) {
            println!(
                "two static strings compared inline, before the pipeline:\n{}",
                function(before, "azro_program_main")
            );
        } else {
            println!(
                "after the pipeline: {} call of memcmp or bcmp",
                count_text(&compiled.ir_after, "call i32 @memcmp(")
                    + count_text(&compiled.ir_after, "call i32 @bcmp(")
            );
        }
        let _ = std::fs::remove_dir_all(&options.out_dir);
    }
}

/// Two literals compare inline as well: the lengths and the order of the
/// lengths fold on the constants, and `memcmp` receives the two constants of
/// the module and the shorter length; the text is printed for the record.
#[test]
fn two_literals_compare_inline_through_memcmp() {
    let _guard = lock();
    let mut f = FnBuilder::new("module", &[], Type::None);
    let ab = f.cstr("ab");
    let abc = f.cstr("abc");
    six_comparisons(&mut f, &ab, &abc);
    f.ret(None);
    let ir = module("cmp_static_literals", vec![f.finish()]);
    let options = options("cmp_static_literals", Optimization::None);
    let compiled = compile_slice(&ir, &options).expect("the module lowers");
    let text = &compiled.ir_before;
    assert!(!text.contains(abi::R17_STR_CMP_STATIC), "{text}");
    assert_eq!(count_text(text, r22_call().as_str()), 0, "{text}");
    assert_eq!(
        count_text(
            text,
            "call i32 @memcmp(ptr @azro.str.1, ptr @azro.str.2, i64 2)"
        ),
        6,
        "one `memcmp` per comparison, on the shorter length:\n{text}"
    );
    println!(
        "two literals compared inline, before the pipeline:\n{}",
        function(text, "azro_program_main")
    );
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// The pair of VERIFY-31 (Q5): the left literal longer than the right one,
/// so that a mutant passing the left length as the third argument of
/// `memcmp` in the four order rows fails. `<`, `<=`, `>` and `>=` call
/// `memcmp` on the shorter length, whichever operand is the shorter one:
/// here `i64 2`, the length of the right literal. `==` and `!=` call it on
/// the left length, `i64 3`, inside the block that a branch on the equality
/// of the two lengths enters (decision (197) of the Director): where the
/// lengths are equal the left length is the common length, and on these two
/// constants the builder folds the equality to `false`, so the block is
/// dead for this pair.
#[test]
fn two_literals_compare_inline_through_memcmp_right_shorter() {
    fn memcmp(length: u8) -> String {
        format!("call i32 @memcmp(ptr @azro.str.1, ptr @azro.str.2, i64 {length})")
    }
    let _guard = lock();
    let mut f = FnBuilder::new("module", &[], Type::None);
    let abc = f.cstr("abc");
    let ab = f.cstr("ab");
    six_comparisons(&mut f, &abc, &ab);
    f.ret(None);
    let ir = module("cmp_static_literals_pair", vec![f.finish()]);
    let options = options("cmp_static_literals_pair", Optimization::None);
    let compiled = compile_slice(&ir, &options).expect("the module lowers");
    let text = &compiled.ir_before;
    // The four order rows: the shorter length, the one of the right literal.
    assert_eq!(count_text(text, &memcmp(2)), 4, "{text}");
    // The two equality rows: the left length, and no other call.
    assert_eq!(count_text(text, &memcmp(3)), 2, "{text}");
    assert_eq!(count_text(text, "call i32 @memcmp("), 6, "{text}");
    // The guard of the two calls on the left length: the branch on the
    // equality of the lengths, folded to `false` on the constants 3 and 2,
    // enters the block of the bytes. Checked structurally, whatever the
    // printer writes between the two: the block of each call on the left
    // length is the nearest label above it (a line at the first column; the
    // printer adds the comment `; preds = ...` after the colon), and a
    // branch of the module must have that block among its targets.
    let guard = "br i1 false, label %str.bytes.";
    assert_eq!(count_text(text, guard), 2, "{text}");
    fn label(line: &str) -> Option<&str> {
        let at_first_column = !line.starts_with([' ', '\t', ';']);
        (at_first_column && line.contains(':')).then(|| line.split(':').next().unwrap_or_default())
    }
    let lines: Vec<&str> = text.lines().collect();
    for index in 0..lines.len() {
        if !lines[index].contains(memcmp(3).as_str()) {
            continue;
        }
        let Some(name) = (0..index).rev().find_map(|i| label(lines[i])) else {
            panic!("the call on the left length is in no block:\n{text}");
        };
        let target = format!(", label %{name}");
        let followed = format!("{target},");
        let enters = |line: &&str| {
            let line = line.trim_start();
            line.starts_with("br i1 ")
                && (line.contains(followed.as_str()) || line.ends_with(target.as_str()))
        };
        assert!(
            lines.iter().any(enters),
            "the call on the left length sits in no block that a branch enters (block {name}):\n{text}"
        );
    }
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// The pairs of static strings the semantics test compares, each in both
/// orders: pairs that differ in their length (a prefix and its extension,
/// the empty string, an embedded zero byte), in their first byte (`Z` and
/// `a`; `0x7f` and `0x80`, whose order is that of unsigned bytes, which a
/// signed comparison of the bytes would invert; `z` and `é`), in a later
/// byte (with the same length and with different lengths), and pairs that
/// are equal (the empty string, a short one and a long one).
const PAIRS: &[(&str, &str)] = &[
    ("", ""),
    ("", "a"),
    ("a", "a"),
    ("abc", "abc"),
    ("ab", "abc"),
    ("a\u{0}", "a"),
    ("abc", "bbc"),
    ("Z", "a"),
    ("\u{7f}", "\u{80}"),
    ("z", "\u{e9}"),
    ("abc", "abd"),
    ("a\u{0}c", "a\u{0}d"),
    ("aaaa", "aaab"),
    ("abc", "abx"),
    ("ab\u{0}", "ab\u{1}"),
    ("alphabet", "alphabetic"),
    (
        "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
    ),
    (
        "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa",
        "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaab",
    ),
];

/// The order of two byte strings as R17 returns it (`order_of_bytes` of the
/// runtime): the lexicographic order of the bytes, a proper prefix less than
/// its extension.
fn r17_order(left: &str, right: &str) -> std::cmp::Ordering {
    left.as_bytes().cmp(right.as_bytes())
}

/// The answer of one of the six operators to the order of R17.
fn answer(op: BinaryOp, order: std::cmp::Ordering) -> bool {
    use std::cmp::Ordering::{Equal, Greater, Less};
    match op {
        BinaryOp::SEq => order == Equal,
        BinaryOp::SNe => order != Equal,
        BinaryOp::SLt => order == Less,
        BinaryOp::SLe => order != Greater,
        BinaryOp::SGt => order == Greater,
        BinaryOp::SGe => order != Less,
        _ => unreachable!("one of the six comparisons"),
    }
}

const OPERATORS: [BinaryOp; 6] = [
    BinaryOp::SEq,
    BinaryOp::SNe,
    BinaryOp::SLt,
    BinaryOp::SLe,
    BinaryOp::SGt,
    BinaryOp::SGe,
];

/// For each pair of [`PAIRS`], in both orders: the six comparisons of the
/// two literals (inline), the six comparisons of the first literal with the
/// second boxed to `dynamic`, which R22 answers with the order of R17, then
/// the six comparisons of the two after a block edge, where each is the box
/// `AZVK_STR_STATIC` the inline path reads.
fn comparisons_of_static_strings() -> Module {
    let mut f = FnBuilder::new("module", &[], Type::None);
    for (index, (left, right)) in PAIRS.iter().flat_map(|(a, b)| [(a, b), (b, a)]).enumerate() {
        let a = f.cstr(left);
        let b = f.cstr(right);
        six_comparisons(&mut f, &a, &b);
        let boxed_b = f.boxed(&b, Type::Dynamic);
        six_comparisons(&mut f, &a, &boxed_b);
        let edge = format!("edge{index}");
        f.jump(&edge, &[&a, &b]);
        let next = f.block(&edge, &[("x", Type::Str), ("y", Type::Str)]);
        six_comparisons(&mut f, &next[0], &next[1]);
    }
    f.ret(None);
    module("cmp_static_pairs", vec![f.finish()])
}

/// The output of [`comparisons_of_static_strings`] as R17 defines it: per
/// pair, in both orders, the answers of the six operators three times.
fn pairs_output() -> String {
    let mut expected = String::new();
    for (left, right) in PAIRS.iter().flat_map(|(a, b)| [(a, b), (b, a)]) {
        for _ in 0..3 {
            for op in OPERATORS {
                expected.push_str(if answer(op, r17_order(left, right)) {
                    "true\n"
                } else {
                    "false\n"
                });
            }
        }
    }
    expected
}

/// The six operators on two static strings answer exactly as R17 does on the
/// same pair: the program compares each pair of [`PAIRS`] in both orders
/// inline and, on the same pair, through R22 (whose contract is the order of
/// R17, and which the lowering calls for a built operand); the native output
/// is the order of R17, computed here on the bytes of each pair, for the six
/// operators.
#[test]
fn the_six_comparisons_of_two_static_strings_answer_as_r17() {
    let _guard = lock();
    let ir = comparisons_of_static_strings();
    let output = native(&ir, "cmp_static_pairs", &[]);
    assert_runs(&output, &pairs_output());
    // Without the pipeline nothing folds: the emitted instructions run.
    let output = native_at(&ir, "cmp_static_pairs_o0", Optimization::None, &[]);
    assert_runs(&output, &pairs_output());
}

/// A native program from source prints the six results of two static
/// strings: two literals, two bindings of literals, a prefix and its
/// extension, and the empty string with itself.
#[test]
fn the_six_comparisons_of_two_static_strings_print_natively_from_source() {
    let _guard = lock();
    let runtime = locate_runtime_staticlib().expect("the runtime static library");
    let source = "a = \"abc\"\nb = \"abd\"\n\
                  ? \"abc\" == \"abd\"\n? \"abc\" != \"abd\"\n? \"abc\" < \"abd\"\n? \"abc\" <= \"abd\"\n? \"abc\" > \"abd\"\n? \"abc\" >= \"abd\"\n\
                  ? a == b\n? a != b\n? a < b\n? a <= b\n? a > b\n? a >= b\n\
                  ? \"ab\" == \"abc\"\n? \"ab\" < \"abc\"\n? \"abc\" <= \"ab\"\n? \"\" < \"a\"\n? \"\" == \"\"\n";
    let options = source::options("cmp_static_source");
    let compiled = compile_source(source, "cmp_static_source", &options)
        .unwrap_or_else(|error| panic!("the source does not compile: {error}"));
    let program = options.out_dir.join("program");
    link_executable(&compiled.object_path, &runtime, &program)
        .unwrap_or_else(|error| panic!("the link failed: {error:?}"));
    let output = run_program(&program, PROGRAM_LIMIT_SECONDS).expect("the program runs");
    assert_runs(
        &output,
        "false\ntrue\ntrue\ntrue\nfalse\nfalse\n\
         false\ntrue\ntrue\ntrue\nfalse\nfalse\n\
         false\ntrue\nfalse\ntrue\ntrue\n",
    );
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// The program runs natively: the six operators answer as the interpreter
/// does, for a built and a static string in both positions and for two built
/// strings; with the test hook of the heap on, a collection precedes every
/// allocation and moves the strings, and the answers are the same, since R22
/// reads each managed operand through its handle at the call.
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
#[test]
fn a_built_string_compares_inside_a_condition_of_a_function() {
    let _guard = lock();
    let mut g = FnBuilder::new("g", &[], Type::None);
    let a = g.cstr("a");
    let b = g.cstr("b");
    let s = g.str_concat(&a, &b);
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
    f.call("g", &[], Type::None);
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
    // Three exits before the pipeline, each releasing the one handle, and
    // the release at its last use: the built string is dead after the
    // comparison, so its handle is released before the branch.
    assert_eq!(
        count_text(
            &compiled.ir_before,
            &format!("call i32 @{}", abi::R19_RELEASE_HANDLE)
        ),
        4,
        "{}",
        compiled.ir_before
    );
    let runtime = locate_runtime_staticlib().expect("the runtime static library");
    let program = options.out_dir.join("program");
    link_executable(&compiled.object_path, &runtime, &program).expect("the link");
    let output = run_program(&program, PROGRAM_LIMIT_SECONDS).expect("the program runs");
    assert_runs(&output, "yes\n");
    let _ = std::fs::remove_dir_all(&options.out_dir);
}

/// A built string that crosses a block edge compares natively (AZ-0140): a
/// conditional expression that chooses one, an `if` that assigns one in each
/// arm and a loop that carries one; the translation marks the parameter of
/// the block, the verifier admits the rows because every edge passes a string
/// box, and the answers are those of R17.
#[test]
fn a_built_string_across_a_block_edge_compiles_from_source_and_runs_natively() {
    let _guard = lock();
    let runtime = locate_runtime_staticlib().expect("the runtime static library");
    let source = "s = \"a\" + \"b\"\nt = \"a\" + \"bc\"\n\
                  d = s if 1 else t\n? d == \"ab\"\n? d == \"abc\"\n\
                  if 1:\n    e = s\nelse:\n    e = \"xyz\"\n? e == \"ab\"\n? e < \"b\"\n\
                  n = 0\nwhile n < 2:\n    s = s + \"c\"\n    n = n + 1\n\
                  ? s == \"abcc\"\n? s < \"abcc\"\n? s > \"ab\"\n";
    let options = source::options("cmp_source_edge");
    let compiled = compile_source(source, "cmp_source_edge", &options)
        .unwrap_or_else(|error| panic!("the source does not compile: {error}"));
    let program = options.out_dir.join("program");
    link_executable(&compiled.object_path, &runtime, &program)
        .unwrap_or_else(|error| panic!("the link failed: {error:?}"));
    let output = run_program(&program, PROGRAM_LIMIT_SECONDS).expect("the program runs");
    assert_runs(&output, "true\nfalse\ntrue\ntrue\ntrue\nfalse\ntrue\n");
    // Printed for the record: the CI runs the feature tests with `--nocapture`.
    println!(
        "the program across a block edge printed:\n{}",
        stdout_of(&output)
    );
    let _ = std::fs::remove_dir_all(&options.out_dir);
}
