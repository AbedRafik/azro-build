//! The lowering of the list forms with LLVM 23.1 (`llvm23-1`; AZ-0099,
//! slice 4b): the lowered text of the corpus case `lists` names R23 six
//! times (the lines 3, 11, 12 and three literals of the line 13: the
//! amendment A8 of the plan and the decision (185) of the Director), R25 five
//! times, R26 once and R24 once, and no concatenation of strings; every exit
//! of the module body releases the eleven handles of its six lists and its
//! five reads through R19 (the rule of the handle); a float index is checked
//! through R16 before R25; a list passed as an argument or returned is
//! refused at the boundary of function (C1 of VERIFY-41), on Typed IR built
//! with [`common::FnBuilder`]: the translation types a parameter without an
//! annotation as an `int`, so no program of the subset passes a list.

#![cfg(feature = "llvm23-1")]

mod common;

use std::sync::Mutex;

use azro_codegen::abi;
use azro_codegen::{
    CodegenError, CompileOptions, LoweringError, Optimization, compile_slice, compile_source,
};
use azro_ir::Type;
use common::source;
use common::{FnBuilder, module};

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

/// The lowered text of `lists` before the pipeline: the calls of R23 to R27
/// as the plan counts them, the declarations of the six services, no
/// concatenation, and eleven releases before each return of the body.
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
    // Six lists and five reads: eleven handle slots, each released by the
    // normal return and by the error return before their `ret`.
    every_exit_releases(&text, 11, 2);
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

/// The refusal of the lowering for a module where a value that may carry a
/// handle leaves its function: the reason names a list (the text of
/// `LIST_BOUNDARY`, a constant of the lowering).
fn list_boundary_refusal(ir: &azro_ir::Module, tag: &str, line: u32) -> &'static str {
    azro_ir::verify::verify_module(ir).expect("the module is valid Typed IR");
    let error =
        compile_slice(ir, &options(tag, line)).expect_err("a list does not leave its function");
    let CodegenError::Lowering(LoweringError::Unsupported { reason, .. }) = error else {
        panic!("{tag}: the lowering must refuse the list as an unsupported construct: {error:?}");
    };
    reason
}

/// A list does not cross a boundary of function (C1 of VERIFY-41): a list
/// passed as an argument and a list returned are refused with the reason of a
/// list, since the function releases the handle on each of its exits and the
/// receiver would hold a released handle. A read element, which may carry a
/// handle, is refused the same way.
#[test]
fn a_list_does_not_cross_a_function_boundary() {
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
        let reason =
            list_boundary_refusal(&module(tag, vec![f.finish(), g.finish()]), tag, line!());
        assert!(
            reason.contains("a list does not cross a function boundary"),
            "{tag}: {reason}"
        );
        assert!(reason.contains("releases its handle"), "{tag}: {reason}");
    }
    // A list returned.
    let mut g = FnBuilder::new("g", &[], Type::Dynamic);
    let one = g.cint(1);
    let boxed = g.boxed(&one, Type::Dynamic);
    let list = g.list_new(&[&boxed]);
    g.ret(Some(&list));
    let mut f = FnBuilder::new("module", &[], Type::None);
    let _read = f.call("g", &[], Type::Dynamic);
    f.ret(None);
    let reason = list_boundary_refusal(
        &module("list_returned", vec![f.finish(), g.finish()]),
        "list_returned",
        line!(),
    );
    assert!(
        reason.contains("a list does not cross a function boundary"),
        "{reason}"
    );
}
