//! The lowered text of the temporaries of the module body (AZ-0184): a value
//! no name ever holds, a list literal printed at once, is released through
//! R19 at the end of the statement that read it, and its slot takes the
//! handle that names none; the error return releases every slot and a return
//! the handles still live, nothing of it. A value a name reads again keeps
//! its slot to the exit, a temporary of a loop is left to the loop rule and a
//! scalar opens no slot. Before, the handle of each temporary stayed in the
//! slot of its maker to the exit of the module body, which released it twice
//! over its two exits.
#![cfg(feature = "llvm23-1")]

mod common;

use std::sync::Mutex;

use azro_codegen::abi::{self, PROGRAM_ENTRY, R19_RELEASE_HANDLE};
use azro_codegen::compile_source;
use common::source;

static LLVM: Mutex<()> = Mutex::new(());

fn lock() -> std::sync::MutexGuard<'static, ()> {
    LLVM.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// The blocks of a lowered function, each with its label and its lines. LLVM
/// omits the label of the entry block of a function, whose lines go to the
/// bucket the `define` line opens.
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

/// The exits of the module body `body`: each block that returns, with the
/// calls of R19 it holds and the number of them that empty a slot.
fn exits(body: &str) -> Vec<(String, usize, usize)> {
    blocks(body)
        .into_iter()
        .filter(|(_, lines)| lines.iter().any(|line| line.starts_with("ret")))
        .map(|(label, lines)| {
            let releases = lines
                .iter()
                .filter(|line| line.contains(&format!("@{R19_RELEASE_HANDLE}")))
                .count();
            let emptied = releases_followed_by_their_store(&lines, "");
            (label, releases, emptied)
        })
        .collect()
}

/// Two lists printed at once are released at the end of the statement that
/// printed each of them: two blocks hold one release followed by the store of
/// no handle into the slot of a list, the error return releases the two
/// slots and the return nothing. Before, no block released before a store
/// and each exit released the two handles.
#[test]
fn a_temporary_is_released_at_the_end_of_its_statement_and_by_no_return() {
    let _guard = lock();
    let body = body_of(&lowered(
        "? [1, 2]\n? [3, 4]\n",
        "temporary_release_two_lists",
    ));
    let mut followed = Vec::new();
    for (label, lines) in blocks(&body) {
        let pairs = releases_followed_by_their_store(&lines, "list.handle.");
        assert!(pairs <= 1, "{label}: one temporary per statement:\n{body}");
        if pairs == 1 {
            followed.push(label);
        }
    }
    assert_eq!(
        followed.len(),
        2,
        "each list is released at the end of its statement:\n{body}"
    );
    let exits = exits(&body);
    assert_eq!(exits.len(), 2, "the return and the error return:\n{body}");
    for (label, releases, emptied) in exits {
        let live = releases - emptied;
        if label == "b_err:" {
            assert_eq!((live, emptied), (2, 0), "the error return:\n{body}");
        } else {
            assert_eq!(live, 0, "{label}: the return releases nothing:\n{body}");
        }
    }
}

/// A value a name reads again keeps its slot: the list bound by the module
/// body and printed twice is released by the return and by the error return,
/// and no block releases before a store.
#[test]
fn a_value_a_name_reads_again_keeps_its_slot_to_the_return() {
    let _guard = lock();
    let body = body_of(&lowered("xs = [1]\n? xs\n? xs\n", "temporary_release_kept"));
    for (label, lines) in blocks(&body) {
        assert_eq!(
            releases_followed_by_their_store(&lines, "list.handle."),
            0,
            "{label}: no release before a store:\n{body}"
        );
    }
    let exits = exits(&body);
    assert_eq!(exits.len(), 2, "the return and the error return:\n{body}");
    for (label, releases, _) in exits {
        assert_eq!(releases, 1, "{label}: each exit releases the list:\n{body}");
    }
}

/// A temporary inside a loop is left to the loop rule (AZ-0154): the list of
/// the body is released before the store of its next execution, never with
/// the store of no handle, and the return and the error return release its
/// slot.
#[test]
fn a_temporary_inside_a_loop_is_left_to_the_loop_rule() {
    let _guard = lock();
    let body = body_of(&lowered(
        "let i = 0\nwhile i < 3\n    ? [i]\n    i = i + 1\n",
        "temporary_release_loop",
    ));
    assert_eq!(
        blocks(&body)
            .iter()
            .map(|(_, lines)| releases_followed_by_their_store(lines, "list.handle."))
            .sum::<usize>(),
        0,
        "no release at the end of a statement:\n{body}"
    );
    for (label, releases, _) in exits(&body) {
        assert_eq!(
            releases, 1,
            "{label}: the list of the body, on each exit:\n{body}"
        );
    }
}

/// A scalar carries no handle: its store opens no slot and the module body
/// names no release anywhere.
#[test]
fn a_scalar_names_no_slot_and_no_release() {
    let _guard = lock();
    let body = body_of(&lowered("x = 1\n? x\n", "temporary_release_scalar"));
    assert!(!body.contains(R19_RELEASE_HANDLE), "{body}");
    let _ = abi::PROGRAM_ENTRY;
}
