//! A generated program survives a collection: the program beside this test
//! (`heap_collection_survival.az`) builds many lists and strings in a loop,
//! keeps every seventh as a live sample and reads every sample back into one
//! checksum line. The executable runs under the smallest heap the contract
//! of `AZRO_HEAP_BYTES` allows, so the collector reclaims the garbage of the
//! loop while the samples are live; the runtime reports the number of
//! collections when `AZRO_HEAP_REPORT_COLLECTIONS` is set (R66). The test
//! asserts the checksum, computed here from the rule of the program, and that
//! at least one collection happened. With the feature `llvm23-1` alone.

use std::path::PathBuf;
#[cfg(feature = "llvm23-1")]
use std::{path::Path, process::Command};

fn program() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("tests/heap_collection_survival.az")
}

/// The checksum of the rule of the program: for every `i` below 3000 that is
/// a multiple of 7, the sample `[i, str(i), [2i, i + 1], str(i) + "-" +
/// str(3i)]` adds `1 + 2` (the two equalities hold) and `2i + (i + 1) + i`.
fn checksum() -> (u64, u64) {
    let (mut total, mut samples) = (0u64, 0u64);
    for i in (0..3000u64).step_by(7) {
        total += 3 + 2 * i + (i + 1) + i;
        samples += 1;
    }
    (total, samples)
}

/// The program built and run with `heap` and the report of the collections:
/// its status, its output and its error. Each run builds in a folder of its
/// own: the tests of this file run in parallel, and a run removes its folder
/// when it ends.
#[cfg(feature = "llvm23-1")]
fn run(heap: &str) -> (Option<i32>, String, String) {
    static RUNS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
    let run = RUNS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "azroc-heap-collection-{run}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("the temporary folder");
    let source = std::fs::read_to_string(program()).expect("the program");
    let executable = azro_cli::native::build(
        Path::new("heap_collection_survival.az"),
        &source,
        Some(&dir.join("program")),
    )
    .expect("the build");
    let outcome = Command::new(&executable)
        .env("AZRO_HEAP_BYTES", heap)
        .env("AZRO_HEAP_REPORT_COLLECTIONS", "1")
        .output()
        .expect("the executable runs");
    let _ = std::fs::remove_dir_all(&dir);
    (
        outcome.status.code(),
        String::from_utf8_lossy(&outcome.stdout).replace('\r', ""),
        String::from_utf8_lossy(&outcome.stderr).replace('\r', ""),
    )
}

/// The lines `collections: N` of a report: the count of each.
fn collections_of(stdout: &str) -> Vec<u64> {
    stdout
        .lines()
        .filter_map(|line| line.strip_prefix("collections: "))
        .map(|count| count.parse().expect("the count is a number"))
        .collect()
}

#[cfg(feature = "llvm23-1")]
#[test]
fn the_samples_survive_the_collections_of_the_smallest_heap() {
    let (total, samples) = checksum();
    let (status, stdout, stderr) = run("304k");
    assert_eq!(status, Some(0), "{stdout}{stderr}");
    assert!(stderr.is_empty(), "no error: {stderr}");
    let mut lines = stdout.lines();
    assert_eq!(
        lines.next(),
        Some(format!("checksum {total} samples {samples}").as_str()),
        "the checksum of the program: {stdout}"
    );
    let counts = collections_of(&stdout);
    assert_eq!(counts.len(), 1, "one report of the collections: {stdout}");
    assert!(
        counts[0] >= 1,
        "the loop allocates past the smallest heap, so the collector ran: {stdout}"
    );
    assert_eq!(
        lines.count(),
        1,
        "the report alone follows the checksum: {stdout}"
    );
}

/// The same program under a heap the loop never fills: no collection, and
/// the report says so. The count of the smallest heap is the collector's.
#[cfg(feature = "llvm23-1")]
#[test]
fn a_heap_the_loop_never_fills_reports_no_collection() {
    let (total, samples) = checksum();
    let (status, stdout, stderr) = run("64m");
    assert_eq!(status, Some(0), "{stdout}{stderr}");
    assert!(stderr.is_empty(), "{stderr}");
    assert!(
        stdout.starts_with(&format!("checksum {total} samples {samples}\n")),
        "{stdout}"
    );
    assert_eq!(collections_of(&stdout), [0], "{stdout}");
}

/// Without LLVM nothing builds: the refusal of the build names the feature,
/// the checksum the test expects is the one of the rule of the program, and
/// the report is read by its line.
#[cfg(not(feature = "llvm23-1"))]
mod without_llvm {
    use super::*;

    #[test]
    fn nothing_builds_without_llvm_support_and_the_checksum_is_the_rule() {
        let source = std::fs::read_to_string(program()).expect("the program");
        let failure = azro_cli::native::build(
            std::path::Path::new("heap_collection_survival.az"),
            &source,
            None,
        )
        .expect_err("the build is refused");
        assert!(
            failure
                .what
                .contains(azro_cli::native::LLVM_NOT_COMPILED_IN),
            "{}",
            failure.what
        );
        assert_eq!(checksum(), (2_572_284, 429));
        assert_eq!(collections_of("checksum 1\ncollections: 3\n"), [3]);
    }
}
