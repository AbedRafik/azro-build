//! The proof of the dynamic fallback: `examples/proof/dynamic_fallback.az`
//! runs every family of the fallback in one program — the concatenation of
//! a string with an unproved box, the arithmetic and `in` through the
//! service R12, a method call on a receiver the compiler states to hold a
//! list, the string services on a value of two kinds, the unary operators,
//! the truth value of a box, a local merged from arms of different
//! scalar kinds, a method of a string on a receiver the compiler does not
//! prove a string, the contract of a function annotated `-> int`, and a
//! condition on a value of a union type — each in its own function, with a
//! checksum the program computes itself. The file carries its expected
//! output as a comment at its top; the test builds it with `azroc build`,
//! runs the executable and compares the output with the comment, line by
//! line. With the feature `llvm23-1` the program runs; without it nothing
//! runs.
#![cfg(feature = "llvm23-1")]

use std::path::PathBuf;
use std::process::Command;
use std::{fs, path};

/// The program of the proof, in the repository.
const PROGRAM: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../examples/proof/dynamic_fallback.az"
);

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).replace('\r', "")
}

/// The expected output: the lines the comment at the top of the program
/// writes after `# Expected output:`, each without its `# ` prefix, up to
/// the first line that is not one of them.
fn expected_output(source: &str) -> Vec<String> {
    source
        .lines()
        .skip_while(|line| line.trim() != "# Expected output:")
        .skip(1)
        .map_while(|line| line.strip_prefix("# "))
        .map(str::to_owned)
        .collect()
}

/// The executable the build wrote: its output stream, its error stream and
/// its status.
fn run(program: &path::Path) -> (String, String, Option<i32>) {
    let outcome = Command::new(program).output().expect("the executable runs");
    (
        text(&outcome.stdout),
        text(&outcome.stderr),
        outcome.status.code(),
    )
}

/// `azroc build` of the program succeeds, and the executable prints exactly
/// the lines of its comment, with the status 0 and an empty error stream.
#[test]
fn the_proof_program_prints_its_expected_output() {
    let dir: PathBuf = std::env::temp_dir().join("azroc-proof-dynamic-fallback");
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("the temporary folder is created");
    let program = dir.join("program");
    let source = fs::read_to_string(PROGRAM).expect("the program of the proof is read");
    let expected = expected_output(&source);
    assert!(
        !expected.is_empty(),
        "the program states its expected output"
    );

    let built = Command::new(env!("CARGO_BIN_EXE_azroc"))
        .args(["build", PROGRAM, "-o"])
        .arg(&program)
        .output()
        .expect("`azroc` runs");
    let (stdout, stderr) = (text(&built.stdout), text(&built.stderr));
    assert!(
        built.status.success(),
        "`azroc build` exits 0:\n{stdout}{stderr}"
    );
    let (out, err, status) = run(&program);
    let _ = fs::remove_dir_all(&dir);
    assert_eq!(status, Some(0), "{out}{err}");
    assert!(err.is_empty(), "{err}");
    assert_eq!(
        out.lines().collect::<Vec<_>>().join("\n"),
        expected.join("\n"),
        "the output of the program differs from its comment"
    );
}
