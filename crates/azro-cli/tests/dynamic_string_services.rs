//! The string services on a value the analysis does not prove a string, through
//! `azroc` (AZ-0359; the decision (B-78)): `check` admits `len`, the index, the
//! repetition and the six comparisons on a value a path gives a string and
//! another path another kind, in both builds; under LLVM 23.1 the programs run:
//! the string arm answers the string service, the other arm the rule of a list,
//! a comparison with another kind ends the program with the text of the retired
//! interpreter. Every test runs the binary; each program has its own file.

use std::fs;
use std::path::PathBuf;
use std::process::Command;

/// Runs `azroc` with `args`: whether it succeeded, its output, its error.
fn azroc(args: &[&str]) -> (bool, String, String) {
    let output = Command::new(env!("CARGO_BIN_EXE_azroc"))
        .args(args)
        .output()
        .expect("`azroc` runs");
    (
        output.status.success(),
        String::from_utf8_lossy(&output.stdout).into_owned(),
        String::from_utf8_lossy(&output.stderr).into_owned(),
    )
}

/// `source` written as `name.az` in a temporary folder; its path.
fn program(name: &str, source: &str) -> String {
    let dir: PathBuf = std::env::temp_dir().join(format!("azroc-dynamic-string-services-{name}"));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("the temporary folder is created");
    let path = dir.join(format!("{name}.az"));
    fs::write(&path, source).expect("the file is written");
    path.to_str().expect("a UTF-8 path").to_owned()
}

/// `check` admits `source`; under LLVM 23.1 `run` prints `expected` on the
/// stream `stderr` names, with the status `status`.
fn admitted(name: &str, source: &str, expected: &str, stderr: bool, status: i32) {
    let path = program(name, source);
    let (ok, stdout, stderr_text) = azroc(&["check", &path]);
    assert!(ok, "{stdout}{stderr_text}");
    assert_eq!(stdout, format!("OK {path}\n"));
    #[cfg(not(feature = "llvm23-1"))]
    let _ = (expected, stderr, status);
    #[cfg(feature = "llvm23-1")]
    {
        let output = Command::new(env!("CARGO_BIN_EXE_azroc"))
            .arg("run")
            .arg(&path)
            .output()
            .expect("`azroc` runs");
        let out = String::from_utf8_lossy(&output.stdout).replace('\r', "");
        let err = String::from_utf8_lossy(&output.stderr).replace('\r', "");
        assert_eq!(output.status.code(), Some(status), "{source}: {out}{err}");
        if stderr {
            assert_eq!(err, expected, "{source}");
        } else {
            assert_eq!(out, expected, "{source}");
        }
    }
}

/// `len` and the index on a value a path gives a string and another path a
/// list: the string arm answers the string service, the other arm the list.
#[test]
fn len_and_index_of_a_mixed_value_run() {
    admitted(
        "len_list",
        "x = \"ab\"\nif 1\n    x = [1, 2]\nprint(len(x))\n",
        "2\n",
        false,
        0,
    );
    admitted(
        "len_string",
        "x = \"ab\"\nif 0\n    x = [1, 2]\nprint(len(x))\nprint(x[1])\n",
        "2\nb\n",
        false,
        0,
    );
    admitted(
        "index_list",
        "x = \"ab\"\nif 1\n    x = [1, 2]\nprint(x[0])\n",
        "1\n",
        false,
        0,
    );
}

/// The repetition on the box of a two-kind binding: the number multiplies and
/// the string repeats, through R12.
#[test]
fn the_repetition_of_a_two_kind_binding_runs() {
    admitted(
        "repeat",
        "x = 1\nfn f()\n    print(x * 2)\nf()\nx = \"a\"\nf()\n",
        "2\naa\n",
        false,
        0,
    );
}

/// A comparison of a string with the other kind of a two-kind binding ends the
/// program with the text of the retired interpreter and the status 1, after the
/// output produced before it; the operands are named as the source writes them.
#[test]
fn a_comparison_with_the_other_kind_raises_the_interpreters_text() {
    admitted(
        "compare_right",
        "x = 1\nfn f()\n    print(\"start\")\n    print(x == \"ab\")\nf()\nx = \"a\"\n",
        "error: type error: unsupported operator on int and str: Eq\n",
        true,
        1,
    );
    admitted(
        "compare_left",
        "x = 1\nfn f()\n    print(\"ab\" == x)\nf()\nx = \"a\"\n",
        "error: type error: unsupported operator on str and int: Eq\n",
        true,
        1,
    );
}

/// The five methods of a string on a receiver the analysis does not prove a
/// string: a kind test on the box; the string
/// arm answers the method, the other arm answers the error 19 through R50.
/// Before, a string read from a dict met the error 19 on both kinds.
#[test]
fn the_five_methods_on_an_unproved_receiver_run() {
    admitted(
        "methods_string",
        "d = {\"k\": \"ab\"}\nfn f()\n    print(d[\"k\"].upper())\n    print(d[\"k\"].split(\"b\"))\n    \
         print(d[\"k\"].contains(\"a\"))\n    print(d[\"k\"].find(\"b\"))\n    print(d[\"k\"].repeat(2))\nf()\n",
        "AB\n['a', '']\ntrue\n1\nabab\n",
        false,
        0,
    );
    admitted(
        "methods_int",
        "d = {\"k\": 1}\nfn f()\n    print(\"start\")\n    print(d[\"k\"].upper())\nf()\n",
        "error: attribute `upper` not found on `int`\n",
        true,
        1,
    );
    // A local merged from a list and a string, holding the list: before, the
    // service ran on the unchecked box and R16 answered `expected str, got
    // list`.
    admitted(
        "methods_list",
        "fn f()\n    x = [1, 2]\n    if 0\n        x = \"ab\"\n    print(x.upper())\nf()\n",
        "error: attribute `upper` not found on `list`\n",
        true,
        1,
    );
    // A call of a wrong shape on such a receiver keeps the error 19.
    admitted(
        "methods_shape",
        "d = {\"k\": \"ab\"}\nfn f()\n    print(d[\"k\"].upper(1))\nf()\n",
        "error: attribute `upper` not found on `str`\n",
        true,
        1,
    );
}
