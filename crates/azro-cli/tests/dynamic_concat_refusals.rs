//! The refusals that stay around the dynamic concatenation (AZ-0343; D5 of
//! the plan of the dynamic values), through `azroc`: the argument of a
//! parameter annotated `str` the string analysis does not prove and the
//! concatenation inside a `mem explicit` function are refused by name, at
//! the construct; `+` on two boxes neither of which the analysis proves a
//! string makes no dynamic concatenation: it is the arithmetic of R12
//! (AZ-0354), admitted by `check` and decided by the kinds at run time.
//! Every test runs the binary, with or without LLVM.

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
    let dir: PathBuf = std::env::temp_dir().join(format!("azroc-dynamic-concat-refusals-{name}"));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("the temporary folder is created");
    let path = dir.join(format!("{name}.az"));
    fs::write(&path, source).expect("the file is written");
    path.to_str().expect("a UTF-8 path").to_owned()
}

/// `azroc check` refuses the file of `path` with one diagnostic of the
/// translation: the file, the position, the identifier `code` when it has
/// one, the construct and the note that names the function, on the output
/// stream; the refusal of the build on the error stream. The message of the
/// diagnostic is returned.
fn refused(name: &str, source: &str, line: u32, column: u32, function: &str, code: &str) -> String {
    let path = program(name, source);
    // The file as a diagnostic names it: under the root of the program.
    let name = std::path::Path::new(&path)
        .file_name()
        .unwrap()
        .to_string_lossy()
        .into_owned();
    let (ok, stdout, stderr) = azroc(&["check", &path]);
    assert!(!ok, "{stdout}{stderr}");
    let code = if code.is_empty() {
        String::new()
    } else {
        format!("[{code}]")
    };
    let head = format!("{name}:{line}:{column}: error{code}: ");
    let note = format!("\n  in {function}\n");
    assert!(stdout.starts_with(&head), "{stdout}");
    let rest = &stdout[head.len()..];
    let end = rest.find(&note).unwrap_or_else(|| panic!("{stdout}"));
    rest[..end].to_owned()
}

/// The argument of a parameter annotated `str` that the analysis does not
/// prove stays refused (AZ-0324): the callee reads the parameter as a string
/// box without a test, so a box of another kind must not reach it.
#[test]
fn unproven_argument_stays_refused() {
    let diagnostic = refused(
        "argument",
        "fn f(s: str):\n    ? s\nxs = [1]\nf(xs[0])\n",
        4,
        3,
        "the top level of the file",
        "",
    );
    assert!(
        diagnostic.starts_with(
            "argument 1 of `f`, a `dynamic` value for a parameter annotated `str`: defined by \
             `list.get` at 4:3, which is not a string on every path of the function"
        ),
        "{diagnostic}"
    );
}

/// Two boxes neither of which the analysis proves a string box make no
/// dynamic concatenation (D5 of the plan of the dynamic values): `+` on two
/// boxes the translation does not know to be strings is the arithmetic on
/// two boxes, one `dyn.binop AZOP_ADD` through R12 since AZ-0354 (before the
/// slice, two unboxes through R16 ended with the text of R16 on a string).
/// Admitted by `check` in both builds. Natively R12 decides by the kinds the
/// boxes hold: two ints give their sum, two strings their concatenation
/// (B-74), an `int` and a `str` the type error of R10 with the status 1.
#[test]
fn unproven_both_is_the_dynamic_arithmetic() {
    for (source, expected) in [
        ("xs = [2, 3]\nprint(xs[0] + xs[1])\n", ("5\n", "", 0)),
        (
            "xs = [\"a\", \"b\"]\nprint(xs[0] + xs[1])\n",
            ("ab\n", "", 0),
        ),
        (
            "xs = [1, \"a\"]\nprint(xs[0] + xs[1])\n",
            (
                "",
                "error: type error: unsupported operator on int and str: Add\n",
                1,
            ),
        ),
    ] {
        let path = program("both", source);
        let (ok, stdout, stderr) = azroc(&["check", &path]);
        assert!(ok, "{stdout}{stderr}");
        #[cfg(not(feature = "llvm23-1"))]
        let _ = expected;
        #[cfg(feature = "llvm23-1")]
        {
            let output = Command::new(env!("CARGO_BIN_EXE_azroc"))
                .arg("run")
                .arg(&path)
                .output()
                .expect("`azroc` runs");
            let (out, err, status) = expected;
            assert_eq!(output.status.code(), Some(status), "{source}");
            assert_eq!(
                String::from_utf8_lossy(&output.stdout).replace('\r', ""),
                out,
                "{source}"
            );
            assert_eq!(
                String::from_utf8_lossy(&output.stderr).replace('\r', ""),
                err,
                "{source}"
            );
        }
    }
}

/// The concatenation inside a `mem explicit` function stays refused: it
/// creates a managed object, which the call path of such a function holds
/// none of (E-MEM-MANAGED); a box operand is refused there before the `+`, a
/// managed read, so no kind test enters such a function.
#[test]
fn unproven_explicit_stays_refused() {
    let diagnostic = refused(
        "explicit",
        "fn f() mem explicit:\n    ? \"a\" + \"b\"\n",
        2,
        7,
        "the function `f`",
        "E-MEM-MANAGED",
    );
    for part in [
        "the concatenation of two strings with `+` or `+=`, which creates a managed object",
        "a `mem explicit` function creates no managed object",
    ] {
        assert!(
            diagnostic.contains(part),
            "{diagnostic:?} does not name {part:?}"
        );
    }
}
