//! The REPL prints the text of an error of the lexer or of the parser as `azroc run` prints
//! it (card AZ-0050): `error: parse error: ...` or `error: lex error: ...`. It used to add
//! its own prefix, so the kind was doubled and a lexer error was announced as a parse error.

use std::io::{Read, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::thread;

/// Runs one REPL session on `input` and returns what it wrote to standard output and to
/// standard error.
fn session(input: &str) -> (String, String) {
    let mut child = Command::new(PathBuf::from(env!("CARGO_BIN_EXE_azroc")))
        .arg("repl")
        // Keep the diagnostics free of colour codes.
        .env("NO_COLOR", "1")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("failed to spawn azroc");
    // Each pipe is read on its own thread, so the REPL never blocks on a full one.
    let read = |mut pipe: Box<dyn Read + Send>| {
        thread::spawn(move || {
            let mut text = String::new();
            pipe.read_to_string(&mut text)
                .expect("read the output of the REPL");
            text
        })
    };
    let stdout = read(Box::new(child.stdout.take().expect("piped stdout")));
    let stderr = read(Box::new(child.stderr.take().expect("piped stderr")));
    let mut stdin = child.stdin.take().expect("piped stdin");
    stdin
        .write_all(input.as_bytes())
        .expect("write the input of the REPL");
    drop(stdin);
    child.wait().expect("azroc exits");
    let stdout = stdout.join().expect("the reader of standard output ends");
    let stderr = stderr.join().expect("the reader of standard error ends");
    (stdout, stderr)
}

#[test]
fn the_repl_prints_a_parse_error_once_as_azroc_run_does() {
    let (_, stderr) = session("1 < 2 < 3\n");
    assert!(
        stderr.contains(
            "error: parse error: 1:7: chained comparison: a comparison takes two operands; \
             write `a < b and b < c` instead of `a < b < c`"
        ),
        "standard error was:\n{stderr}"
    );
    assert_eq!(
        stderr.matches("parse error").count(),
        1,
        "standard error was:\n{stderr}"
    );
    assert!(
        !stderr.contains("type error"),
        "standard error was:\n{stderr}"
    );
}

#[test]
fn the_repl_prints_a_lexer_error_with_its_own_kind() {
    let (_, stderr) = session("x = 1 $ 2\n");
    assert!(
        stderr.contains("error: lex error: 1:7: unexpected character `$`"),
        "standard error was:\n{stderr}"
    );
    assert!(
        !stderr.contains("parse error"),
        "standard error was:\n{stderr}"
    );
}

#[test]
fn the_repl_evaluates_the_next_input_after_a_parse_error() {
    let (stdout, stderr) = session("1 < 2 < 3\n6 * 7\n");
    assert!(
        stderr.contains("error: parse error: "),
        "standard error was:\n{stderr}"
    );
    assert!(stdout.contains("42"), "standard output was:\n{stdout}");
}
