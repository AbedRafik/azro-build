// Integration tests for the REPL, driven through the binary's standard input.
//
// The REPL must evaluate each input exactly once (an input ending in an
// expression used to run that expression twice, so its side effects happened
// twice) and must evaluate on a thread whose stack is large enough for the
// interpreter's recursion limit (deep recursion used to overflow the main
// thread's stack and abort the process).

use std::io::{Read, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::thread;
use std::time::{Duration, Instant};

/// One session may take this long; a REPL that does not exit fails its test
/// instead of hanging the test suite.
const SESSION_TIMEOUT: Duration = Duration::from_secs(60);

/// The interpreter's recursion error, as `azro run` reports it.
const DEPTH_ERROR: &str = "stack overflow: max depth 1000";

struct Session {
    stdout: String,
    stderr: String,
    code: Option<i32>,
}

impl Session {
    /// The lines the REPL printed between its banner and its goodbye message.
    fn output(&self) -> Vec<&str> {
        self.stdout
            .lines()
            .skip_while(|line| !line.trim().is_empty())
            .skip(1)
            .take_while(|line| *line != "Goodbye!")
            .filter(|line| !line.trim().is_empty())
            .collect()
    }
}

fn azroc_binary() -> PathBuf {
    // Cargo sets this to the binary it built for this test, in debug and
    // release builds, whatever the target directory layout.
    PathBuf::from(env!("CARGO_BIN_EXE_azroc"))
}

/// Read a pipe to its end on its own thread.
fn read_pipe(mut reader: impl Read + Send + 'static) -> thread::JoinHandle<String> {
    thread::spawn(move || {
        let mut bytes = Vec::new();
        let _ = reader.read_to_end(&mut bytes);
        String::from_utf8_lossy(&bytes).into_owned()
    })
}

/// Feed `input` to one REPL session over standard input and return what the
/// process wrote before it exited.
fn repl_session(input: &str) -> Session {
    let mut child = Command::new(azroc_binary())
        .arg("repl")
        // Keep the prompts and echoed values free of colour codes.
        .env("NO_COLOR", "1")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("failed to spawn azroc");

    // Reader threads keep the REPL from blocking on a full output pipe.
    let stdout = read_pipe(child.stdout.take().expect("piped stdout"));
    let stderr = read_pipe(child.stderr.take().expect("piped stderr"));

    {
        let mut stdin = child.stdin.take().expect("piped stdin");
        // A REPL that quits early (`exit`) closes the pipe before everything
        // is written; that is not an error here.
        let _ = stdin.write_all(input.as_bytes());
    }
    // The dropped handle closes the pipe: the REPL reads end of input and quits.

    let deadline = Instant::now() + SESSION_TIMEOUT;
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break status,
            Ok(None) => {
                if Instant::now() >= deadline {
                    let _ = child.kill();
                    let _ = child.wait();
                    panic!("REPL session did not exit within {SESSION_TIMEOUT:?}");
                }
                thread::sleep(Duration::from_millis(10));
            }
            Err(error) => panic!("failed to wait for azroc: {error}"),
        }
    };

    fn finish(reader: thread::JoinHandle<String>) -> String {
        reader.join().expect("output reader panicked")
    }
    Session {
        stdout: finish(stdout),
        stderr: finish(stderr),
        code: status.code(),
    }
}

#[test]
fn trailing_expression_runs_its_side_effects_once() {
    let session = repl_session("c = []\nc.append(1)\nc\n");
    assert_eq!(session.code, Some(0), "stderr: {}", session.stderr);
    // `c.append(1)` ran twice before the fix and left `[1, 1]`.
    assert_eq!(session.output(), ["[1]"]);
    assert!(
        session.stdout.contains("Goodbye!"),
        "stdout: {}",
        session.stdout
    );
}

#[test]
fn trailing_call_prints_its_line_once() {
    let session = repl_session("f = x => print(x)\nf(\"hit\")\n");
    assert_eq!(session.code, Some(0), "stderr: {}", session.stderr);
    // The call printed `hit` twice before the fix.
    assert_eq!(session.output(), ["hit"]);
}

#[test]
fn deep_recursion_reports_the_depth_limit_and_the_session_continues() {
    let session = repl_session(
        "f = n => f(n + 1)\nf(0)\n40 + 1\ng = n => n if n < 2 else g(n - 1) + g(n - 2)\ng(10)\n",
    );
    // Before the fix the process aborted with a stack overflow (exit code 134)
    // instead of reporting the interpreter's error.
    assert_eq!(session.code, Some(0), "stderr: {}", session.stderr);
    assert_eq!(
        session.stderr.matches(DEPTH_ERROR).count(),
        1,
        "stderr: {}",
        session.stderr
    );
    assert_eq!(session.output(), ["41", "55"]);
    assert!(
        session.stdout.contains("Goodbye!"),
        "stdout: {}",
        session.stdout
    );
}

#[test]
fn nested_recursive_calls_work() {
    let session = repl_session(
        "fib = n => n if n < 2 else fib(n - 1) + fib(n - 2)\nfib(15)\nsum = n => 0 if n == 0 else n + sum(n - 1)\nsum(900)\n",
    );
    // 900 nested calls stay below the interpreter's limit of 1000.
    assert_eq!(session.code, Some(0), "stderr: {}", session.stderr);
    assert_eq!(session.output(), ["610", "405450"]);
}

#[test]
fn input_without_trailing_expression_behaves_as_before() {
    let session = repl_session("x = 5\nx = x + 1\nif x > 1:\n    ? \"big\"\nnull\nx\n");
    assert_eq!(session.code, Some(0), "stderr: {}", session.stderr);
    assert!(session.stderr.is_empty(), "stderr: {}", session.stderr);
    // Assignments print nothing, the block statement prints its line once,
    // `null` is not echoed and the final expression prints its value.
    assert_eq!(session.output(), ["big", "6"]);
}

#[test]
fn errors_are_reported_and_the_session_continues() {
    let session = repl_session("1 +\nnope\n2 + 2\n");
    assert_eq!(session.code, Some(0));
    assert_eq!(session.output(), ["4"]);
    assert!(
        session.stderr.contains("parse error:"),
        "stderr: {}",
        session.stderr
    );
    assert!(
        session
            .stderr
            .contains("runtime error: name `nope` is not defined"),
        "stderr: {}",
        session.stderr
    );
}

#[test]
fn exit_command_quits_without_evaluating_the_rest() {
    let session = repl_session("1 + 1\nexit\n99\n");
    assert_eq!(session.code, Some(0), "stderr: {}", session.stderr);
    assert_eq!(session.output(), ["2"]);
    assert!(
        session.stdout.contains("Goodbye!"),
        "stdout: {}",
        session.stdout
    );
}
