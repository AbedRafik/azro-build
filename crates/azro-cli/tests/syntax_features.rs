// Integration test: verify individual syntax features work as expected.

use std::path::PathBuf;
use std::process::Command;

fn azroc_binary() -> PathBuf {
    // Cargo sets `CARGO_BIN_EXE_<name>` to the absolute path of the binary it
    // built for this test, in debug and release builds and on every platform,
    // so the lookup does not depend on the target directory layout.
    if let Ok(path) = std::env::var("CARGO_BIN_EXE_azroc") {
        return PathBuf::from(path);
    }
    let paths = [
        PathBuf::from("target/release/azroc"),
        PathBuf::from("../target/release/azroc"),
        PathBuf::from("../../target/release/azroc"),
    ];
    for p in &paths {
        if p.exists() {
            return p.clone();
        }
    }
    panic!("azroc binary not found; run `cargo build --release` first");
}

/// Dedent a multi-line string: find the minimum indentation of non-empty
/// lines and remove it from all lines. This lets test source strings be
/// written with natural indentation inside `run_src(r#"
///     code here
/// "#)`.
fn dedent(src: &str) -> String {
    let lines: Vec<&str> = src.lines().collect();
    let min_indent = lines
        .iter()
        .filter(|line| !line.trim().is_empty())
        .map(|line| line.len() - line.trim_start().len())
        .min()
        .unwrap_or(0);
    let mut out = String::new();
    for (i, line) in lines.iter().enumerate() {
        if i > 0 {
            out.push('\n');
        }
        if line.len() >= min_indent {
            out.push_str(&line[min_indent..]);
        } else {
            out.push_str(line);
        }
    }
    out.trim().to_string()
}

fn run_src(src: &str) -> (String, String, bool) {
    use std::sync::atomic::{AtomicU64, Ordering};
    static COUNTER: AtomicU64 = AtomicU64::new(0);
    let id = COUNTER.fetch_add(1, Ordering::SeqCst);
    let tmp = std::env::temp_dir().join(format!("azro_test_{}_{}.az", std::process::id(), id));
    let dedented = dedent(src);
    std::fs::write(&tmp, &dedented).unwrap();

    let output = Command::new(azroc_binary())
        .arg("run")
        .arg(&tmp)
        .output()
        .expect("failed to spawn azroc");

    let _ = std::fs::remove_file(&tmp);

    let stdout = String::from_utf8_lossy(&output.stdout).to_string();
    let stderr = String::from_utf8_lossy(&output.stderr).to_string();
    let success = output.status.success();
    (stdout, stderr, success)
}

#[test]
fn test_print_shorthand() {
    let (out, _err, ok) = run_src("? \"hello\"");
    assert!(ok, "stderr: {}", _err);
    assert_eq!(out.trim(), "hello");
}

#[test]
fn test_implicit_return() {
    let (out, _err, ok) = run_src(
        r#"
        fn square(n)
            n * n
        ? square(5)
    "#,
    );
    assert!(ok, "stderr: {}", _err);
    assert_eq!(out.trim(), "25");
}

#[test]
fn test_optional_colons() {
    let (out, _err, ok) = run_src(
        r#"
        if true
            ? "no colon needed"
    "#,
    );
    assert!(ok, "stderr: {}", _err);
    assert_eq!(out.trim(), "no colon needed");
}

#[test]
fn test_pipeline_operator() {
    let (out, _err, ok) = run_src(
        r#"
        fn double(x)
            x * 2
        fn add_one(x)
            x + 1
        let result = 5 |> double |> add_one
        ? result
    "#,
    );
    assert!(ok, "stderr: {}", _err);
    assert_eq!(out.trim(), "11");
}

#[test]
fn test_null_coalesce() {
    let (out, _err, ok) = run_src(
        r#"
        let x = null
        let y = x ?? "default"
        ? y
    "#,
    );
    assert!(ok, "stderr: {}", _err);
    assert_eq!(out.trim(), "default");
}

#[test]
fn test_list_destructuring() {
    let (out, _err, ok) = run_src(
        r#"
        let [a, b, c] = [10, 20, 30]
        ? $"$a $b $c"
    "#,
    );
    assert!(ok, "stderr: {}", _err);
    assert_eq!(out.trim(), "10 20 30");
}

#[test]
fn test_dict_destructuring() {
    let (out, _err, ok) = run_src(
        r#"
        let {name, age} = {"name": "Alice", "age": 30}
        ? $"$name is $age"
    "#,
    );
    assert!(ok, "stderr: {}", _err);
    assert_eq!(out.trim(), "Alice is 30");
}

#[test]
fn test_string_interpolation() {
    let (out, _err, ok) = run_src(
        r#"
        let name = "world"
        let x = 42
        ? $"Hello, $name! x = $x"
    "#,
    );
    assert!(ok, "stderr: {}", _err);
    assert_eq!(out.trim(), "Hello, world! x = 42");
}

#[test]
fn test_expr_interpolation() {
    let (out, _err, ok) = run_src(
        r#"
        let nums = [1, 2, 3]
        ? $"sum: ${1 + 2 + 3}, len: ${len(nums)}"
    "#,
    );
    assert!(ok, "stderr: {}", _err);
    assert_eq!(out.trim(), "sum: 6, len: 3");
}

/// The parameters of a function go between parentheses, also when there is
/// none (card AZ-0049): the spellings `fn greet name` and `fn greet` left the
/// language; their rejection is frozen by `removed_spellings.rs` and by the
/// corpus. The function itself keeps its behaviour.
#[test]
fn test_parameters_between_parentheses() {
    let (out, _err, ok) = run_src(
        r#"
        fn greet(name)
            $"Hello, $name!"
        ? greet("World")
    "#,
    );
    assert!(ok, "stderr: {}", _err);
    assert_eq!(out.trim(), "Hello, World!");
}

#[test]
fn test_match_statement() {
    let (out, _err, ok) = run_src(
        r#"
        let status = 200
        match status
            200
                ? "OK"
            404
                ? "Not Found"
            else
                ? "Unknown"
    "#,
    );
    assert!(ok, "stderr: {}", _err);
    assert_eq!(out.trim(), "OK");
}

#[test]
fn test_unless_until_repeat() {
    let (out, _err, ok) = run_src(
        r#"
        let x = 5
        unless x > 100
            ? "small"

        let i = 0
        until i >= 3
            ? $"i=$i"
            i += 1

        repeat 2
            ? "rep"
    "#,
    );
    assert!(ok, "stderr: {}", _err);
    let lines: Vec<&str> = out.trim().lines().collect();
    assert_eq!(lines, vec!["small", "i=0", "i=1", "i=2", "rep", "rep"]);
}
