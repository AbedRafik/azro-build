use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Output};
use std::time::{SystemTime, UNIX_EPOCH};

fn temp_dir(label: &str) -> PathBuf {
    let nonce = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .expect("system clock should be after Unix epoch")
        .as_nanos();
    let path = std::env::temp_dir().join(format!(
        "azro-market-watch-{label}-{}-{nonce}",
        std::process::id()
    ));
    fs::create_dir_all(&path).expect("temporary directory should be created");
    path
}

fn write_script(directory: &Path, name: &str, source: &str) -> PathBuf {
    let path = directory.join(name);
    fs::write(&path, source).expect("Azro test script should be written");
    path
}

fn run_azro(script: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_azroc"))
        .arg("run")
        .arg(script)
        .env_remove("FINNHUB_TOKEN")
        .output()
        .expect("azroc should run the test script")
}

#[test]
fn market_watch_prompts_for_a_token_on_first_run_without_network_access() {
    let directory = temp_dir("first-run");
    let source = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/projects/market_watch/main.az");
    let script = directory.join("main.az");
    fs::copy(source, &script).expect("Market Watch source should be copied");

    let output = run_azro(&script);
    let stdout = String::from_utf8_lossy(&output.stdout);

    assert!(
        output.status.success(),
        "Market Watch should exit cleanly when stdin is closed.\nstdout:\n{}\nstderr:\n{}",
        stdout,
        String::from_utf8_lossy(&output.stderr)
    );
    assert!(
        stdout.contains("FIRST-TIME SETUP") && stdout.contains("No token was entered"),
        "Expected a first-run token prompt and a clean EOF message, got:\n{}",
        stdout
    );
    assert!(
        !directory.join("market_watch.token").exists(),
        "An empty token must never be saved"
    );

    fs::remove_dir_all(directory).expect("temporary directory should be removed");
}

#[test]
fn azro_exposes_the_script_directory_and_private_file_writer() {
    let directory = temp_dir("private-file");
    let script = write_script(
        &directory,
        "private_file.az",
        r#"
import io
import os

token_path = os.path_join(__script_dir__, "market_watch.token")
io.write_private_file(token_path, "test-token-not-a-real-secret")
? __script_dir__
"#,
    );

    let output = run_azro(&script);
    assert!(
        output.status.success(),
        "private file helper should run.\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );

    let saved = directory.join("market_watch.token");
    assert!(
        saved.is_file(),
        "token must be saved beside the Azro script"
    );
    assert_eq!(
        fs::read_to_string(&saved).expect("saved token should be readable"),
        "test-token-not-a-real-secret"
    );

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        let mode = fs::metadata(&saved)
            .expect("token metadata should be readable")
            .permissions()
            .mode()
            & 0o777;
        assert_eq!(mode, 0o600, "Unix token files must be owner-only");
    }

    fs::remove_dir_all(directory).expect("temporary directory should be removed");
}

#[test]
fn terminal_color_respects_no_color_and_force_color() {
    let directory = temp_dir("colors");
    let script = write_script(
        &directory,
        "terminal.az",
        r#"
import terminal

terminal.clear()
? terminal.supports_color()
? terminal.bold(terminal.color("green", "OK"))
"#,
    );

    let no_color = Command::new(env!("CARGO_BIN_EXE_azroc"))
        .arg("run")
        .arg(&script)
        .env("NO_COLOR", "1")
        .env("FORCE_COLOR", "1")
        .output()
        .expect("azroc should run with NO_COLOR");
    assert!(no_color.status.success());
    let plain = String::from_utf8_lossy(&no_color.stdout);
    assert!(plain.contains("false"));
    assert!(plain.contains("OK"));
    assert!(
        !plain.contains('\x1b'),
        "NO_COLOR must override FORCE_COLOR and remove ANSI escapes"
    );

    let forced = Command::new(env!("CARGO_BIN_EXE_azroc"))
        .arg("run")
        .arg(&script)
        .env_remove("NO_COLOR")
        .env("FORCE_COLOR", "1")
        .output()
        .expect("azroc should run with FORCE_COLOR");
    assert!(forced.status.success());
    let colored = String::from_utf8_lossy(&forced.stdout);
    assert!(colored.contains("true"));
    assert!(
        colored.contains('\x1b'),
        "FORCE_COLOR must enable ANSI output even when stdout is piped"
    );

    fs::remove_dir_all(directory).expect("temporary directory should be removed");
}

#[test]
fn azro_runner_also_exposes_the_script_directory() {
    let directory = temp_dir("azro-runner");
    let script = write_script(
        &directory,
        "azro_runner.az",
        r#"
import io
import os

token_path = os.path_join(__script_dir__, "runner.token")
io.write_private_file(token_path, "azro-runner-test")
? __script_dir__
"#,
    );

    let output = Command::new(env!("CARGO_BIN_EXE_azro"))
        .arg("run")
        .arg(&script)
        .output()
        .expect("azro should run the test script");

    assert!(
        output.status.success(),
        "azro runner should expose __script_dir__.\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_eq!(
        fs::read_to_string(directory.join("runner.token"))
            .expect("azro runner should save beside the script"),
        "azro-runner-test"
    );

    fs::remove_dir_all(directory).expect("temporary directory should be removed");
}
