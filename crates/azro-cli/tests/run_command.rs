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
        "azro-run-command-{label}-{}-{nonce}",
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
        .output()
        .expect("azroc should run the test script")
}

/// Checks that the program printed its script directory once. The runner resolves the path of
/// the script before it defines `__script_dir__`, so the directory is resolved here as well.
fn assert_script_directory(stdout: &[u8], directory: &Path) {
    let stdout = String::from_utf8_lossy(stdout);
    let resolved = fs::canonicalize(directory).expect("temporary directory should be resolved");
    assert_eq!(
        Path::new(stdout.trim()),
        resolved.as_path(),
        "the program must print the directory of its script and nothing else"
    );
}

#[test]
fn azroc_exposes_the_script_directory() {
    let directory = temp_dir("script-directory");
    let script = write_script(&directory, "script_directory.az", "? __script_dir__\n");

    let output = run_azro(&script);
    assert!(
        output.status.success(),
        "the program should print the directory of its script.\nstdout:\n{}\nstderr:\n{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    assert_script_directory(&output.stdout, &directory);

    fs::remove_dir_all(directory).expect("temporary directory should be removed");
}

#[test]
fn azro_runner_also_exposes_the_script_directory() {
    let directory = temp_dir("azro-runner");
    let script = write_script(&directory, "azro_runner.az", "? __script_dir__\n");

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
    assert_script_directory(&output.stdout, &directory);

    fs::remove_dir_all(directory).expect("temporary directory should be removed");
}
