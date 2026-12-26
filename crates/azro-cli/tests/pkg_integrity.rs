//! The integrity of the installed packages, through the real `azro` started
//! with piped streams from a copy of the program named `azro.exe`, as on
//! Windows: an update is a transaction of the library (an interrupted one is
//! recovered and said, a failed one puts the previous version back) and
//! `azro info` says whether an installed package is the one which was
//! recorded. Every test works in its own directory, with its own directory of
//! packages and a local Git repository made with `git init`, and never
//! touches the network: the command line clones addresses over HTTPS only, so
//! a package is installed by the library from a local clone, and the source
//! which fails is a `git:` address of a directory which does not exist.

use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;

/// The variables that color other tools. Every case starts without them.
const COLOR_VARIABLES: [&str; 6] = [
    "NO_COLOR",
    "CLICOLOR",
    "CLICOLOR_FORCE",
    "FORCE_COLOR",
    "TERM",
    "COLORTERM",
];

/// What one run of the program left on its streams, and how it ended.
#[derive(Debug)]
struct Outcome {
    code: i32,
    stdout: String,
    stderr: String,
}

/// A directory for one test: `home` holds an empty directory of packages
/// (the program reads `$HOME/.azro/packages`), `work` is where the commands
/// run and `bin` holds the copy of the program named `azro.exe`.
fn site(name: &str) -> PathBuf {
    let root =
        std::env::temp_dir().join(format!("azro-pkg-integrity-{name}-{}", std::process::id()));
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(root.join("home").join(".azro").join("packages"))
        .expect("the directory of the packages");
    fs::create_dir_all(root.join("work")).expect("the directory of the work");
    fs::create_dir_all(root.join("bin")).expect("the directory of the program");
    fs::copy(
        env!("CARGO_BIN_EXE_azro"),
        root.join("bin").join("azro.exe"),
    )
    .expect("the copy of the program");
    root
}

/// The directory of the packages of the test.
fn packages(root: &Path) -> PathBuf {
    root.join("home").join(".azro").join("packages")
}

/// The names of the entries of the directory of the packages, sorted.
fn entries(root: &Path) -> Vec<String> {
    let mut names: Vec<String> = fs::read_dir(packages(root))
        .expect("the directory of the packages")
        .map(|entry| {
            entry
                .expect("an entry")
                .file_name()
                .to_string_lossy()
                .into_owned()
        })
        .collect();
    names.sort();
    names
}

/// `azro` with `args`, run as `azro.exe` in `cwd` with piped streams: the
/// home of the test is the home of the program and the variables of the color
/// are removed.
fn azro(root: &Path, cwd: &Path, args: &[&str]) -> Outcome {
    let mut command = Command::new(root.join("bin").join("azro.exe"));
    command
        .args(args)
        .current_dir(cwd)
        .env("HOME", root.join("home"))
        .env("USERPROFILE", root.join("home"))
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    for name in COLOR_VARIABLES {
        command.env_remove(name);
    }
    // Linux may answer `Text file busy` (ETXTBSY, 26) for an instant after
    // the copy of the program was written: the start is tried again.
    let mut child = loop {
        match command.spawn() {
            Ok(child) => break child,
            Err(error) if error.raw_os_error() == Some(26) => {
                thread::sleep(std::time::Duration::from_millis(50));
            }
            Err(error) => panic!("failed to spawn azro: {error}"),
        }
    };
    // Each pipe is read on its own thread, so the program never blocks on a
    // full one.
    let read = |mut pipe: Box<dyn Read + Send>| {
        thread::spawn(move || {
            let mut text = String::new();
            pipe.read_to_string(&mut text)
                .expect("read the output of azro");
            text
        })
    };
    let stdout = read(Box::new(child.stdout.take().expect("piped stdout")));
    let stderr = read(Box::new(child.stderr.take().expect("piped stderr")));
    let status = child.wait().expect("azro exits");
    Outcome {
        code: status.code().unwrap_or(-1),
        stdout: stdout
            .join()
            .expect("the reader of the output stream ends")
            .replace("azro.exe", "azro"),
        stderr: stderr
            .join()
            .expect("the reader of the error stream ends")
            .replace("azro.exe", "azro"),
    }
}

/// Run Git in `directory` with an identity of test, without the configuration
/// of the user and of the system, and without a prompt.
fn git(root: &Path, directory: &Path, arguments: &[&str]) -> String {
    let null_device = if cfg!(windows) { "NUL" } else { "/dev/null" };
    let output = Command::new("git")
        .args([
            "-c",
            "user.name=Pkg Test",
            "-c",
            "user.email=pkg-test@example.invalid",
            "-c",
            "commit.gpgsign=false",
        ])
        .args(arguments)
        .current_dir(directory)
        .env("HOME", root.join("home"))
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env("GIT_CONFIG_GLOBAL", null_device)
        .env("GIT_TERMINAL_PROMPT", "0")
        .output()
        .expect("git runs");
    assert!(
        output.status.success(),
        "git {arguments:?} failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout)
        .expect("git answers UTF-8")
        .trim()
        .to_owned()
}

/// A manifest of a pure Azro package.
fn manifest(name: &str) -> String {
    format!(
        "name = \"{name}\"\nversion = \"0.1.0\"\ndescription = \"a package of the tests\"\nentry = \"lib.az\"\n"
    )
}

/// The library of a package, whose function returns `value`.
fn library(value: &str) -> String {
    format!("fn value()\n    {value}\n\nexport value\n")
}

/// A local repository with the package `name` and one commit, made with
/// `git init`. The result is its path and the identifier of its commit.
fn local_repository(root: &Path, name: &str) -> (PathBuf, String) {
    let repository = root.join("repository");
    fs::create_dir_all(&repository).expect("the repository is created");
    git(root, &repository, &["init", "--quiet", "."]);
    fs::write(repository.join("package.toml"), manifest(name)).expect("the manifest is written");
    fs::write(repository.join("lib.az"), library("1")).expect("the library is written");
    git(root, &repository, &["add", "--all"]);
    git(
        root,
        &repository,
        &["commit", "--quiet", "--message", "one"],
    );
    let commit = git(root, &repository, &["rev-parse", "--verify", "HEAD"]);
    (repository, commit)
}

/// A `git:` address of a directory which does not exist: the source of an
/// installation which cannot succeed, without the network.
fn missing_source(root: &Path) -> String {
    let missing = root.join("missing").join("repository");
    assert!(!missing.exists());
    format!("git:{}", missing.display())
}

/// Clone the local `repository` into `destination`.
fn clone_local(root: &Path, repository: &Path, destination: &Path) {
    git(
        root,
        root,
        &[
            "clone",
            "--quiet",
            "--",
            &repository.to_string_lossy(),
            &destination.to_string_lossy(),
        ],
    );
}

/// Install `name` under the packages directory of the test as the library
/// ends an installation from Git: a local clone, then the record of the
/// installation, which names `source` and the commit of the clone.
fn install_from_local_clone(root: &Path, repository: &Path, name: &str, source: &str) {
    let packages = packages(root);
    clone_local(root, repository, &packages.join(name));
    let message = azro_pkg::install_cloned_package_in(&packages, name, source)
        .expect("the package is installed");
    assert!(message.starts_with("installed"), "{message}");
}

/// Leave the update of `name` where the process died after the swap: the
/// journal is written and the package is in its backup. The result is the
/// path of the backup.
fn interrupt_update(root: &Path, name: &str) -> PathBuf {
    let backup = azro_pkg::begin_update_in(&packages(root), name).expect("the update begins");
    assert!(
        !packages(root).join(name).exists(),
        "the package is in its backup"
    );
    assert!(
        packages(root).join(azro_pkg::UPDATE_JOURNAL_FILE).is_file(),
        "the journal is written"
    );
    backup
}

/// The one line of the digest printed by `azro info`.
fn digest_line(outcome: &Outcome) -> String {
    outcome
        .stdout
        .lines()
        .find(|line| line.starts_with("  digest:"))
        .unwrap_or_else(|| panic!("no digest in {outcome:?}"))
        .to_owned()
}

#[test]
fn an_interrupted_update_is_recovered_by_list_which_lists_the_package_and_says_it() {
    let root = site("list-recovers");
    let work = root.join("work");
    let (repository, _) = local_repository(&root, "kept");
    install_from_local_clone(
        &root,
        &repository,
        "kept",
        &format!("git:{}", repository.display()),
    );
    let backup = interrupt_update(&root, "kept");

    let outcome = azro(&root, &work, &["list"]);
    assert_eq!(outcome.code, 0, "{outcome:?}");
    assert!(
        outcome
            .stdout
            .starts_with("Installed packages (1):\n  ✓ kept v0.1.0"),
        "{outcome:?}"
    );
    // One note on the error stream: the package, what was found, what was done.
    let lines: Vec<&str> = outcome.stderr.lines().collect();
    assert_eq!(lines.len(), 1, "{outcome:?}");
    assert!(
        lines[0]
            .starts_with("note: recovered the update of package 'kept' which was interrupted: "),
        "{outcome:?}"
    );
    assert!(
        lines[0].contains("the new version was not installed; the previous one was put back"),
        "{outcome:?}"
    );
    // On the disk: the package is whole again, and nothing of the transaction
    // remains.
    assert!(!backup.exists(), "the backup is gone");
    assert_eq!(entries(&root), vec!["kept".to_owned()]);
    let info = azro(&root, &work, &["info", "kept"]);
    assert_eq!(info.code, 0, "{info:?}");
    assert!(info.stdout.contains("  integrity:   verified"), "{info:?}");
    assert!(info.stderr.is_empty(), "{info:?}");
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn a_failed_update_leaves_the_previous_version_in_place_and_exits_1_with_the_report() {
    let root = site("update-fails");
    let work = root.join("work");
    let source = missing_source(&root);
    let (repository, _) = local_repository(&root, "kept");
    install_from_local_clone(&root, &repository, "kept", &source);
    let before = azro(&root, &work, &["info", "kept"]);
    assert_eq!(before.code, 0, "{before:?}");
    let recorded = digest_line(&before);

    let outcome = azro(&root, &work, &["update"]);
    assert_eq!(outcome.code, 1, "{outcome:?}");
    // The line of the package and the count are on the output stream.
    assert!(
        outcome
            .stdout
            .contains("update failed; the previous package is restored: "),
        "{outcome:?}"
    );
    assert!(
        outcome.stdout.ends_with("0 updated, 1 failed\n"),
        "{outcome:?}"
    );
    // What, where, the likely cause and one next step are on the error
    // stream; the notice of the work comes first.
    let lines: Vec<&str> = outcome.stderr.lines().collect();
    let first = lines
        .iter()
        .position(|line| line.starts_with("error: "))
        .expect("the report starts with error:");
    assert!(lines[first].contains("'kept'"), "{outcome:?}");
    assert_eq!(
        lines[first + 1],
        format!("  in {}", packages(&root).display()),
        "{outcome:?}"
    );
    assert_eq!(lines.len(), first + 4, "{outcome:?}");
    assert!(
        lines[first + 2].contains("HTTPS"),
        "the likely cause: {outcome:?}"
    );
    assert!(
        lines[first + 3].starts_with("  → the previous version of 'kept' is in place; "),
        "{outcome:?}"
    );
    assert_eq!(outcome.stderr.matches('→').count(), 1, "{outcome:?}");
    // The previous version is whole: the same digest, verified, and neither
    // a backup nor a journal remains.
    let after = azro(&root, &work, &["info", "kept"]);
    assert_eq!(after.code, 0, "{after:?}");
    assert_eq!(digest_line(&after), recorded);
    assert!(
        after.stdout.contains("  integrity:   verified"),
        "{after:?}"
    );
    assert!(after.stderr.is_empty(), "{after:?}");
    assert_eq!(entries(&root), vec!["kept".to_owned()]);
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn info_says_verified_then_mismatch_after_a_change_of_one_file() {
    let root = site("info-mismatch");
    let work = root.join("work");
    let (repository, commit) = local_repository(&root, "alpha");
    let source = format!("git:{}", repository.display());
    install_from_local_clone(&root, &repository, "alpha", &source);

    let verified = azro(&root, &work, &["info", "alpha"]);
    assert_eq!(verified.code, 0, "{verified:?}");
    assert!(verified.stderr.is_empty(), "{verified:?}");
    assert!(
        verified
            .stdout
            .contains(&format!("  source:      {source}\n")),
        "{verified:?}"
    );
    assert!(
        verified
            .stdout
            .contains(&format!("  commit:      {commit}\n")),
        "{verified:?}"
    );
    // The digest printed is the one the library computes for the content.
    let digest = azro_pkg::content_digest(&packages(&root).join("alpha")).expect("the digest");
    assert_eq!(
        digest_line(&verified),
        format!("  digest:      sha256:{digest}")
    );
    assert!(
        verified.stdout.contains("  integrity:   verified\n"),
        "{verified:?}"
    );

    // One file of the installed package changes.
    fs::write(packages(&root).join("alpha/lib.az"), library("2")).expect("the file is written");
    let mismatch = azro(&root, &work, &["info", "alpha"]);
    assert_eq!(mismatch.code, 1, "{mismatch:?}");
    assert!(
        mismatch.stdout.contains("  integrity:   mismatch\n"),
        "{mismatch:?}"
    );
    // The record is still shown, with the digest it holds and the one found.
    assert!(
        mismatch
            .stdout
            .contains(&format!("  commit:      {commit}\n")),
        "{mismatch:?}"
    );
    assert!(
        mismatch
            .stdout
            .contains(&format!("  digest:      sha256:{digest} (recorded)\n")),
        "{mismatch:?}"
    );
    let found = mismatch
        .stdout
        .lines()
        .find(|line| line.ends_with(" (found)"))
        .unwrap_or_else(|| panic!("no digest found: {mismatch:?}"));
    assert!(
        found.starts_with("  digest:      sha256:") && !found.contains(&digest),
        "{mismatch:?}"
    );
    // The failure says what, where and one next step.
    let package = fs::canonicalize(packages(&root).join("alpha")).expect("the package");
    assert!(
        mismatch.stderr.starts_with(
            "error: the content of package 'alpha' differs from its record: expected digest sha256:"
        ),
        "{mismatch:?}"
    );
    assert!(
        mismatch
            .stderr
            .contains(&format!("\n  in {}\n", package.display())),
        "{mismatch:?}"
    );
    assert_eq!(mismatch.stderr.matches('→').count(), 1, "{mismatch:?}");
    assert!(
        mismatch
            .stderr
            .lines()
            .last()
            .is_some_and(|line| line.starts_with("  → ") && line.contains("azro add")),
        "{mismatch:?}"
    );
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn info_of_a_package_without_a_record_says_so_and_exits_0() {
    let root = site("no-record");
    let work = root.join("work");
    let (repository, _) = local_repository(&root, "legacy");
    // Installed before the record existed: the files of a clone, without the
    // Git metadata and without a record.
    let package = packages(&root).join("legacy");
    clone_local(&root, &repository, &package);
    fs::remove_dir_all(package.join(".git")).expect("the Git metadata is removed");
    assert!(!package.join(azro_pkg::INSTALL_RECORD_FILE).exists());

    let outcome = azro(&root, &work, &["info", "legacy"]);
    assert_eq!(outcome.code, 0, "{outcome:?}");
    assert!(
        outcome
            .stdout
            .contains("  integrity:   no record of the installation"),
        "{outcome:?}"
    );
    assert!(!outcome.stdout.contains("verified"), "{outcome:?}");
    // Said plainly on the error stream, with the way out.
    let lines: Vec<&str> = outcome.stderr.lines().collect();
    assert_eq!(lines.len(), 1, "{outcome:?}");
    assert!(
        lines[0]
            .starts_with("note: package 'legacy' was installed before its content was recorded"),
        "{outcome:?}"
    );
    assert!(lines[0].contains("azro add"), "{outcome:?}");
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn remove_info_update_and_add_recover_an_interrupted_update_and_say_it() {
    // Every command starts from the same state: the update of `kept` was
    // interrupted after the swap.
    let cases: [(&str, Vec<&str>, i32); 3] = [
        ("remove", vec!["remove", "kept"], 0),
        ("info", vec!["info", "kept"], 0),
        // The recovery runs first; the update of `kept` then fails, since its
        // source cannot be cloned.
        ("update", vec!["update"], 1),
    ];
    for (label, args, code) in cases {
        let root = site(&format!("recover-{label}"));
        let work = root.join("work");
        let source = missing_source(&root);
        let (repository, _) = local_repository(&root, "kept");
        install_from_local_clone(&root, &repository, "kept", &source);
        let backup = interrupt_update(&root, "kept");

        let outcome = azro(&root, &work, &args);
        assert_eq!(outcome.code, code, "{label}: {outcome:?}");
        let note = outcome
            .stderr
            .lines()
            .find(|line| line.starts_with("note: recovered the update of package 'kept'"))
            .unwrap_or_else(|| panic!("{label}: no note in {outcome:?}"));
        assert!(
            note.contains("the previous one was put back"),
            "{label}: {outcome:?}"
        );
        assert!(!backup.exists(), "{label}: the backup is gone");
        assert!(
            !packages(&root).join(azro_pkg::UPDATE_JOURNAL_FILE).exists(),
            "{label}: the journal is gone"
        );
        match label {
            "remove" => {
                assert!(outcome.stdout.contains("removed kept"), "{outcome:?}");
                assert_eq!(entries(&root), Vec::<String>::new());
            }
            "info" => {
                assert!(
                    outcome.stdout.contains("  integrity:   verified"),
                    "{outcome:?}"
                );
                assert_eq!(entries(&root), vec!["kept".to_owned()]);
            }
            _ => {
                assert!(
                    outcome.stdout.ends_with("0 updated, 1 failed\n"),
                    "{outcome:?}"
                );
                assert!(
                    outcome
                        .stderr
                        .contains("error: the update of package 'kept' failed: "),
                    "{outcome:?}"
                );
                assert_eq!(entries(&root), vec!["kept".to_owned()]);
            }
        }
        let _ = fs::remove_dir_all(&root);
    }

    // `azro add` recovers before it installs. The installation fails (its
    // source cannot be cloned) and the interrupted package is whole again.
    let root = site("recover-add");
    let work = root.join("work");
    let (repository, _) = local_repository(&root, "kept");
    install_from_local_clone(
        &root,
        &repository,
        "kept",
        &format!("git:{}", repository.display()),
    );
    let backup = interrupt_update(&root, "kept");
    // The name is given: `azro add` derives it from a `git:` source by a split
    // on `/`, made for addresses over HTTPS, so the name of a local path of
    // Windows would keep its `\` and be refused before the recovery.
    let outcome = azro(
        &root,
        &work,
        &["add", "--name", "repository", &missing_source(&root)],
    );
    assert_eq!(outcome.code, 1, "{outcome:?}");
    assert!(outcome.stdout.is_empty(), "{outcome:?}");
    assert!(
        outcome
            .stderr
            .lines()
            .any(|line| line.starts_with("note: recovered the update of package 'kept'")),
        "{outcome:?}"
    );
    assert!(!backup.exists(), "the backup is gone");
    assert_eq!(entries(&root), vec!["kept".to_owned()]);
    let _ = fs::remove_dir_all(&root);
}
