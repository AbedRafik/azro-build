//! Helpers shared by the integration tests: a packages root unique to a test,
//! under a temporary directory, and a local Git repository. Nothing here
//! touches the network.

#![allow(dead_code)]

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

static ROOTS: AtomicUsize = AtomicUsize::new(0);

/// A temporary directory with its packages root, removed when dropped.
pub struct TempRoot {
    path: PathBuf,
}

impl TempRoot {
    pub fn new(label: &str) -> Self {
        let nanos = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .map(|elapsed| elapsed.as_nanos())
            .unwrap_or(0);
        let unique = format!(
            "azro-pkg-{}-{nanos}-{label}-{}",
            std::process::id(),
            ROOTS.fetch_add(1, Ordering::Relaxed)
        );
        let path = std::env::temp_dir().join(unique);
        fs::create_dir_all(path.join("packages")).expect("the packages root is created");
        Self { path }
    }

    /// The directory of the test.
    pub fn path(&self) -> &Path {
        &self.path
    }

    /// The packages root of the test.
    pub fn packages(&self) -> PathBuf {
        self.path.join("packages")
    }
}

impl Drop for TempRoot {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

/// Run Git in `directory` with an identity of test and without a signature.
pub fn git(directory: &Path, arguments: &[&str]) -> String {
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
pub fn manifest(name: &str, version: &str) -> String {
    format!(
        "name = \"{name}\"\nversion = \"{version}\"\ndescription = \"a package of the tests\"\nentry = \"lib.az\"\n"
    )
}

/// The source of a package whose value is `value`.
pub fn library_source(value: &str) -> String {
    format!("fn value()\n    {value}\n\nexport value\n")
}

pub fn write_file(path: &Path, content: &str) {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent).expect("the parent directory is created");
    }
    fs::write(path, content).expect("the file is written");
}

pub fn read_file(path: &Path) -> String {
    fs::read_to_string(path).unwrap_or_else(|error| panic!("{} is read: {error}", path.display()))
}

/// A local repository with a package and two commits. The result is its path
/// and the identifiers of the two commits.
pub fn local_repository_with_two_commits(base: &Path) -> (PathBuf, String, String) {
    let repository = base.join("repository");
    fs::create_dir_all(&repository).expect("the repository is created");
    git(&repository, &["init", "--quiet", "."]);
    write_file(
        &repository.join("package.toml"),
        &manifest("alpha", "0.1.0"),
    );
    write_file(&repository.join("lib.az"), &library_source("1"));
    git(&repository, &["add", "--all"]);
    git(&repository, &["commit", "--quiet", "--message", "one"]);
    let first = git(&repository, &["rev-parse", "--verify", "HEAD"]);
    write_file(&repository.join("lib.az"), &library_source("2"));
    git(&repository, &["add", "--all"]);
    git(&repository, &["commit", "--quiet", "--message", "two"]);
    let second = git(&repository, &["rev-parse", "--verify", "HEAD"]);
    assert_ne!(first, second);
    (repository, first, second)
}

/// Clone the local `repository` into `destination` with the Git of the system.
/// The ends of the lines are not converted: the clone holds the bytes of the
/// repository on every system, whatever the configuration of Git says (Git
/// for Windows converts them by default), like the clone of the library,
/// which reads no configuration of the system.
pub fn clone_local(repository: &Path, destination: &Path) {
    let destination = destination.to_str().expect("the path is UTF-8");
    let repository = repository.to_str().expect("the path is UTF-8");
    let output = Command::new("git")
        .args([
            "-c",
            "core.autocrlf=false",
            "clone",
            "--quiet",
            "--",
            repository,
            destination,
        ])
        .current_dir(std::env::temp_dir())
        .output()
        .expect("git runs");
    assert!(
        output.status.success(),
        "git clone failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
}

/// A complete package installed under `packages_root`: its record holds the
/// digest of its content and no commit, since no Git metadata is present.
pub fn install_package(packages_root: &Path, name: &str, version: &str, value: &str) -> PathBuf {
    let package = packages_root.join(name);
    write_file(&package.join("package.toml"), &manifest(name, version));
    write_file(&package.join("lib.az"), &library_source(value));
    let source = format!("https://example.invalid/{name}.git");
    let message =
        azro_pkg::install_cloned_package_in(packages_root, name, &source).expect("installed");
    assert!(message.starts_with("installed"), "{message}");
    package
}

/// The name of a backup of a package, as the command line writes it.
pub fn backup_name(package: &str) -> String {
    format!("{}{package}-424242-0", azro_pkg::UPDATE_BACKUP_PREFIX)
}

/// Move the package to its backup, as an interrupted update leaves it.
pub fn make_backup(packages_root: &Path, package: &str) -> PathBuf {
    let backup = packages_root.join(backup_name(package));
    fs::rename(packages_root.join(package), &backup).expect("the package is moved to its backup");
    backup
}

/// The text of a journal, as the library writes it.
pub fn journal_text(package: &str, state: &str) -> String {
    format!(
        "package = {package}\nbackup = {}\nstate = {state}\n",
        backup_name(package)
    )
}

/// Write a journal in the packages root.
pub fn write_journal(packages_root: &Path, package: &str, state: &str) {
    write_file(
        &packages_root.join(azro_pkg::UPDATE_JOURNAL_FILE),
        &journal_text(package, state),
    );
}
