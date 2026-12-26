//! The update of an installed package as a transaction. Every state an
//! interruption leaves on the disk is built under a packages root unique to
//! the test, and the recovery brings it to one of the two whole states.

mod common;

use std::fs;

use azro_pkg::{
    Recovery, RecoveryAction, UPDATE_BACKUP_PREFIX, UPDATE_JOURNAL_FILE, abort_update_in,
    begin_update_in, finish_update_in, install_cloned_package_in, list_installed_in,
    recover_installed_in, remove_package_in, verify_installed_in,
};
use common::{
    TempRoot, clone_local, install_package, library_source, local_repository_with_two_commits,
    make_backup, read_file, write_file, write_journal,
};

const LISTED: &str = "alpha v0.1.0 — a package of the tests";

fn action_of(recoveries: &[Recovery], package: &str) -> Option<RecoveryAction> {
    recoveries
        .iter()
        .find(|recovery| recovery.package == package)
        .map(|recovery| recovery.action)
}

#[test]
fn an_orphan_backup_without_the_package_is_restored_and_listed() {
    // The state F03 leaves: the package is in a backup, without a journal.
    let root = TempRoot::new("orphan");
    let packages = root.packages();
    install_package(&packages, "alpha", "0.1.0", "1");
    let backup = make_backup(&packages, "alpha");
    assert!(!packages.join("alpha").exists());

    let recoveries = recover_installed_in(&packages);
    assert_eq!(
        action_of(&recoveries, "alpha"),
        Some(RecoveryAction::Restored)
    );
    assert!(!backup.exists());
    assert_eq!(
        read_file(&packages.join("alpha/lib.az")),
        library_source("1")
    );
    assert_eq!(list_installed_in(&packages), vec![LISTED.to_owned()]);
    assert!(verify_installed_in(&packages, "alpha").is_ok());
}

#[test]
fn listing_runs_the_recovery_itself() {
    let root = TempRoot::new("listing");
    let packages = root.packages();

    // Interrupted after the swap.
    install_package(&packages, "alpha", "0.1.0", "1");
    make_backup(&packages, "alpha");
    assert_eq!(list_installed_in(&packages), vec![LISTED.to_owned()]);

    // Interrupted before the swap: the journal is written, the package is still in place.
    write_journal(&packages, "alpha", "prepared");
    assert_eq!(list_installed_in(&packages), vec![LISTED.to_owned()]);
    assert!(!packages.join(UPDATE_JOURNAL_FILE).exists());
    assert_eq!(
        read_file(&packages.join("alpha/lib.az")),
        library_source("1")
    );
}

#[test]
fn a_backup_beside_a_complete_new_version_completes_the_update() {
    let root = TempRoot::new("complete-new");
    let packages = root.packages();
    install_package(&packages, "alpha", "0.1.0", "1");
    let backup = make_backup(&packages, "alpha");
    install_package(&packages, "alpha", "0.2.0", "2");

    let recoveries = recover_installed_in(&packages);
    assert_eq!(
        action_of(&recoveries, "alpha"),
        Some(RecoveryAction::Completed)
    );
    assert!(!backup.exists());
    assert_eq!(
        read_file(&packages.join("alpha/lib.az")),
        library_source("2")
    );
    assert!(verify_installed_in(&packages, "alpha").is_ok());
}

#[test]
fn a_backup_beside_an_incomplete_new_version_puts_the_previous_one_back() {
    let root = TempRoot::new("incomplete-new");
    let packages = root.packages();
    install_package(&packages, "alpha", "0.1.0", "1");
    let backup = make_backup(&packages, "alpha");
    // Half of a clone: a file, no record of installation.
    write_file(&packages.join("alpha/lib.az"), "half written");

    let recoveries = recover_installed_in(&packages);
    assert_eq!(
        action_of(&recoveries, "alpha"),
        Some(RecoveryAction::Restored)
    );
    assert!(!backup.exists());
    assert_eq!(
        read_file(&packages.join("alpha/lib.az")),
        library_source("1")
    );
    assert!(verify_installed_in(&packages, "alpha").is_ok());
}

#[test]
fn a_journal_without_a_backup_is_discarded_and_the_package_untouched() {
    let root = TempRoot::new("journal-only");
    let packages = root.packages();
    install_package(&packages, "alpha", "0.1.0", "1");
    write_journal(&packages, "alpha", "swapped");

    let recoveries = recover_installed_in(&packages);
    assert_eq!(
        action_of(&recoveries, "alpha"),
        Some(RecoveryAction::Discarded)
    );
    assert!(!packages.join(UPDATE_JOURNAL_FILE).exists());
    assert_eq!(
        read_file(&packages.join("alpha/lib.az")),
        library_source("1")
    );
    assert!(verify_installed_in(&packages, "alpha").is_ok());
}

#[test]
fn a_journal_with_its_backup_and_no_package_puts_the_previous_one_back() {
    let root = TempRoot::new("journal-backup");
    let packages = root.packages();
    install_package(&packages, "alpha", "0.1.0", "1");
    let backup = make_backup(&packages, "alpha");
    write_journal(&packages, "alpha", "swapped");

    let recoveries = recover_installed_in(&packages);
    assert_eq!(
        action_of(&recoveries, "alpha"),
        Some(RecoveryAction::Restored)
    );
    assert!(!backup.exists());
    assert!(!packages.join(UPDATE_JOURNAL_FILE).exists());
    assert!(verify_installed_in(&packages, "alpha").is_ok());
}

#[test]
fn a_backup_of_another_package_is_recovered_by_its_own_name() {
    let root = TempRoot::new("two-packages");
    let packages = root.packages();
    install_package(&packages, "alpha", "0.1.0", "1");
    install_package(&packages, "beta", "0.1.0", "1");
    let backup_of_beta = make_backup(&packages, "beta");
    // The journal names alpha and a backup of alpha which is absent.
    write_journal(&packages, "alpha", "swapped");

    let recoveries = recover_installed_in(&packages);
    assert_eq!(
        action_of(&recoveries, "alpha"),
        Some(RecoveryAction::Discarded)
    );
    assert_eq!(
        action_of(&recoveries, "beta"),
        Some(RecoveryAction::Restored)
    );
    assert!(!backup_of_beta.exists());
    assert!(!packages.join(UPDATE_JOURNAL_FILE).exists());
    assert!(verify_installed_in(&packages, "alpha").is_ok());
    assert!(verify_installed_in(&packages, "beta").is_ok());
}

#[cfg(unix)]
#[test]
fn a_backup_is_kept_when_the_package_is_not_a_real_directory() {
    let root = TempRoot::new("symlinked-package");
    let packages = root.packages();
    install_package(&packages, "alpha", "0.1.0", "1");
    let backup = make_backup(&packages, "alpha");
    std::os::unix::fs::symlink(root.path(), packages.join("alpha")).unwrap();

    let recoveries = recover_installed_in(&packages);
    assert_eq!(
        action_of(&recoveries, "alpha"),
        Some(RecoveryAction::LeftAlone)
    );
    assert!(backup.is_dir());
    assert_eq!(read_file(&backup.join("lib.az")), library_source("1"));
}

#[test]
fn a_directory_with_the_prefix_which_is_not_a_backup_is_left_alone() {
    let root = TempRoot::new("not-a-backup");
    let packages = root.packages();
    let strange = packages.join(format!("{UPDATE_BACKUP_PREFIX}not-a-backup"));
    fs::create_dir_all(&strange).unwrap();

    assert!(recover_installed_in(&packages).is_empty());
    assert!(strange.is_dir());
}

#[test]
fn the_recovery_of_a_directory_without_a_backup_changes_nothing() {
    let root = TempRoot::new("nothing");
    assert!(recover_installed_in(&root.packages()).is_empty());
}

#[test]
fn a_finished_update_removes_the_backup_and_the_journal() {
    let root = TempRoot::new("finished");
    let packages = root.packages();
    install_package(&packages, "alpha", "0.1.0", "1");
    let (repository, _first, second) = local_repository_with_two_commits(root.path());

    let backup = begin_update_in(&packages, "alpha").unwrap();
    assert!(!packages.join("alpha").exists());
    assert!(backup.is_dir());
    let journal = read_file(&packages.join(UPDATE_JOURNAL_FILE));
    assert!(
        journal.contains(&format!(
            "backup = {}",
            backup.file_name().and_then(|name| name.to_str()).unwrap()
        )) && journal.contains("state = swapped"),
        "{journal}"
    );

    clone_local(&repository, &packages.join("alpha"));
    let source = repository.to_str().unwrap();
    install_cloned_package_in(&packages, "alpha", source).unwrap();
    finish_update_in(&packages, "alpha").unwrap();

    assert!(!backup.exists());
    assert!(!packages.join(UPDATE_JOURNAL_FILE).exists());
    assert_eq!(
        read_file(&packages.join("alpha/lib.az")),
        library_source("2")
    );
    let verified = verify_installed_in(&packages, "alpha").unwrap();
    assert_eq!(verified.commit.as_deref(), Some(second.as_str()));
    assert_eq!(list_installed_in(&packages), vec![LISTED.to_owned()]);
    assert!(finish_update_in(&packages, "alpha").is_err());
}

#[test]
fn an_aborted_update_puts_the_previous_version_back() {
    let root = TempRoot::new("aborted");
    let packages = root.packages();
    install_package(&packages, "alpha", "0.1.0", "1");

    let backup = begin_update_in(&packages, "alpha").unwrap();
    assert!(!packages.join("alpha").exists());
    abort_update_in(&packages, "alpha").unwrap();

    assert!(!backup.exists());
    assert!(!packages.join(UPDATE_JOURNAL_FILE).exists());
    assert_eq!(
        read_file(&packages.join("alpha/lib.az")),
        library_source("1")
    );
    assert!(verify_installed_in(&packages, "alpha").is_ok());
    assert!(abort_update_in(&packages, "alpha").is_err());
    assert!(begin_update_in(&packages, "not-installed").is_err());
}

#[test]
fn the_removal_of_a_package_whose_update_was_interrupted_removes_the_whole_of_it() {
    let root = TempRoot::new("removal");
    let packages = root.packages();
    install_package(&packages, "alpha", "0.1.0", "1");
    install_package(&packages, "beta", "0.1.0", "1");
    let backup = make_backup(&packages, "alpha");
    write_journal(&packages, "alpha", "swapped");

    assert_eq!(
        remove_package_in(&packages, "alpha").unwrap(),
        "removed alpha"
    );
    assert!(!backup.exists());
    assert!(!packages.join(UPDATE_JOURNAL_FILE).exists());
    assert_eq!(
        list_installed_in(&packages),
        vec!["beta v0.1.0 — a package of the tests".to_owned()]
    );
    let error = remove_package_in(&packages, "alpha").unwrap_err();
    assert!(error.contains("is not installed"), "{error}");
}
