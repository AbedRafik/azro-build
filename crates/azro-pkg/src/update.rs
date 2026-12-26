//! The update of an installed package as a transaction which an interruption
//! cannot leave half done, and the recovery of an interrupted one.
//!
//! The transaction has a journal, [`UPDATE_JOURNAL_FILE`] in the packages
//! directory, written before the previous version is moved to its backup.
//! The installation which follows completes the transaction. When the process
//! dies in between, [`recover_installed_in`] brings the file system to one of
//! the two whole states: the previous version is put back when the new one was
//! not completely installed, and the backup is removed when the new one is in
//! place and verifies. A backup is never deleted while the directory of the
//! package is absent.
//!
//! A backup is a directory of the packages directory whose name starts with
//! [`crate::UPDATE_BACKUP_PREFIX`] and ends with the name of the package, the
//! identifier of the process and a counter. A backup without a journal (left
//! by an update which does not write one) is recovered by the same rules.
//!
//! The journal has one owner at a time. A caller which runs an update itself
//! begins the transaction with [`begin_update_in`], installs the new version
//! with [`crate::install_update_in`] (or with [`crate::install_cloned_package_in`]
//! on a tree it obtained by another way) and ends it with [`finish_update_in`]
//! or [`abort_update_in`]: none of these installations writes or removes the
//! journal. [`crate::install_from_git`] is the installation which ends the
//! transaction itself when it finds one for the package. The two ways are
//! never mixed: after `install_from_git`, there is nothing left to finish or
//! to abort. The recovery ([`recover_installed_in`]) resolves a transaction
//! which was left open, whoever began it.

use std::ffi::OsStr;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};

use crate::integrity::verify_installed_in;
use crate::{UPDATE_BACKUP_PREFIX, validate_pkg_name};

/// The journal of the update in progress, in the packages directory.
pub const UPDATE_JOURNAL_FILE: &str = ".azro-update.journal";

const JOURNAL_TEMPORARY_FILE: &str = ".azro-update.journal.tmp";

/// The largest journal the library reads.
const MAX_JOURNAL_BYTES: u64 = 4096;

/// The state of the transaction of an update.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UpdateState {
    /// The journal is written; the previous version is still in place.
    Prepared,
    /// The previous version was moved to its backup; the new one is not in place.
    Swapped,
    /// The new version is in place; the backup has not been removed yet.
    Installed,
}

impl UpdateState {
    fn as_str(self) -> &'static str {
        match self {
            UpdateState::Prepared => "prepared",
            UpdateState::Swapped => "swapped",
            UpdateState::Installed => "installed",
        }
    }

    fn parse(text: &str) -> Option<Self> {
        match text {
            "prepared" => Some(UpdateState::Prepared),
            "swapped" => Some(UpdateState::Swapped),
            "installed" => Some(UpdateState::Installed),
            _ => None,
        }
    }
}

/// The content of the journal of an update.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UpdateJournal {
    /// The package being updated.
    pub package: String,
    /// The name of the directory of the backup, in the packages directory.
    pub backup: String,
    /// The state of the transaction.
    pub state: UpdateState,
}

impl UpdateJournal {
    /// Parse the text of a journal: lines `key = value`, with the keys
    /// `package`, `backup` and `state`.
    pub fn parse(text: &str) -> Result<Self, String> {
        let mut package = None;
        let mut backup = None;
        let mut state = None;
        for (index, raw) in text.lines().enumerate() {
            let line = raw.trim();
            if line.is_empty() {
                continue;
            }
            let Some((key, value)) = line.split_once(" = ") else {
                return Err(format!("line {} is not `key = value`", index + 1));
            };
            let slot: &mut Option<String> = match key {
                "package" => &mut package,
                "backup" => &mut backup,
                "state" => &mut state,
                other => {
                    return Err(format!(
                        "line {} names the unknown key `{other}`",
                        index + 1
                    ));
                }
            };
            if slot.replace(value.to_owned()).is_some() {
                return Err(format!("line {} repeats the key `{key}`", index + 1));
            }
        }
        let package = package.ok_or_else(|| "the package is missing".to_owned())?;
        validate_pkg_name(&package)?;
        let backup = backup.ok_or_else(|| "the backup is missing".to_owned())?;
        if backup_package(&backup).as_deref() != Some(package.as_str()) {
            return Err("the backup does not belong to the package".to_owned());
        }
        let state = state
            .and_then(|state| UpdateState::parse(&state))
            .ok_or_else(|| "the state is missing or unknown".to_owned())?;
        Ok(Self {
            package,
            backup,
            state,
        })
    }

    fn text(&self) -> String {
        format!(
            "package = {}\nbackup = {}\nstate = {}\n",
            self.package,
            self.backup,
            self.state.as_str()
        )
    }
}

fn journal_path(root: &Path) -> PathBuf {
    root.join(UPDATE_JOURNAL_FILE)
}

fn read_journal(root: &Path) -> Result<Option<UpdateJournal>, String> {
    let path = journal_path(root);
    let metadata = match fs::symlink_metadata(&path) {
        Ok(metadata) => metadata,
        Err(error) if error.kind() == io::ErrorKind::NotFound => return Ok(None),
        Err(error) => return Err(format!("{} cannot be inspected: {error}", path.display())),
    };
    if !metadata.file_type().is_file() {
        return Err(format!("{} is not a regular file", path.display()));
    }
    if metadata.len() > MAX_JOURNAL_BYTES {
        return Err(format!(
            "{} is larger than {MAX_JOURNAL_BYTES} bytes",
            path.display()
        ));
    }
    let content = fs::read_to_string(&path)
        .map_err(|error| format!("{} cannot be read: {error}", path.display()))?;
    UpdateJournal::parse(&content).map(Some)
}

/// Write the journal through a temporary file and a rename, so that it is
/// either the previous one or the new one, never a part of either.
fn write_journal(root: &Path, journal: &UpdateJournal) -> io::Result<()> {
    let temporary = root.join(JOURNAL_TEMPORARY_FILE);
    fs::write(&temporary, journal.text())?;
    fs::rename(&temporary, journal_path(root))
}

fn remove_journal(root: &Path) -> io::Result<()> {
    match fs::remove_file(journal_path(root)) {
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(()),
        other => other,
    }
}

// =========================================================================
// Backups
// =========================================================================

/// The start of the names of the backups of a package.
pub fn backup_prefix(package: &str) -> String {
    format!("{UPDATE_BACKUP_PREFIX}{package}-")
}

/// The package a directory of the packages directory is a backup of, when its
/// name has the shape of a backup name.
pub fn backup_package(directory_name: &str) -> Option<String> {
    let rest = directory_name.strip_prefix(UPDATE_BACKUP_PREFIX)?;
    let (body, counter) = rest.rsplit_once('-')?;
    if counter.is_empty() || !counter.bytes().all(|byte| byte.is_ascii_digit()) {
        return None;
    }
    let (package, process) = body.rsplit_once('-')?;
    if process.is_empty() || !process.bytes().all(|byte| byte.is_ascii_digit()) {
        return None;
    }
    validate_pkg_name(package).ok()?;
    Some(package.to_owned())
}

fn new_backup_name(root: &Path, package: &str) -> String {
    let prefix = backup_prefix(package);
    let process = std::process::id();
    (0u32..)
        .map(|counter| format!("{prefix}{process}-{counter}"))
        .find(|name| fs::symlink_metadata(root.join(name)).is_err())
        .unwrap_or_else(|| format!("{prefix}{process}-overflow"))
}

/// The backups of the packages directory which are real directories.
fn find_backups(root: &Path) -> Vec<(String, PathBuf)> {
    let mut backups = Vec::new();
    let Ok(entries) = fs::read_dir(root) else {
        return backups;
    };
    for entry in entries.flatten() {
        let name = entry.file_name();
        let Some(name) = name.to_str() else {
            continue;
        };
        let Some(package) = backup_package(name) else {
            continue;
        };
        if fs::symlink_metadata(entry.path()).is_ok_and(|metadata| metadata.is_dir()) {
            backups.push((package, entry.path()));
        }
    }
    backups.sort_by(|left, right| left.1.file_name().cmp(&right.1.file_name()));
    backups
}

// =========================================================================
// Recovery
// =========================================================================

/// What the recovery did for a package.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RecoveryAction {
    /// The previous version was put back; the new one was not completely installed.
    Restored,
    /// The new version is in place and verified; its backup was removed.
    Completed,
    /// A journal without a backup was removed; the package itself did not change.
    Discarded,
    /// Nothing was changed: the state is not one the library resolves by itself.
    LeftAlone,
}

/// The recovery of one package.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Recovery {
    /// The package, or an empty name for a journal which could not be read.
    pub package: String,
    /// What was done.
    pub action: RecoveryAction,
    /// Why, and where.
    pub detail: String,
}

/// Recover the updates interrupted under `packages_root`: the one named by
/// the journal, and every backup, with or without a journal.
pub fn recover_installed_in(packages_root: &Path) -> Vec<Recovery> {
    recover_all(packages_root, None)
}

/// [`recover_installed_in`] for the package `package` only.
pub fn recover_package_in(packages_root: &Path, package: &str) -> Vec<Recovery> {
    let Ok(root) = packages_root.canonicalize() else {
        return Vec::new();
    };
    recover_one(&root, package)
}

fn recover_all(packages_root: &Path, skip: Option<&str>) -> Vec<Recovery> {
    let mut recoveries = Vec::new();
    let Ok(root) = packages_root.canonicalize() else {
        return recoveries;
    };
    let journal = match read_journal(&root) {
        Ok(journal) => journal,
        Err(error) => {
            // A journal which cannot be understood carries nothing to recover.
            let removed = remove_journal(&root).is_ok();
            recoveries.push(Recovery {
                package: String::new(),
                action: if removed {
                    RecoveryAction::Discarded
                } else {
                    RecoveryAction::LeftAlone
                },
                detail: format!(
                    "the journal of an update could not be read ({error}) and was {}",
                    if removed { "removed" } else { "left in place" }
                ),
            });
            None
        }
    };
    let mut packages: Vec<String> = find_backups(&root)
        .into_iter()
        .map(|(package, _)| package)
        .collect();
    if let Some(journal) = &journal {
        packages.push(journal.package.clone());
    }
    packages.sort();
    packages.dedup();
    for package in packages {
        if skip == Some(package.as_str()) {
            continue;
        }
        recoveries.extend(recover_one(&root, &package));
    }
    recoveries
}

fn recover_one(root: &Path, package: &str) -> Vec<Recovery> {
    let mut recoveries = Vec::new();
    let journal = read_journal(root)
        .ok()
        .flatten()
        .filter(|journal| journal.package == package);
    let mut backups: Vec<PathBuf> = find_backups(root)
        .into_iter()
        .filter(|(owner, _)| owner == package)
        .map(|(_, path)| path)
        .collect();
    if let Some(journal) = &journal {
        // The backup the journal names is handled first.
        let named = OsStr::new(&journal.backup);
        backups.sort_by_key(|path| path.file_name().is_some_and(|name| name != named));
    }
    let Some(backup) = backups.first().cloned() else {
        if journal.is_some() {
            // A journal without a backup is stale: the update never reached
            // its backup, or the backup was already resolved.
            recoveries.push(match remove_journal(root) {
                Ok(()) => Recovery {
                    package: package.to_owned(),
                    action: RecoveryAction::Discarded,
                    detail: "the journal named a backup which is absent; the journal was removed"
                        .to_owned(),
                },
                Err(error) => Recovery {
                    package: package.to_owned(),
                    action: RecoveryAction::LeftAlone,
                    detail: format!(
                        "the journal named a backup which is absent and could not be removed: {error}"
                    ),
                },
            });
        }
        return recoveries;
    };

    let package_dir = root.join(package);
    let attempt: Result<(RecoveryAction, String), io::Error> =
        match fs::symlink_metadata(&package_dir) {
            Err(error) if error.kind() == io::ErrorKind::NotFound => {
                // The new version was not installed: the previous one is put back.
                fs::rename(&backup, &package_dir)
                    .and_then(|()| remove_journal(root))
                    .map(|()| {
                        (
                            RecoveryAction::Restored,
                            "the new version was not installed; the previous one was put back"
                                .to_owned(),
                        )
                    })
            }
            Ok(metadata) if metadata.is_dir() => match verify_installed_in(root, package) {
                Ok(_) => fs::remove_dir_all(&backup)
                    .and_then(|()| remove_journal(root))
                    .map(|()| {
                        (
                            RecoveryAction::Completed,
                            "the new version is in place and verifies; the backup was removed"
                                .to_owned(),
                        )
                    }),
                Err(error) => fs::remove_dir_all(&package_dir)
                    .and_then(|()| fs::rename(&backup, &package_dir))
                    .and_then(|()| remove_journal(root))
                    .map(|()| {
                        (
                            RecoveryAction::Restored,
                            format!(
                                "the package in place was not a complete installation ({error}); it was discarded and the previous one put back"
                            ),
                        )
                    }),
            },
            Ok(_) => Ok((
                RecoveryAction::LeftAlone,
                format!(
                    "{} is not a real directory; the backup was kept",
                    package_dir.display()
                ),
            )),
            Err(error) => Ok((
                RecoveryAction::LeftAlone,
                format!(
                    "{} cannot be inspected: {error}; the backup was kept",
                    package_dir.display()
                ),
            )),
        };
    let (action, detail) = attempt.unwrap_or_else(|error| {
        (
            RecoveryAction::LeftAlone,
            format!("the backup was kept: {error}"),
        )
    });
    recoveries.push(Recovery {
        package: package.to_owned(),
        action,
        detail,
    });
    for other in backups.iter().skip(1) {
        recoveries.push(Recovery {
            package: package.to_owned(),
            action: RecoveryAction::LeftAlone,
            detail: format!(
                "another backup of this package remains in {}",
                other.display()
            ),
        });
    }
    recoveries
}

/// Prepare the installation of `package` under `packages_root`, which may be
/// the installation of an update in progress.
///
/// The updates of the other packages are recovered. When a journal names this
/// package, the installation completes that transaction: the previous version
/// stays in its backup, an incomplete directory of the package is discarded,
/// and the path of the backup is returned. Without a journal, the rules of
/// [`recover_installed_in`] apply: a backup of this package is put back before
/// the installation sees the destination.
pub(crate) fn prepare_install_slot(
    packages_root: &Path,
    package: &str,
) -> Result<Option<PathBuf>, String> {
    let root = packages_root
        .canonicalize()
        .map_err(|error| format!("cannot canonicalize packages directory: {error}"))?;
    recover_all(&root, Some(package));
    let Some(journal) = read_journal(&root)?.filter(|journal| journal.package == package) else {
        recover_one(&root, package);
        return Ok(None);
    };
    let backup = root.join(&journal.backup);
    let metadata = match fs::symlink_metadata(&backup) {
        Ok(metadata) => metadata,
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            remove_journal(&root)
                .map_err(|error| format!("cannot remove the journal of the update: {error}"))?;
            return Ok(None);
        }
        Err(error) => return Err(format!("cannot inspect the backup of the update: {error}")),
    };
    if !metadata.is_dir() {
        return Err(format!(
            "the backup of the update is not a real directory: {}",
            backup.display()
        ));
    }
    let package_dir = root.join(package);
    match fs::symlink_metadata(&package_dir) {
        Err(error) if error.kind() == io::ErrorKind::NotFound => Ok(Some(backup)),
        Ok(package_metadata) if package_metadata.is_dir() => {
            match verify_installed_in(&root, package) {
                Ok(_) => {
                    complete_install(&root, package, &backup).map_err(|error| error.to_string())?;
                    Ok(None)
                }
                Err(_) => {
                    fs::remove_dir_all(&package_dir).map_err(|error| {
                        format!("cannot discard the incomplete package: {error}")
                    })?;
                    Ok(Some(backup))
                }
            }
        }
        Ok(_) => Err(format!(
            "the package path is not a real directory: {}",
            package_dir.display()
        )),
        Err(error) => Err(format!("cannot inspect the package destination: {error}")),
    }
}

/// End the transaction of an update: the journal says that the new version is
/// installed, then the backup and the journal are removed.
pub(crate) fn complete_install(root: &Path, package: &str, backup: &Path) -> io::Result<()> {
    if let Some(mut journal) = read_journal(root)
        .ok()
        .flatten()
        .filter(|journal| journal.package == package)
    {
        journal.state = UpdateState::Installed;
        write_journal(root, &journal)?;
    }
    match fs::symlink_metadata(backup) {
        Ok(metadata) if metadata.is_dir() => fs::remove_dir_all(backup)?,
        Ok(_) => return Err(io::Error::other("the backup is not a real directory")),
        Err(error) if error.kind() == io::ErrorKind::NotFound => {}
        Err(error) => return Err(error),
    }
    remove_journal(root)
}

// =========================================================================
// The transaction seen by the caller
// =========================================================================

/// Start the update of the package `name` installed under `packages_root`:
/// write the journal, then move the package to its backup. The caller then
/// installs the new version ([`crate::install_update_in`]) and ends the
/// transaction with [`finish_update_in`] or [`abort_update_in`]; the result
/// is the path of the backup. An update which was interrupted is recovered
/// first, and a journal which remains after that blocks the new transaction.
pub fn begin_update_in(packages_root: &Path, name: &str) -> Result<PathBuf, String> {
    let package_dir = crate::installed_package_dir_in(packages_root, name)?;
    let root = packages_root
        .canonicalize()
        .map_err(|error| format!("cannot canonicalize packages directory: {error}"))?;
    recover_all(&root, None);
    if let Some(journal) = read_journal(&root)? {
        return Err(format!(
            "an interrupted update of '{}' is not resolved; no other update can start",
            journal.package
        ));
    }
    if find_backups(&root).iter().any(|(owner, _)| owner == name) {
        return Err(format!(
            "a backup of '{name}' remains in the packages directory; resolve it before updating the package"
        ));
    }
    let backup_name = new_backup_name(&root, name);
    let backup = root.join(&backup_name);
    let journal = UpdateJournal {
        package: name.to_owned(),
        backup: backup_name,
        state: UpdateState::Prepared,
    };
    write_journal(&root, &journal)
        .map_err(|error| format!("cannot write the journal of the update: {error}"))?;
    if let Err(error) = fs::rename(&package_dir, &backup) {
        let _ = remove_journal(&root);
        return Err(format!("cannot move the package to its backup: {error}"));
    }
    let journal = UpdateJournal {
        state: UpdateState::Swapped,
        ..journal
    };
    if let Err(error) = write_journal(&root, &journal) {
        // The package is in its backup and the journal still says `prepared`:
        // the package is put back and the journal removed.
        let _ = fs::rename(&backup, &package_dir);
        let _ = remove_journal(&root);
        return Err(format!("cannot write the journal of the update: {error}"));
    }
    Ok(backup)
}

/// End the update of the package `name` under `packages_root` after its new
/// version was installed by the caller (with [`crate::install_update_in`], or
/// with [`crate::install_cloned_package_in`] on a tree obtained by another
/// way): the backup and the journal are removed.
///
/// The error says that no update is in progress when no journal names the
/// package: none was begun, or [`crate::install_from_git`] ended it already.
pub fn finish_update_in(packages_root: &Path, name: &str) -> Result<(), String> {
    let root = packages_root
        .canonicalize()
        .map_err(|error| format!("cannot canonicalize packages directory: {error}"))?;
    let journal = read_journal(&root)?
        .filter(|journal| journal.package == name)
        .ok_or_else(|| format!("no update of '{name}' is in progress"))?;
    complete_install(&root, name, &root.join(&journal.backup))
        .map_err(|error| format!("cannot finish the update of '{name}': {error}"))
}

/// Abort the update of the package `name` under `packages_root`: the previous
/// version is put back and the journal removed. The caller calls it after the
/// installation of the new version failed ([`crate::install_update_in`]).
///
/// The error says that no update is in progress when no journal names the
/// package: none was begun, or [`crate::install_from_git`] put the previous
/// version back already.
pub fn abort_update_in(packages_root: &Path, name: &str) -> Result<(), String> {
    let root = packages_root
        .canonicalize()
        .map_err(|error| format!("cannot canonicalize packages directory: {error}"))?;
    let recoveries = recover_one(&root, name);
    match recoveries.first() {
        Some(Recovery {
            action: RecoveryAction::LeftAlone,
            detail,
            ..
        }) => Err(format!(
            "the previous version of '{name}' was not restored: {detail}"
        )),
        Some(_) => Ok(()),
        None => Err(format!("no update of '{name}' is in progress")),
    }
}

/// Recover the updates interrupted in the packages directory (see
/// [`recover_installed_in`]).
pub fn recover_installed() -> Vec<Recovery> {
    recover_installed_in(&crate::packages_dir())
}

/// [`begin_update_in`] in the packages directory.
pub fn begin_update(name: &str) -> Result<PathBuf, String> {
    begin_update_in(&crate::packages_dir(), name)
}

/// [`finish_update_in`] in the packages directory.
pub fn finish_update(name: &str) -> Result<(), String> {
    finish_update_in(&crate::packages_dir(), name)
}

/// [`abort_update_in`] in the packages directory.
pub fn abort_update(name: &str) -> Result<(), String> {
    abort_update_in(&crate::packages_dir(), name)
}
