//! Integrity of an installed package.
//!
//! An installation records, in `.azro-source` at the root of the package, the
//! source it was taken from, the commit the repository resolved (when the
//! library could read it) and a digest of the content of the package.
//! [`verify_installed`] reads that record, recomputes the digest from the
//! files on the disk and fails closed: a missing record, a record which cannot
//! be read and a content which differs from the record are errors, never
//! warnings.
//!
//! The digest is SHA-256 (FIPS 180-4), written in this crate because the
//! workspace holds no crate of cryptography. It binds the installed tree to
//! the record: it detects a change of the content after the installation. It
//! does not authenticate the publisher: whoever can write the files of the
//! package can write its record as well.

use std::fs;
use std::io::{self, Read, Write};
use std::path::{Component, Path, PathBuf};

use crate::{read_package_meta, sanitize_package_source_url};

/// The file which records the installation of a package, at its root.
pub const INSTALL_RECORD_FILE: &str = ".azro-source";

/// The largest record of installation the library reads.
pub const MAX_INSTALL_RECORD_BYTES: u64 = 4096;

// =========================================================================
// SHA-256
// =========================================================================

const ROUND_CONSTANTS: [u32; 64] = [
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
];

const INITIAL_STATE: [u32; 8] = [
    0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
];

/// SHA-256, as specified by FIPS 180-4: fed with [`Sha256::update`], closed
/// with [`Sha256::finish`].
#[derive(Clone)]
pub struct Sha256 {
    state: [u32; 8],
    block: [u8; 64],
    filled: usize,
    length: u64,
}

impl Sha256 {
    pub fn new() -> Self {
        Self {
            state: INITIAL_STATE,
            block: [0; 64],
            filled: 0,
            length: 0,
        }
    }

    /// Absorb `data`. Any split of one input into calls of `update` gives the
    /// same digest as one call.
    pub fn update(&mut self, mut data: &[u8]) {
        self.length = self.length.wrapping_add(data.len() as u64);
        if self.filled > 0 {
            let take = (64 - self.filled).min(data.len());
            self.block[self.filled..self.filled + take].copy_from_slice(&data[..take]);
            self.filled += take;
            data = &data[take..];
            if self.filled == 64 {
                self.compress();
            }
        }
        while data.len() >= 64 {
            self.block.copy_from_slice(&data[..64]);
            self.compress();
            data = &data[64..];
        }
        if !data.is_empty() {
            self.block[..data.len()].copy_from_slice(data);
            self.filled = data.len();
        }
    }

    /// Append the padding and the length, and return the digest.
    pub fn finish(mut self) -> [u8; 32] {
        let bit_length = self.length.wrapping_mul(8);
        self.update(&[0x80]);
        while self.filled != 56 {
            self.update(&[0]);
        }
        self.update(&bit_length.to_be_bytes());
        let mut digest = [0u8; 32];
        for (index, word) in self.state.iter().enumerate() {
            digest[index * 4..index * 4 + 4].copy_from_slice(&word.to_be_bytes());
        }
        digest
    }

    fn compress(&mut self) {
        let mut schedule = [0u32; 64];
        for (index, word) in schedule.iter_mut().enumerate().take(16) {
            *word = u32::from_be_bytes([
                self.block[index * 4],
                self.block[index * 4 + 1],
                self.block[index * 4 + 2],
                self.block[index * 4 + 3],
            ]);
        }
        for index in 16..64 {
            let s0 = schedule[index - 15].rotate_right(7)
                ^ schedule[index - 15].rotate_right(18)
                ^ (schedule[index - 15] >> 3);
            let s1 = schedule[index - 2].rotate_right(17)
                ^ schedule[index - 2].rotate_right(19)
                ^ (schedule[index - 2] >> 10);
            schedule[index] = schedule[index - 16]
                .wrapping_add(s0)
                .wrapping_add(schedule[index - 7])
                .wrapping_add(s1);
        }

        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = self.state;
        for index in 0..64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let choose = (e & f) ^ (!e & g);
            let temp1 = h
                .wrapping_add(s1)
                .wrapping_add(choose)
                .wrapping_add(ROUND_CONSTANTS[index])
                .wrapping_add(schedule[index]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let majority = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(majority);
            h = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
        }
        self.state[0] = self.state[0].wrapping_add(a);
        self.state[1] = self.state[1].wrapping_add(b);
        self.state[2] = self.state[2].wrapping_add(c);
        self.state[3] = self.state[3].wrapping_add(d);
        self.state[4] = self.state[4].wrapping_add(e);
        self.state[5] = self.state[5].wrapping_add(f);
        self.state[6] = self.state[6].wrapping_add(g);
        self.state[7] = self.state[7].wrapping_add(h);
        self.filled = 0;
    }
}

impl Default for Sha256 {
    fn default() -> Self {
        Self::new()
    }
}

/// The SHA-256 of `data`, as 64 lowercase hexadecimal digits.
pub fn sha256_hex(data: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(data);
    hex(&hasher.finish())
}

fn hex(bytes: &[u8]) -> String {
    let mut text = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        text.push_str(&format!("{byte:02x}"));
    }
    text
}

fn is_lower_hex(text: &str, lengths: &[usize]) -> bool {
    lengths.contains(&text.len())
        && text
            .bytes()
            .all(|byte| matches!(byte, b'0'..=b'9' | b'a'..=b'f'))
}

// =========================================================================
// Digest of the content of a package
// =========================================================================

/// The bytes hashed for the path of an entry, in the form of the package:
/// the names of its components, from the root of the package, joined by `/`.
///
/// The form is the same on every system. A path built with the separator of
/// the system (`a\c.txt` on Windows) gives the bytes of `a/c.txt`, and the
/// digest of a package does not depend on the system which computes it. The
/// path must be relative to the root of the package: a prefix (`C:`, `\\?\`),
/// a root (`/`) and a parent directory (`..`) are refused, since the digest
/// must not depend on the place of the package on the disk. On a system
/// where the backslash is an ordinary character of a name, a name which
/// holds one is one name: its bytes are hashed as they are.
pub fn package_path_bytes(relative: &Path) -> Result<Vec<u8>, String> {
    let mut bytes = Vec::new();
    for component in relative.components() {
        match component {
            Component::Normal(name) => {
                if !bytes.is_empty() {
                    bytes.push(b'/');
                }
                bytes.extend_from_slice(name.as_encoded_bytes());
            }
            Component::CurDir => {}
            Component::ParentDir => {
                return Err(format!(
                    "{} leaves the package: a parent directory is not hashed",
                    relative.display()
                ));
            }
            Component::RootDir | Component::Prefix(_) => {
                return Err(format!(
                    "{} is not relative to the root of the package",
                    relative.display()
                ));
            }
        }
    }
    Ok(bytes)
}

/// The digest of the content of `package_dir`.
///
/// Every entry of the tree is hashed in the sorted order of the bytes of its
/// relative path in the form of the package ([`package_path_bytes`]: the
/// names joined by `/`, with no prefix and no root, so that the order and the
/// bytes are the same on every system): a tag (`F` for a file, `L` for a
/// symbolic link), the bytes of that path, one zero byte, the length of the
/// content as a 64-bit little-endian integer, and the content itself (the
/// target for a link). The Git directory of the clone and the record of the
/// installation are left out. A package without a file has the digest of an
/// empty input. An entry of another kind (a socket, a device) is an error.
///
/// The content is hashed as it is on the disk: a checkout which converts the
/// ends of lines gives another digest than the one of another system. The
/// record of the installation is written on the system which installs, so
/// its verification stays consistent.
pub fn content_digest(package_dir: &Path) -> Result<String, String> {
    let entries = collect_entries(package_dir)?;
    let mut hasher = Sha256::new();
    for (path_bytes, relative, file_type) in entries {
        let path = package_dir.join(&relative);
        let link = file_type.is_symlink();
        hasher.update(&[if link { b'L' } else { b'F' }]);
        hasher.update(&path_bytes);
        hasher.update(&[0]);
        if link {
            let target = fs::read_link(&path)
                .map_err(|error| format!("{} cannot be read: {error}", path.display()))?;
            let bytes = target.as_os_str().as_encoded_bytes();
            hasher.update(&(bytes.len() as u64).to_le_bytes());
            hasher.update(bytes);
        } else {
            hash_file(&mut hasher, &path)?;
        }
    }
    Ok(hex(&hasher.finish()))
}

/// The entries of the tree of `package_dir`: the bytes of the relative path
/// in the form of the package, that path as the system writes it, and the
/// kind of the entry. The order is that of the bytes, so that it is the same
/// on every system.
fn collect_entries(package_dir: &Path) -> Result<Vec<(Vec<u8>, PathBuf, fs::FileType)>, String> {
    let mut entries = Vec::new();
    let mut pending = vec![(PathBuf::new(), package_dir.to_path_buf())];
    while let Some((relative, directory)) = pending.pop() {
        let children = fs::read_dir(&directory)
            .map_err(|error| format!("{} cannot be read: {error}", directory.display()))?;
        for child in children {
            let child = child
                .map_err(|error| format!("{} cannot be read: {error}", directory.display()))?;
            let name = child.file_name();
            if relative.as_os_str().is_empty() && (name == ".git" || name == INSTALL_RECORD_FILE) {
                continue;
            }
            let child_relative = relative.join(&name);
            let file_type = match fs::symlink_metadata(child.path()) {
                Ok(metadata) => metadata.file_type(),
                Err(error) => {
                    return Err(format!(
                        "{} cannot be read: {error}",
                        child.path().display()
                    ));
                }
            };
            if file_type.is_dir() {
                pending.push((child_relative, child.path()));
            } else if file_type.is_file() || file_type.is_symlink() {
                entries.push((child_relative, file_type));
            } else {
                return Err(format!(
                    "{} is neither a file nor a symbolic link",
                    child.path().display()
                ));
            }
        }
    }
    let mut keyed = Vec::with_capacity(entries.len());
    for (relative, file_type) in entries {
        let path_bytes = package_path_bytes(&relative)?;
        keyed.push((path_bytes, relative, file_type));
    }
    // The order is that of the bytes in the form of the package, never that
    // of the separator of the system: `a/c.txt` sorts before `a0.txt` on
    // every system.
    keyed.sort_by(|left, right| left.0.cmp(&right.0));
    Ok(keyed)
}

fn hash_file(hasher: &mut Sha256, path: &Path) -> Result<(), String> {
    let describe = |error: io::Error| format!("{} cannot be read: {error}", path.display());
    let mut file = fs::File::open(path).map_err(describe)?;
    let length = file.metadata().map_err(describe)?.len();
    hasher.update(&length.to_le_bytes());
    let mut buffer = vec![0u8; 65536];
    let mut hashed: u64 = 0;
    loop {
        let read = file.read(&mut buffer).map_err(describe)?;
        if read == 0 {
            break;
        }
        hashed = hashed.wrapping_add(read as u64);
        hasher.update(&buffer[..read]);
    }
    if hashed != length {
        return Err(format!(
            "{} changed while it was being read",
            path.display()
        ));
    }
    Ok(())
}

// =========================================================================
// The record of the installation
// =========================================================================

/// The record of an installation, kept in [`INSTALL_RECORD_FILE`].
///
/// The source is the remote the package was taken from, without credentials,
/// query or fragment. The commit is the one the repository resolved at the
/// installation, and is absent when the library could not read it: a commit
/// which was not read is never written. The digest is that of
/// [`content_digest`] at the end of the installation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InstallRecord {
    pub source: String,
    pub commit: Option<String>,
    pub digest: String,
}

impl InstallRecord {
    /// Parse the text of a record: lines `key = value`, with the keys
    /// `source`, `commit` and `digest`. An unknown key, a repeated key and a
    /// value of the wrong shape make the record unreadable.
    pub fn parse(text: &str) -> Result<Self, String> {
        let mut source = None;
        let mut commit = None;
        let mut digest = None;
        for (index, raw) in text.lines().enumerate() {
            let line = raw.trim();
            if line.is_empty() {
                continue;
            }
            let Some((key, value)) = line.split_once(" = ") else {
                return Err(format!("line {} is not `key = value`", index + 1));
            };
            let slot = match key {
                "source" => &mut source,
                "commit" => &mut commit,
                "digest" => &mut digest,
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
        let source = source.ok_or_else(|| "the source is missing".to_owned())?;
        if source.is_empty() {
            return Err("the source is empty".to_owned());
        }
        if let Some(commit) = &commit
            && !is_lower_hex(commit, &[40, 64])
        {
            return Err("the commit is not a commit identifier".to_owned());
        }
        let digest = digest.ok_or_else(|| "the digest is missing".to_owned())?;
        let digest = digest
            .strip_prefix("sha256:")
            .ok_or_else(|| "the digest does not name sha256".to_owned())?;
        if !is_lower_hex(digest, &[64]) {
            return Err("the digest is not a SHA-256 digest".to_owned());
        }
        Ok(Self {
            source,
            commit,
            digest: digest.to_owned(),
        })
    }

    /// The text of the record, as it is written in the package.
    pub fn to_text(&self) -> String {
        let mut text = format!("source = {}\n", self.source);
        if let Some(commit) = &self.commit {
            text.push_str(&format!("commit = {commit}\n"));
        }
        text.push_str(&format!("digest = sha256:{}\n", self.digest));
        text
    }
}

/// Why a record could not be obtained.
#[derive(Debug)]
pub(crate) enum RecordError {
    /// The package has no record of its installation.
    Missing,
    /// The record exists and cannot be read or understood.
    Unreadable(String),
}

pub(crate) fn read_install_record(package_dir: &Path) -> Result<InstallRecord, RecordError> {
    let path = package_dir.join(INSTALL_RECORD_FILE);
    let metadata = fs::symlink_metadata(&path).map_err(|error| match error.kind() {
        io::ErrorKind::NotFound => RecordError::Missing,
        _ => RecordError::Unreadable(format!("{} cannot be inspected: {error}", path.display())),
    })?;
    if !metadata.file_type().is_file() {
        return Err(RecordError::Unreadable(format!(
            "{} is not a regular file",
            path.display()
        )));
    }
    if metadata.len() > MAX_INSTALL_RECORD_BYTES {
        return Err(RecordError::Unreadable(format!(
            "{} is larger than {} bytes",
            path.display(),
            MAX_INSTALL_RECORD_BYTES
        )));
    }
    let mut content = String::new();
    let read = fs::File::open(&path).and_then(|file| {
        file.take(MAX_INSTALL_RECORD_BYTES + 1)
            .read_to_string(&mut content)
    });
    read.map_err(|error| {
        RecordError::Unreadable(format!("{} cannot be read: {error}", path.display()))
    })?;
    InstallRecord::parse(&content).map_err(RecordError::Unreadable)
}

// =========================================================================
// The end of an installation
// =========================================================================

/// Run Git in a clone without the configuration of the user and of the
/// system, without a prompt and without a hook.
fn hardened_git(null_device: &'static str) -> std::process::Command {
    let mut command = std::process::Command::new("git");
    command
        .env_remove("GIT_SSL_NO_VERIFY")
        .env_remove("GIT_SSL_CAINFO")
        .env_remove("GIT_SSL_CAPATH")
        .env_remove("GIT_CONFIG_PARAMETERS")
        .env_remove("GIT_CONFIG_SYSTEM")
        .env_remove("GIT_DIR")
        .env_remove("GIT_WORK_TREE")
        .env_remove("GIT_INDEX_FILE")
        .env_remove("GIT_OBJECT_DIRECTORY")
        .env_remove("GIT_ALTERNATE_OBJECT_DIRECTORIES")
        .env_remove("GIT_COMMON_DIR")
        .env_remove("GIT_ASKPASS")
        .env_remove("SSH_ASKPASS")
        .env_remove("GIT_SSH")
        .env_remove("GIT_SSH_COMMAND")
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env("GIT_CONFIG_GLOBAL", null_device)
        .env("GIT_TERMINAL_PROMPT", "0")
        .env("GIT_CONFIG_COUNT", "1")
        .env("GIT_CONFIG_KEY_0", "core.hooksPath")
        .env("GIT_CONFIG_VALUE_0", null_device);
    command
}

/// The commit a clone resolved, read from its `HEAD`. `None` when Git cannot
/// be run or does not answer a commit identifier.
fn read_clone_commit(clone_dir: &Path) -> Option<String> {
    let null_device = if cfg!(windows) { "NUL" } else { "/dev/null" };
    let output = hardened_git(null_device)
        .args(["rev-parse", "--verify", "HEAD"])
        .current_dir(clone_dir)
        .output()
        .ok()?;
    if !output.status.success() {
        return None;
    }
    let commit = String::from_utf8(output.stdout).ok()?;
    let commit = commit.trim();
    is_lower_hex(commit, &[40, 64]).then(|| commit.to_owned())
}

/// Complete the installation of a repository already present in the directory
/// of the package `pkg_name` under `packages_root`.
///
/// [`crate::install_from_git`] calls this on the directory it cloned. A caller
/// which obtains the tree by another way (a local repository, an offline
/// mirror) calls it directly; `source` is what the record names as the origin.
/// The commit is read before the Git metadata is removed, the digest of the
/// content is computed, then the record is written. The package is removed
/// when any step fails.
pub fn install_cloned_package_in(
    packages_root: &Path,
    pkg_name: &str,
    source: &str,
) -> Result<String, String> {
    let dest = crate::installed_package_dir_in(packages_root, pkg_name)?;
    let recorded_source = sanitize_package_source_url(source);
    if recorded_source.is_empty()
        || recorded_source
            .chars()
            .any(|character| character.is_control())
    {
        return Err("package source is not a valid source".to_owned());
    }
    let outcome = install_cloned_directory(&dest, pkg_name, &recorded_source);
    if outcome.is_err() {
        let _ = fs::remove_dir_all(&dest);
    }
    outcome
}

fn install_cloned_directory(
    dest: &Path,
    pkg_name: &str,
    recorded_source: &str,
) -> Result<String, String> {
    // The commit is read and the content digested before the Git metadata
    // is removed. A commit which was not read is not written.
    let git_dir = dest.join(".git");
    // Without Git metadata in the clone there is no commit to read: the
    // revision of a repository above the package is not the one installed.
    let commit = if fs::symlink_metadata(&git_dir).is_ok() {
        read_clone_commit(dest)
    } else {
        None
    };
    let digest = content_digest(dest)?;

    match fs::symlink_metadata(&git_dir) {
        Ok(metadata) if metadata.file_type().is_dir() => fs::remove_dir_all(&git_dir)
            .map_err(|e| format!("failed to remove Git metadata: {e}"))?,
        Ok(_) => {
            fs::remove_file(&git_dir).map_err(|e| format!("failed to remove Git metadata: {e}"))?
        }
        Err(error) if error.kind() == io::ErrorKind::NotFound => {}
        Err(error) => return Err(format!("cannot inspect Git metadata: {error}")),
    }

    // Packages without a manifest are allowed as source-only modules, but a
    // present manifest must parse successfully and identify the requested package.
    let manifest_path = dest.join("package.toml");
    let manifest_present = match fs::symlink_metadata(&manifest_path) {
        Ok(_) => true,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => false,
        Err(error) => return Err(format!("cannot inspect package.toml: {error}")),
    };
    let message = if manifest_present {
        match read_package_meta(dest) {
            Ok(meta) if meta.name == pkg_name => {
                format!("installed {} v{}", meta.name, meta.version)
            }
            Ok(meta) => {
                return Err(format!(
                    "package manifest name '{}' does not match requested name '{}'",
                    meta.name, pkg_name
                ));
            }
            Err(error) => return Err(format!("package.toml is invalid: {error}")),
        }
    } else {
        format!("installed {pkg_name} (source-only package)")
    };

    let record_path = dest.join(INSTALL_RECORD_FILE);
    match fs::symlink_metadata(&record_path) {
        Ok(metadata) if metadata.file_type().is_dir() && !metadata.file_type().is_symlink() => {
            fs::remove_dir_all(&record_path)
                .map_err(|e| format!("failed to replace package source metadata: {e}"))?;
        }
        Ok(_) => {
            // remove_file removes a symlink itself rather than following it.
            fs::remove_file(&record_path)
                .map_err(|e| format!("failed to replace package source metadata: {e}"))?;
        }
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
        Err(error) => {
            return Err(format!(
                "failed to inspect package source metadata: {error}"
            ));
        }
    }

    let record = InstallRecord {
        source: recorded_source.to_owned(),
        commit,
        digest,
    };
    let source_write = (|| -> io::Result<()> {
        let mut file = fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&record_path)?;
        file.write_all(record.to_text().as_bytes())
    })();
    source_write.map_err(|error| format!("failed to record package source: {error}"))?;
    Ok(message)
}

// =========================================================================
// Verification
// =========================================================================

/// A package whose content matches the record of its installation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Verified {
    /// The name of the package, which is the name of its directory.
    pub package: String,
    /// The source recorded at the installation.
    pub source: String,
    /// The commit recorded at the installation, when one was read.
    pub commit: Option<String>,
    /// The digest of the content, recomputed from the files on the disk.
    pub digest: String,
}

/// Why an installed package was not verified. Every variant names the package
/// and the place on the disk.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum IntegrityError {
    /// The package is not installed under the packages directory.
    NotInstalled {
        /// The name of the package.
        package: String,
        /// Why its directory could not be resolved.
        reason: String,
    },
    /// The package has no record of its installation.
    MissingRecord {
        /// The name of the package.
        package: String,
        /// The record which is missing.
        path: PathBuf,
    },
    /// The record exists and cannot be read or understood.
    UnreadableRecord {
        /// The name of the package.
        package: String,
        /// The record which cannot be read.
        path: PathBuf,
        /// What is wrong with it.
        reason: String,
    },
    /// The content on the disk differs from the record.
    DigestMismatch {
        /// The name of the package.
        package: String,
        /// The directory of the package.
        path: PathBuf,
        /// The digest recorded at the installation.
        expected: String,
        /// The digest recomputed from the files on the disk.
        found: String,
    },
    /// The content of the package cannot be digested.
    UnreadableContent {
        /// The name of the package.
        package: String,
        /// The entry which cannot be read.
        path: PathBuf,
        /// Why.
        reason: String,
    },
}

impl IntegrityError {
    /// The name of the package which was not verified.
    pub fn package(&self) -> &str {
        match self {
            IntegrityError::NotInstalled { package, .. }
            | IntegrityError::MissingRecord { package, .. }
            | IntegrityError::UnreadableRecord { package, .. }
            | IntegrityError::DigestMismatch { package, .. }
            | IntegrityError::UnreadableContent { package, .. } => package,
        }
    }
}

impl std::fmt::Display for IntegrityError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            IntegrityError::NotInstalled { package, reason } => {
                write!(
                    f,
                    "package '{package}' cannot be verified: it is not installed ({reason})"
                )
            }
            IntegrityError::MissingRecord { package, path } => write!(
                f,
                "package '{package}' has no record of its installation: {} is missing",
                path.display()
            ),
            IntegrityError::UnreadableRecord {
                package,
                path,
                reason,
            } => write!(
                f,
                "the record of the installation of package '{package}' cannot be read at {}: {reason}",
                path.display()
            ),
            IntegrityError::DigestMismatch {
                package,
                path,
                expected,
                found,
            } => write!(
                f,
                "the content of package '{package}' in {} differs from its record: expected digest sha256:{expected}, found digest sha256:{found}",
                path.display()
            ),
            IntegrityError::UnreadableContent {
                package,
                path,
                reason,
            } => write!(
                f,
                "the content of package '{package}' in {} cannot be read: {reason}",
                path.display()
            ),
        }
    }
}

impl std::error::Error for IntegrityError {}

/// Verify the package `name` installed under `packages_root`: read its record,
/// recompute the digest of its content, and compare the two.
pub fn verify_installed_in(packages_root: &Path, name: &str) -> Result<Verified, IntegrityError> {
    let package_dir = crate::installed_package_dir_in(packages_root, name).map_err(|reason| {
        IntegrityError::NotInstalled {
            package: name.to_owned(),
            reason,
        }
    })?;
    let record_path = package_dir.join(INSTALL_RECORD_FILE);
    let record = read_install_record(&package_dir).map_err(|error| match error {
        RecordError::Missing => IntegrityError::MissingRecord {
            package: name.to_owned(),
            path: record_path,
        },
        RecordError::Unreadable(reason) => IntegrityError::UnreadableRecord {
            package: name.to_owned(),
            path: record_path,
            reason,
        },
    })?;
    let found =
        content_digest(&package_dir).map_err(|reason| IntegrityError::UnreadableContent {
            package: name.to_owned(),
            path: package_dir.clone(),
            reason,
        })?;
    if found != record.digest {
        return Err(IntegrityError::DigestMismatch {
            package: name.to_owned(),
            path: package_dir,
            expected: record.digest,
            found,
        });
    }
    Ok(Verified {
        package: name.to_owned(),
        source: record.source,
        commit: record.commit,
        digest: found,
    })
}

/// Verify the installed package `name` (see [`verify_installed_in`]).
pub fn verify_installed(name: &str) -> Result<Verified, IntegrityError> {
    verify_installed_in(&crate::packages_dir(), name)
}
