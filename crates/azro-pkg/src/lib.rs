// azro-pkg — package management for azro lang
//
// Implements:
//   - package.toml parsing (including native library declarations)
//   - local package directory management (~/.azro/packages/)
//   - import resolution (cwd → script dir → global packages)
//   - registry reading (local registry/packages/*.toml)
//   - git-based package installation
//   - the path checks of the native library a package declares
//
// A package may declare a `[native]` section in package.toml: a shared
// library (`.so` / `.dylib` / `.dll`) inside its `native/` directory.
// `azro native build` builds it and `azro verify` checks its path; nothing
// loads it into a running program (the loader of the interpreter left with
// it).
//
// Does NOT implement:
//   - syntax.toml merging (planned for future)
//   - automatic downloads during program execution
use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};

mod integrity;
mod update;

pub use integrity::{
    INSTALL_RECORD_FILE, InstallRecord, IntegrityError, MAX_INSTALL_RECORD_BYTES, Sha256, Verified,
    content_digest, install_cloned_package_in, package_path_bytes, sha256_hex, verify_installed,
    verify_installed_in,
};
pub use update::{
    Recovery, RecoveryAction, UPDATE_JOURNAL_FILE, UpdateJournal, UpdateState, abort_update,
    abort_update_in, backup_package, backup_prefix, begin_update, begin_update_in, finish_update,
    finish_update_in, recover_installed, recover_installed_in, recover_package_in,
};

// =========================================================================
// Package metadata (package.toml)
// =========================================================================

/// The kind of package — pure azro, or a native (Rust/C) extension.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum PackageKind {
    /// Pure azro source package — entry is a `.az` file.
    #[default]
    Az,
    /// Native (Rust/C) extension — entry is a shared library.
    Native,
    /// Hybrid: an azro entry file that imports a native companion.
    Hybrid,
}

impl PackageKind {
    pub fn parse(s: &str) -> Self {
        match s.trim().to_lowercase().as_str() {
            "native" | "rust" | "c" | "ffi" => PackageKind::Native,
            "hybrid" | "mixed" => PackageKind::Hybrid,
            _ => PackageKind::Az,
        }
    }
    pub fn as_str(&self) -> &'static str {
        match self {
            PackageKind::Az => "az",
            PackageKind::Native => "native",
            PackageKind::Hybrid => "hybrid",
        }
    }
}

#[derive(Debug, Clone)]
pub struct PackageMeta {
    pub name: String,
    pub version: String,
    pub description: String,
    pub license: String,
    pub author: String,
    pub repository: String,
    pub entry: String,
    pub dependencies: Vec<String>,
    /// Kind of package (az / native / hybrid).
    pub kind: PackageKind,
    /// Native library configuration (only meaningful when kind != Az).
    pub native: NativeConfig,
}

/// Configuration for a native (Rust/C) extension.
#[derive(Debug, Clone, Default)]
pub struct NativeConfig {
    /// Shared-library filename located directly inside the package's `native/` directory.
    /// Path separators are rejected. If empty, defaults to `lib<name>.so`
    /// (or `.dylib` / `.dll`) inside `native/`.
    pub library: String,
    /// The entry-point symbol to look up in the library.
    /// Defaults to `azro_native_register`.
    pub entry_symbol: String,
    /// Optional list of feature flags the library was built with
    /// (informational only).
    pub features: Vec<String>,
}

impl Default for PackageMeta {
    fn default() -> Self {
        PackageMeta {
            name: String::new(),
            version: "0.0.0".into(),
            description: String::new(),
            license: "Apache-2.0".into(),
            author: String::new(),
            repository: String::new(),
            entry: "lib.az".into(),
            dependencies: Vec::new(),
            kind: PackageKind::Az,
            native: NativeConfig::default(),
        }
    }
}

/// Parse a simple TOML file into PackageMeta.
/// Supports: name = "value", dependencies = ["a", "b"], [native] section
pub fn parse_package_toml(content: &str) -> Result<PackageMeta, String> {
    let mut pkg = PackageMeta::default();
    let mut in_deps = false;
    let mut in_native = false;
    let mut in_features = false;
    let mut saw_native_section = false;
    let mut entry_declared = false;

    for line in content.lines() {
        let line = line.trim();

        if line.starts_with('#') || line.is_empty() {
            continue;
        }

        if line.starts_with('[') {
            in_deps = line == "[dependencies]" || line.contains("dependencies");
            in_native = line == "[native]" || line == "[native.features]";
            in_features = line == "[native.features]" || line.contains("features");
            saw_native_section |= in_native;
            continue;
        }

        if in_deps {
            // Inside dependencies array: "pkg >=1.0.0",
            if line.starts_with(']') {
                in_deps = false;
                continue;
            }
            // Parse array items
            let item = line.trim_end_matches(',').trim().trim_matches('"').trim();
            if !item.is_empty() && item != "[" && item != "]" {
                pkg.dependencies.push(item.to_string());
            }
            continue;
        }

        if in_features {
            if line.starts_with(']') {
                in_features = false;
                continue;
            }
            let item = line.trim_end_matches(',').trim().trim_matches('"').trim();
            if !item.is_empty() && item != "[" && item != "]" {
                pkg.native.features.push(item.to_string());
            }
            continue;
        }

        if in_native {
            if let Some(eq_pos) = line.find('=') {
                let key = line[..eq_pos].trim();
                let val = line[eq_pos + 1..].trim();
                match key {
                    "library" => {
                        pkg.native.library = parse_string_val(val);
                    }
                    "entry_symbol" | "symbol" => {
                        pkg.native.entry_symbol = parse_string_val(val);
                    }
                    "features" => {
                        if let Some(inner) = val.strip_prefix('[').and_then(|s| s.strip_suffix(']'))
                        {
                            for item in inner.split(',') {
                                let item = item.trim().trim_matches('"').trim();
                                if !item.is_empty() {
                                    pkg.native.features.push(item.to_string());
                                }
                            }
                            in_features = false;
                        } else if val.starts_with('[') {
                            in_features = true;
                        }
                    }
                    _ => {}
                }
            }
            continue;
        }

        // Parse key = "value" or key = ["a", "b"]
        if let Some(eq_pos) = line.find('=') {
            let key = line[..eq_pos].trim();
            let val = line[eq_pos + 1..].trim();

            match key {
                "name" => pkg.name = parse_string_val(val),
                "version" => pkg.version = parse_string_val(val),
                "description" => pkg.description = parse_string_val(val),
                "license" => pkg.license = parse_string_val(val),
                "author" => pkg.author = parse_string_val(val),
                "repository" => pkg.repository = parse_string_val(val),
                "entry" => {
                    pkg.entry = parse_string_val(val);
                    entry_declared = true;
                }
                "kind" => pkg.kind = PackageKind::parse(&parse_string_val(val)),
                "dependencies" => {
                    // Could be inline array or start of multi-line
                    if let Some(inner) = val.strip_prefix('[').and_then(|s| s.strip_suffix(']')) {
                        // Single line: ["a", "b"]
                        for item in inner.split(',') {
                            let item = item.trim().trim_matches('"').trim();
                            if !item.is_empty() {
                                pkg.dependencies.push(item.to_string());
                            }
                        }
                    } else if val.starts_with('[') {
                        in_deps = true;
                    }
                }
                _ => {}
            }
        }
    }

    // A [native] section denotes a native package unless the manifest
    // explicitly declares hybrid. Native-only packages need no Azro wrapper.
    if saw_native_section && pkg.kind == PackageKind::Az {
        pkg.kind = PackageKind::Native;
    }
    if entry_declared && pkg.entry.is_empty() {
        return Err("package.toml: declared 'entry' cannot be empty".into());
    }
    if pkg.kind == PackageKind::Native && !entry_declared {
        pkg.entry.clear();
    }
    // Default entry_symbol, then reject control characters that could be
    // echoed into terminal diagnostics when the symbol is shown.
    if pkg.native.entry_symbol.is_empty() {
        pkg.native.entry_symbol = "azro_native_register".to_string();
    }
    validate_native_entry_symbol(&pkg.native.entry_symbol)?;

    if pkg.name.is_empty() {
        return Err("package.toml: missing 'name' field".into());
    }

    Ok(pkg)
}

fn parse_string_val(val: &str) -> String {
    let val = val.trim();
    if val.starts_with('"') && val.ends_with('"') && val.len() >= 2 {
        val[1..val.len() - 1].to_string()
    } else {
        val.to_string()
    }
}

const MAX_PACKAGE_MANIFEST_BYTES: u64 = 1024 * 1024;

/// Read a bounded, regular package.toml file. Do not follow a manifest symlink.
pub fn read_package_meta(dir: &Path) -> Result<PackageMeta, String> {
    let path = dir.join("package.toml");
    let metadata = fs::symlink_metadata(&path)
        .map_err(|error| format!("cannot inspect {}: {}", path.display(), error))?;
    if metadata.file_type().is_symlink() || !metadata.file_type().is_file() {
        return Err(format!(
            "package manifest must be a regular file: {}",
            path.display()
        ));
    }
    if metadata.len() > MAX_PACKAGE_MANIFEST_BYTES {
        return Err(format!(
            "package manifest exceeds the {}-byte limit: {}",
            MAX_PACKAGE_MANIFEST_BYTES,
            path.display()
        ));
    }

    let file = fs::File::open(&path)
        .map_err(|error| format!("cannot open {}: {}", path.display(), error))?;
    let mut content = String::new();
    file.take(MAX_PACKAGE_MANIFEST_BYTES + 1)
        .read_to_string(&mut content)
        .map_err(|error| format!("cannot read {}: {}", path.display(), error))?;
    if content.len() as u64 > MAX_PACKAGE_MANIFEST_BYTES {
        return Err(format!(
            "package manifest exceeds the {}-byte limit: {}",
            MAX_PACKAGE_MANIFEST_BYTES,
            path.display()
        ));
    }
    let meta = parse_package_toml(&content)?;
    validate_pkg_name(&meta.name)?;
    if meta.entry.is_empty() {
        if meta.kind != PackageKind::Native {
            return Err("only a native-only package may omit the source entry".into());
        }
    } else {
        validate_package_entry_name(&meta.entry)?;
    }
    Ok(meta)
}

/// Validate that a package entry is a bounded relative path made only of
/// normal components. This rejects absolute paths, parent traversal, and
/// platform-specific path prefixes before a package is verified or run.
pub fn validate_package_entry_name(entry: &str) -> Result<(), String> {
    if entry.is_empty()
        || entry.len() > 1024
        || entry.contains('\\')
        || entry.contains('\0')
        || entry.chars().any(char::is_control)
    {
        return Err(
            "package entry must be a non-empty relative path without control characters".into(),
        );
    }

    let path = Path::new(entry);
    let mut components = 0usize;
    for component in path.components() {
        match component {
            std::path::Component::Normal(_) => components += 1,
            _ => {
                return Err(format!(
                    "package entry must not contain absolute, current-directory, or parent path components: '{}'",
                    entry
                ));
            }
        }
    }
    if components == 0 {
        return Err("package entry path cannot be empty".into());
    }
    Ok(())
}

/// Resolve a package entry file without following symlinks. The file and all
/// parent directories must be real entries contained within the package root.
pub fn checked_package_entry_path(dir: &Path, entry: &str) -> Result<PathBuf, String> {
    validate_package_entry_name(entry)?;
    let package_root = dir
        .canonicalize()
        .map_err(|error| format!("cannot resolve package root: {}", error))?;
    let relative = Path::new(entry);
    let mut current = dir.to_path_buf();

    for (index, component) in relative.components().enumerate() {
        let std::path::Component::Normal(part) = component else {
            return Err(format!("invalid package entry path: '{}'", entry));
        };
        current.push(part);
        let metadata = fs::symlink_metadata(&current)
            .map_err(|error| format!("cannot inspect package entry '{}': {}", entry, error))?;
        if metadata.file_type().is_symlink() {
            return Err(format!(
                "package entry '{}' must not traverse symlinks",
                entry
            ));
        }
        let is_last = index + 1 == relative.components().count();
        if is_last && !metadata.file_type().is_file() {
            return Err(format!("package entry '{}' is not a regular file", entry));
        }
        if !is_last && !metadata.file_type().is_dir() {
            return Err(format!(
                "parent component of package entry '{}' is not a directory",
                entry
            ));
        }
    }

    let canonical = current
        .canonicalize()
        .map_err(|error| format!("cannot resolve package entry '{}': {}", entry, error))?;
    if !canonical.starts_with(&package_root) {
        return Err(format!(
            "package entry '{}' resolves outside package root",
            entry
        ));
    }
    Ok(canonical)
}

// =========================================================================
// Local package directory
// =========================================================================

/// Get the global packages directory: ~/.azro/packages/
pub fn packages_dir() -> PathBuf {
    let home = std::env::var("HOME")
        .or_else(|_| std::env::var("USERPROFILE"))
        .unwrap_or_else(|_| ".".into());
    PathBuf::from(home).join(".azro").join("packages")
}

/// Get the path to the official registry file (`registry/official.toml`).
///
/// Tries multiple strategies:
///   1. `CARGO_MANIFEST_DIR/../registry/official.toml` (compile-time path)
///   2. Walk up from the current directory looking for `registry/official.toml`
pub fn registry_file() -> PathBuf {
    let compile_time = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap_or(Path::new("."))
        .join("registry")
        .join("official.toml");
    if compile_time.exists() {
        return compile_time;
    }
    let mut cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    loop {
        let candidate = cwd.join("registry").join("official.toml");
        if candidate.exists() {
            return candidate;
        }
        if !cwd.pop() {
            break;
        }
    }
    compile_time
}

/// Get the local registry directory (bundled with azro source).
///
/// Kept for backward compatibility — returns the directory containing
/// `official.toml`. New code should use `registry_file()` instead.
pub fn registry_dir() -> PathBuf {
    registry_file()
        .parent()
        .map(|p| p.to_path_buf())
        .unwrap_or_else(|| PathBuf::from("registry"))
}

/// Prefix reserved for temporary package-update backups. The dollar-sign
/// character makes it invalid under `validate_pkg_name`, so valid packages cannot collide.
pub const UPDATE_BACKUP_PREFIX: &str = ".azro-update$-";

/// List all installed packages. An update which was interrupted is recovered
/// first, so that a package kept in a backup is listed again.
pub fn list_installed() -> Vec<String> {
    list_installed_in(&packages_dir())
}

/// [`list_installed`] under `packages_root`.
pub fn list_installed_in(packages_root: &Path) -> Vec<String> {
    recover_installed_in(packages_root);
    let dir = packages_root;
    let mut result = Vec::new();
    if let Ok(entries) = fs::read_dir(dir) {
        for entry in entries.flatten() {
            let file_name = entry.file_name();
            let installed_name = file_name.to_string_lossy();
            if installed_name.starts_with(UPDATE_BACKUP_PREFIX)
                || installed_name == UPDATE_JOURNAL_FILE
                || validate_pkg_name(&installed_name).is_err()
            {
                continue;
            }
            let Ok(entry_type) = entry.file_type() else {
                continue;
            };
            if entry_type.is_symlink() || !entry_type.is_dir() {
                continue;
            }
            let installed_name = file_name.to_string_lossy();
            if let Ok(meta) = read_package_meta(&entry.path()) {
                // The directory name is the installed identity used by remove,
                // update, and import. Manifest names are untrusted mutable data.
                result.push(format!(
                    "{} v{} — {}",
                    installed_name,
                    sanitize_terminal_text(&meta.version, 64),
                    sanitize_terminal_text(&meta.description, 160)
                ));
            } else {
                result.push(installed_name.to_string());
            }
        }
    }
    result.sort();
    result
}

/// Validate a package name to prevent path traversal attacks.
///
/// A valid package name:
///   - Is non-empty
///   - Contains only letters, digits, underscores, hyphens, and dots
///   - Does NOT contain path separators (`/` or `\`)
///   - Does NOT contain `..` (parent directory traversal)
///   - Does NOT contain null bytes
fn is_reserved_windows_package_name(name: &str) -> bool {
    let stem = name.split('.').next().unwrap_or(name);
    let reserved = ["CON", "PRN", "AUX", "NUL"];
    if reserved.iter().any(|name| stem.eq_ignore_ascii_case(name)) {
        return true;
    }

    let upper_stem = stem.to_ascii_uppercase();
    ["COM", "LPT"].iter().any(|prefix| {
        upper_stem.strip_prefix(prefix).is_some_and(|suffix| {
            matches!(
                suffix,
                "1" | "2" | "3" | "4" | "5" | "6" | "7" | "8" | "9" | "¹" | "²" | "³"
            )
        })
    })
}

pub fn validate_pkg_name(name: &str) -> Result<(), String> {
    if name.is_empty() {
        return Err("package name cannot be empty".into());
    }
    if name.len() > 128 {
        return Err("package name cannot exceed 128 bytes".into());
    }
    if name.contains('/') || name.contains('\\') {
        return Err(format!(
            "package name cannot contain path separators: '{}'",
            name
        ));
    }
    if name.contains('\0') {
        return Err("package name cannot contain null bytes".into());
    }
    if name == ".." || name == "." || name.contains("..") {
        return Err(format!("package name cannot contain '..': '{}'", name));
    }
    if name.ends_with('.') || is_reserved_windows_package_name(name) {
        return Err(format!(
            "package name '{}' is not portable across supported filesystems",
            name
        ));
    }
    // Allow only safe characters: letters, digits, underscores, hyphens, dots
    for c in name.chars() {
        if !c.is_alphanumeric() && c != '_' && c != '-' && c != '.' {
            return Err(format!(
                "package name contains invalid character '{}': '{}'",
                c, name
            ));
        }
    }
    Ok(())
}

/// Check if a package is installed locally.
pub fn is_installed(name: &str) -> bool {
    installed_package_dir(name).is_ok()
}

/// Get the install path for a package.
///
/// Returns an error if the name is invalid (contains path separators, `..`, etc.)
pub fn install_path(name: &str) -> PathBuf {
    packages_dir().join(name)
}

/// Like `install_path` but validates the name first.
pub fn safe_install_path(name: &str) -> Result<PathBuf, String> {
    validate_pkg_name(name)?;
    Ok(packages_dir().join(name))
}

/// Resolve an installed package and reject symlinks or paths that are not
/// direct children of the canonical packages directory.
fn canonical_installed_package_child(
    packages_root: &Path,
    path: &Path,
    name: &str,
) -> Result<PathBuf, String> {
    let entry = fs::symlink_metadata(path)
        .map_err(|error| format!("package '{}' is not installed: {}", name, error))?;
    if entry.file_type().is_symlink() || !entry.file_type().is_dir() {
        return Err(format!(
            "refusing package path that is not a real directory: {}",
            path.display()
        ));
    }

    let canonical = path
        .canonicalize()
        .map_err(|error| format!("cannot canonicalize package directory: {}", error))?;
    if canonical.parent() != Some(packages_root)
        || canonical.file_name() != Some(std::ffi::OsStr::new(name))
    {
        return Err(format!(
            "refusing package path outside its direct install location: {}",
            canonical.display()
        ));
    }
    Ok(canonical)
}

/// Resolve an installed package and reject symlinks or paths that are not
/// direct children of the canonical packages directory.
pub fn installed_package_dir(name: &str) -> Result<PathBuf, String> {
    installed_package_dir_in(&packages_dir(), name)
}

/// [`installed_package_dir`] under `packages_root`: the package is resolved
/// there, and symlinks and paths which are not direct children of that
/// directory are rejected.
pub fn installed_package_dir_in(packages_root: &Path, name: &str) -> Result<PathBuf, String> {
    validate_pkg_name(name)?;
    let path = packages_root.join(name);
    let packages_root = packages_root
        .canonicalize()
        .map_err(|error| format!("cannot canonicalize packages directory: {}", error))?;
    canonical_installed_package_child(&packages_root, &path, name)
}

/// Return the package's recorded installation source (the `source` of its
/// record of installation), falling back to its manifest repository field
/// when the record is missing or cannot be read. This is mutable local
/// metadata, not proof of publisher identity or artifact integrity.
pub fn installed_package_source(name: &str) -> Result<Option<String>, String> {
    installed_package_source_in(&packages_dir(), name)
}

/// [`installed_package_source`] under `packages_root`.
pub fn installed_package_source_in(
    packages_root: &Path,
    name: &str,
) -> Result<Option<String>, String> {
    let package_dir = installed_package_dir_in(packages_root, name)?;
    if let Ok(record) = integrity::read_install_record(&package_dir) {
        return Ok(Some(record.source));
    }

    let meta = read_package_meta(&package_dir)?;
    let repository = meta.repository.trim();
    if repository.is_empty() {
        Ok(None)
    } else {
        Ok(Some(repository.to_owned()))
    }
}

// =========================================================================
// Registry
// =========================================================================

/// A registry entry (registry/packages/<name>.toml).
#[derive(Debug, Clone)]
pub struct RegistryEntry {
    pub name: String,
    pub version: String,
    pub description: String,
    pub repository: String,
    pub license: String,
    pub author: String,
}

/// Read a registry entry by name from the official registry file.
///
/// Returns `None` if the package is not found or the registry file
/// cannot be read.
pub fn read_registry_entry(name: &str) -> Option<RegistryEntry> {
    let entries = list_registry();
    entries.into_iter().find(|e| e.name == name)
}

/// Parse the official registry TOML file into a list of entries.
///
/// The file format uses `[[package]]` blocks:
///
/// ```toml
/// [[package]]
/// name = "foo"
/// version = "1.0.0"
/// description = "A foo library"
/// repository = "https://github.com/User/foo"
/// author = "User"
/// license = "Apache-2.0"
/// ```
pub fn parse_registry_toml(content: &str) -> Option<RegistryEntry> {
    // For backward compatibility, parse the first [[package]] block.
    // Use `parse_registry_all` to get all entries.
    parse_registry_all(content).into_iter().next()
}

/// Parse all `[[package]]` blocks from the official registry file.
pub fn parse_registry_all(content: &str) -> Vec<RegistryEntry> {
    let mut entries = Vec::new();
    let mut current: Option<RegistryEntry> = None;

    for line in content.lines() {
        let line = line.trim();
        if line.starts_with('#') || line.is_empty() {
            continue;
        }
        if line == "[[package]]" {
            // Start a new package block — push the previous one if any
            if let Some(e) = current.take()
                && !e.name.is_empty()
            {
                entries.push(e);
            }
            current = Some(RegistryEntry {
                name: String::new(),
                version: String::new(),
                description: String::new(),
                repository: String::new(),
                license: String::new(),
                author: String::new(),
            });
            continue;
        }
        if let Some(entry) = current.as_mut()
            && let Some(eq_pos) = line.find('=')
        {
            let key = line[..eq_pos].trim();
            let val = line[eq_pos + 1..].trim();
            let val = parse_string_val(val);
            match key {
                "name" => entry.name = val,
                "version" => entry.version = val,
                "description" => entry.description = val,
                "repository" => entry.repository = val,
                "license" => entry.license = val,
                "author" => entry.author = val,
                _ => {}
            }
        }
    }
    // Push the last entry
    if let Some(e) = current
        && !e.name.is_empty()
    {
        entries.push(e);
    }
    entries
}

/// List all packages in the official registry.
pub fn list_registry() -> Vec<RegistryEntry> {
    let path = registry_file();
    let content = match read_source_file_with_limit(&path, MAX_SOURCE_BYTES) {
        Ok(content) => content,
        Err(_) => return Vec::new(),
    };
    let mut entries = parse_registry_all(&content);
    entries.sort_by(|a, b| a.name.cmp(&b.name));
    entries
}

/// Search the registry for packages matching a query.
pub fn search_registry(query: &str) -> Vec<RegistryEntry> {
    let query_lower = query.to_lowercase();
    list_registry()
        .into_iter()
        .filter(|e| {
            e.name.to_lowercase().contains(&query_lower)
                || e.description.to_lowercase().contains(&query_lower)
        })
        .collect()
}

// =========================================================================
// Package installation
// =========================================================================

/// Install a package from the registry by name.
pub fn install_from_registry(name: &str) -> Result<String, String> {
    let entry = read_registry_entry(name)
        .ok_or_else(|| format!("package '{}' not found in registry", name))?;

    install_from_git(&entry.repository, name)
}

/// Install a package from a Git repository.
///
/// Security: validates `pkg_name` to prevent path traversal, and rejects
/// non-HTTPS URLs (and the `ext::` git transport) to prevent command injection.
/// Remove terminal control/format characters and cap untrusted display text.
pub fn sanitize_terminal_text(value: &str, max_chars: usize) -> String {
    value
        .chars()
        .filter(|character| {
            !character.is_control()
                && !matches!(
                    *character,
                    '\u{061c}'
                        | '\u{200e}'
                        | '\u{200f}'
                        | '\u{202a}'
                        | '\u{202b}'
                        | '\u{202c}'
                        | '\u{202d}'
                        | '\u{202e}'
                        | '\u{2066}'
                        | '\u{2067}'
                        | '\u{2068}'
                        | '\u{2069}'
                        | '\u{feff}'
                )
        })
        .take(max_chars)
        .collect()
}

/// Remove credentials and query/fragment parameters from a package source
/// before persisting or displaying it. The sanitized URL is provenance only,
/// not authenticated publisher identity.
pub fn sanitize_package_source_url(source: &str) -> String {
    let cleaned = sanitize_terminal_text(source, 512);
    let source = cleaned
        .split(['?', '#'])
        .next()
        .unwrap_or(&cleaned)
        .trim_end_matches('/');
    let Some((scheme, rest)) = source.split_once("://") else {
        // Also redact SCP-style SSH user-info such as
        // `token@host:path/to/repo.git` when metadata came from a manifest.
        if let Some((_, host_path)) = source.rsplit_once('@')
            && host_path.contains(':')
        {
            return host_path.to_owned();
        }
        return source.to_owned();
    };

    let (authority, path) = match rest.find('/') {
        Some(index) => (&rest[..index], &rest[index..]),
        None => (rest, ""),
    };
    let authority = authority
        .rsplit_once('@')
        .map(|(_, host)| host)
        .unwrap_or(authority);
    format!("{scheme}://{authority}{path}")
}

#[cfg(test)]
mod package_git_url_validation_tests {
    use super::install_from_git;

    #[test]
    fn rejects_query_and_fragment_before_creating_package_state() {
        assert!(
            install_from_git(
                "https://github.com/owner/repo.git?token=secret",
                "safe_package"
            )
            .is_err()
        );
        assert!(
            install_from_git("https://github.com/owner/repo.git#fragment", "safe_package").is_err()
        );
    }
}

#[cfg(test)]
mod package_source_sanitizer_tests {
    use super::{sanitize_package_source_url, sanitize_terminal_text};

    #[test]
    fn strips_terminal_controls_bidi_overrides_and_long_suffixes() {
        assert_eq!(
            sanitize_terminal_text("safe\u{1b}[31m\u{202e}text\n", 32),
            "safe[31mtext"
        );
        assert_eq!(sanitize_terminal_text("abcdef", 3), "abc");
    }

    #[test]
    fn strips_url_credentials_and_query_secrets() {
        assert_eq!(
            sanitize_package_source_url(
                "https://alice:secret@github.com/owner/repo.git?access_token=secret#fragment"
            ),
            "https://github.com/owner/repo.git"
        );
    }

    #[test]
    fn preserves_non_authenticated_source_identifiers() {
        assert_eq!(
            sanitize_package_source_url("github:owner/repo"),
            "github:owner/repo"
        );
        assert_eq!(
            sanitize_package_source_url("https://github.com/owner/repo.git"),
            "https://github.com/owner/repo.git"
        );
    }

    #[test]
    fn strips_scp_style_ssh_user_information() {
        assert_eq!(
            sanitize_package_source_url("token:secret@git.example.com:owner/repo.git"),
            "git.example.com:owner/repo.git"
        );
    }
}

/// Check that `repo_url` is an address over HTTPS a package can be cloned
/// from: an authority without user information, and no query string nor
/// fragment, which are not part of a stable Git remote.
fn validate_https_source(repo_url: &str) -> Result<(), String> {
    if !repo_url.starts_with("https://") || repo_url.chars().any(|ch| ch.is_control()) {
        return Err("repository URL must use HTTPS".into());
    }
    if repo_url.contains(['?', '#']) {
        return Err("repository URL must not contain a query string or fragment".into());
    }
    let authority_and_path = &repo_url["https://".len()..];
    let authority_end = authority_and_path
        .find(['/', '?', '#'])
        .unwrap_or(authority_and_path.len());
    let authority = &authority_and_path[..authority_end];
    if authority.is_empty()
        || authority.contains('@')
        || !authority
            .chars()
            .all(|ch| ch.is_ascii_alphanumeric() || matches!(ch, '.' | '-' | ':' | '[' | ']'))
    {
        return Err("repository URL has an invalid HTTPS authority".into());
    }
    Ok(())
}

/// The local repository named by `source`: a directory of the file system,
/// given by its absolute path (a relative path is read from the current
/// directory of the process). An address over HTTPS is not a local
/// repository; a source of another kind names one which cannot be read.
fn local_repository(source: &str) -> Result<PathBuf, String> {
    if source.chars().any(|ch| ch.is_control()) {
        return Err("local repository holds a control character".into());
    }
    let path = Path::new(source);
    // A relative path is read from the current directory of the process.
    let (absolute, shown) = if path.is_absolute() {
        (path.to_path_buf(), source.to_owned())
    } else {
        let current = std::env::current_dir()
            .map_err(|error| format!("cannot read the current directory: {error}"))?;
        (
            current.join(path),
            format!("{source} (in {})", current.display()),
        )
    };
    match fs::metadata(&absolute) {
        Ok(metadata) if metadata.is_dir() => Ok(absolute),
        Ok(_) => Err(format!("local repository {shown} is not a directory")),
        Err(error) => Err(format!("local repository {shown} cannot be read: {error}")),
    }
}

/// Clone `repository` into the directory of the package `pkg_name` under the
/// canonical `packages_root` and complete its installation (its commit, the
/// digest of its content and the record of the installation); `source` is
/// what the record names as the origin. The destination must be free.
///
/// The clone runs Git without the configuration of the user and of the
/// system, without a prompt and without a hook: packages are installed as
/// source, never executed during the clone. Nothing here reads or writes the
/// journal of an update.
fn clone_and_install(
    packages_root: &Path,
    repository: &str,
    source: &str,
    pkg_name: &str,
) -> Result<String, String> {
    let dest = packages_root.join(pkg_name);
    match fs::symlink_metadata(&dest) {
        Ok(_) => {
            return Err(format!(
                "package '{}' is already installed (use 'azro remove {}' first)",
                pkg_name, pkg_name
            ));
        }
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
        Err(error) => {
            return Err(format!("cannot inspect package destination: {error}"));
        }
    }

    let null_device = if cfg!(windows) { "NUL" } else { "/dev/null" };
    let status = std::process::Command::new("git")
        .args([
            "-c",
            "protocol.ext.allow=never",
            "clone",
            "--depth",
            "1",
            "--no-recurse-submodules",
            "--",
            repository,
            &dest.to_string_lossy(),
        ])
        // Do not inherit caller-controlled Git state, local repository config,
        // credential helpers, SSH commands, or TLS-verification bypasses.
        .current_dir(std::env::temp_dir())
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
        .env("GIT_CONFIG_VALUE_0", null_device)
        // Git's stderr may echo the full remote URL, including query parameters.
        // Suppress it rather than risk leaking user-supplied credentials.
        .stdout(std::process::Stdio::null())
        .stderr(std::process::Stdio::null())
        .status()
        .map_err(|error| {
            let _ = fs::remove_dir_all(&dest);
            format!("failed to run git: {}", error)
        })?;

    if !status.success() {
        let _ = fs::remove_dir_all(&dest);
        return Err(format!(
            "git clone failed for {} (exit code {})",
            sanitize_package_source_url(repository),
            status.code().unwrap_or(-1)
        ));
    }

    // The clone is complete: its commit is read, its content digested, its
    // Git metadata removed and the record of the installation written.
    integrity::install_cloned_package_in(packages_root, pkg_name, source)
}

/// Install the package `pkg_name` from the Git repository at `repo_url`, an
/// address over HTTPS, in the packages directory ([`packages_dir`]).
///
/// This installation owns the journal of an update it finds for the package:
/// when a transaction begun with [`begin_update`] is in progress, the new
/// version ends it (the journal and the backup are removed) and a failed
/// installation puts the previous version back. An update which was
/// interrupted is recovered first, in every case. A caller which wants to end
/// the transaction itself calls [`install_update`] between [`begin_update`]
/// and [`finish_update`] or [`abort_update`].
pub fn install_from_git(repo_url: &str, pkg_name: &str) -> Result<String, String> {
    // Validate package name to prevent path traversal
    validate_pkg_name(pkg_name)?;
    // Only HTTPS remotes are accepted; reject malformed authorities and controls.
    validate_https_source(repo_url)?;

    let packages_root = packages_dir();
    fs::create_dir_all(&packages_root)
        .map_err(|error| format!("cannot create packages directory: {error}"))?;
    // Recover the updates which were interrupted, and take the slot of the
    // update of this package which is in progress, before the destination is
    // inspected: the previous version of a package kept in a backup is put
    // back here, not overwritten by the clone.
    let transaction = update::prepare_install_slot(&packages_root, pkg_name)?;
    let install_result = clone_and_install(&packages_root, repo_url, repo_url, pkg_name);
    match (install_result.is_ok(), transaction) {
        (true, Some(backup)) => {
            // The new version is in place: the transaction of the update ends
            // here. A backup which cannot be removed now is removed by the
            // recovery run at the start of the next command.
            match update::complete_install(&packages_root, pkg_name, &backup) {
                Ok(()) => install_result,
                Err(error) => {
                    let message = install_result.unwrap_or_default();
                    Ok(format!(
                        "{message}; the previous version remains in a backup, which the next command removes ({error})"
                    ))
                }
            }
        }
        (false, Some(_)) => {
            // The new version was not installed: the previous one is put back.
            update::recover_package_in(&packages_root, pkg_name);
            install_result
        }
        _ => install_result,
    }
}

/// Install the new version of the package `pkg_name` under `packages_root`
/// from the Git repository `source`, in a transaction of update begun by the
/// caller with [`begin_update_in`].
///
/// This installation never ends the transaction: the journal stays as
/// `begin_update_in` wrote it and the backup of the previous version stays in
/// place. The caller owns the journal and ends the transaction with
/// [`finish_update_in`] once this function returned `Ok` (the new version is
/// installed and recorded), or with [`abort_update_in`] once it returned
/// `Err`, which puts the previous version back. A transaction which is not
/// ended is resolved by the recovery at the start of the next command of the
/// library, by the same rules. Without a transaction of this package in
/// progress nothing is installed and the error says so: unlike
/// [`install_from_git`], this function never installs a package which is not
/// being updated.
///
/// `source` is either an address over HTTPS (the rules of [`install_from_git`]
/// apply to it) or the path of a local repository, a directory of the file
/// system, which lets an update run without the network.
pub fn install_update_in(
    packages_root: &Path,
    source: &str,
    pkg_name: &str,
) -> Result<String, String> {
    validate_pkg_name(pkg_name)?;
    let repository = if source.starts_with("https://") {
        validate_https_source(source)?;
        source.to_owned()
    } else if source.contains("://") {
        return Err("repository URL must use HTTPS".into());
    } else {
        local_repository(source)?
            .to_str()
            .ok_or_else(|| "local repository is not a path of UTF-8 text".to_owned())?
            .to_owned()
    };
    // The root is given to Git as the caller spells it: the canonical form of
    // Windows carries a prefix which Git does not accept everywhere.
    if update::prepare_install_slot(packages_root, pkg_name)?.is_none() {
        return Err(format!(
            "no update of '{pkg_name}' is in progress: begin it before installing its new version"
        ));
    }
    clone_and_install(packages_root, &repository, &repository, pkg_name)
}

/// [`install_update_in`] in the packages directory ([`packages_dir`]).
pub fn install_update(source: &str, pkg_name: &str) -> Result<String, String> {
    install_update_in(&packages_dir(), source, pkg_name)
}

/// Install a package from a GitHub shorthand: github:user/repo
pub fn install_from_github(shorthand: &str, pkg_name: &str) -> Result<String, String> {
    // github:user/repo -> https://github.com/user/repo
    let url = if let Some(rest) = shorthand.strip_prefix("github:") {
        format!("https://github.com/{}", rest)
    } else if let Some(rest) = shorthand.strip_prefix("git:") {
        rest.to_string()
    } else {
        shorthand.to_string()
    };

    install_from_git(&url, pkg_name)
}

/// Remove an installed package.
///
/// Security: validates the package name and canonicalizes the path to
/// ensure it is inside `packages_dir()` before deleting.
pub fn remove_package(name: &str) -> Result<String, String> {
    remove_package_in(&packages_dir(), name)
}

/// [`remove_package`] under `packages_root`. An update of the package which
/// was interrupted is recovered first, so that the whole of the package is
/// removed, not a part of it.
pub fn remove_package_in(packages_root: &Path, name: &str) -> Result<String, String> {
    update::recover_package_in(packages_root, name);
    let package_dir = installed_package_dir_in(packages_root, name)?;
    fs::remove_dir_all(&package_dir)
        .map_err(|error| format!("failed to remove {}: {}", package_dir.display(), error))?;
    Ok(format!("removed {}", name))
}

// =========================================================================
// Import resolution
// =========================================================================

/// Resolve an import path to a .az file.
///
/// Search order:
/// 1. Current working directory: ./name.az or ./name/lib.az
/// 2. Script's directory: <script_dir>/name.az or <script_dir>/name/lib.az
/// 3. Global packages: ~/.azro/packages/name/lib.az
pub fn resolve_import(name: &str, script_dir: Option<&Path>) -> Option<PathBuf> {
    if validate_pkg_name(name).is_err() {
        return None;
    }
    // 1. Current working directory
    if let Some(p) = try_resolve_path(Path::new("."), name) {
        return Some(p);
    }

    // 2. Script's directory
    if let Some(dir) = script_dir
        && let Some(p) = try_resolve_path(dir, name)
    {
        return Some(p);
    }

    // 3. Global packages directory. Only resolve canonical, real package
    // directories, and the entry of a package of Azro source alone: a native
    // package has no source entry to hand over.
    let package_dir = installed_package_dir(name).ok()?;
    let manifest_path = package_dir.join("package.toml");
    match fs::symlink_metadata(&manifest_path) {
        Ok(_) => {
            let metadata = read_package_meta(&package_dir).ok()?;
            if metadata.kind != PackageKind::Az {
                return None;
            }
            checked_package_entry_path(&package_dir, &metadata.entry).ok()
        }
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {
            for entry in ["lib.az", &format!("{}.az", name), "main.az"] {
                if let Ok(path) = checked_package_entry_path(&package_dir, entry) {
                    return Some(path);
                }
            }
            None
        }
        Err(_) => None,
    }
}

fn try_resolve_path(base: &Path, name: &str) -> Option<PathBuf> {
    // Try: base/name.az
    let p1 = base.join(format!("{}.az", name));
    if p1.exists() {
        return Some(p1);
    }

    // Try: base/name/lib.az
    let p2 = base.join(name).join("lib.az");
    if p2.exists() {
        return Some(p2);
    }

    // Try: base/name/main.az
    let p3 = base.join(name).join("main.az");
    if p3.exists() {
        return Some(p3);
    }

    None
}

fn read_source_file_with_limit(path: &Path, max_bytes: usize) -> Result<String, String> {
    let file = fs::File::open(path)
        .map_err(|error| format!("cannot open {}: {}", path.display(), error))?;
    let read_limit = u64::try_from(max_bytes)
        .unwrap_or(u64::MAX)
        .saturating_add(1);
    let mut source = String::new();
    file.take(read_limit)
        .read_to_string(&mut source)
        .map_err(|error| format!("cannot read {}: {}", path.display(), error))?;
    if source.len() > max_bytes {
        return Err(format!(
            "source file {} exceeds the configured {}-byte string limit",
            path.display(),
            max_bytes
        ));
    }
    Ok(source)
}

/// The most bytes of one source file the commands read: a registry file, the
/// entry of a package, a program. The bound the crate drew from the runtime
/// limits of the interpreter, kept at their default value (10 MB); it bounds
/// the memory one read takes, nothing more.
pub const MAX_SOURCE_BYTES: usize = 10_000_000;

/// Read a source file within the bound of the crate ([`MAX_SOURCE_BYTES`]).
pub fn read_source_file_bounded(path: &Path) -> Result<String, String> {
    read_source_file_with_limit(path, MAX_SOURCE_BYTES)
}

// =========================================================================
// Native library declarations
// =========================================================================
//
// A package may declare a `[native]` section: a shared library
// (`.so` / `.dylib` / `.dll`) named by its file inside the package's
// `native/` directory. The functions below compute and check that path for
// `azro native build` (which builds the library with Cargo) and `azro verify`
// (which checks it). Nothing loads the library: the loader of the interpreter
// left with the interpreter.

/// Compute the platform-appropriate shared-library filename.
///
/// `libfoo` on Linux → `libfoo.so`
/// `libfoo` on macOS → `libfoo.dylib`
/// `foo`    on Windows → `foo.dll`
pub fn native_library_filename(base: &str) -> String {
    #[cfg(target_os = "windows")]
    {
        if base.ends_with(".dll") {
            base.to_string()
        } else {
            format!("{}.dll", base.trim_start_matches("lib"))
        }
    }
    #[cfg(target_os = "macos")]
    {
        if base.ends_with(".dylib") {
            base.to_string()
        } else {
            format!("lib{}.dylib", base.trim_start_matches("lib"))
        }
    }
    #[cfg(not(any(target_os = "windows", target_os = "macos")))]
    {
        if base.ends_with(".so") {
            base.to_string()
        } else {
            format!("lib{}.so", base.trim_start_matches("lib"))
        }
    }
}

/// Validate the configured shared-library filename. Native libraries must
/// be a single filename inside the package's `native/` directory.
pub fn validate_native_library_name(meta: &PackageMeta) -> Result<(), String> {
    let configured = if meta.native.library.is_empty() {
        meta.name.as_str()
    } else {
        meta.native.library.as_str()
    };
    if configured.is_empty()
        || configured.contains('/')
        || configured.contains('\\')
        || configured.contains("..")
        || configured.contains('\0')
        || configured.len() > 128
        || is_reserved_windows_package_name(configured)
        || !configured.chars().all(|character| {
            character.is_ascii_alphanumeric() || matches!(character, '_' | '-' | '.')
        })
    {
        return Err(format!("invalid native library name: {}", configured));
    }
    Ok(())
}

/// Validate a native entry-point symbol of a manifest before it is kept or
/// shown in a diagnostic. Symbols must be bounded, non-empty, NUL-free, and
/// safe to print in a terminal.
pub fn validate_native_entry_symbol(symbol: &str) -> Result<(), String> {
    if symbol.is_empty()
        || symbol.len() > 255
        || symbol.contains('\0')
        || sanitize_terminal_text(symbol, 255) != symbol
    {
        return Err("invalid native entry-point symbol".into());
    }
    Ok(())
}

/// Resolve the path to a native library for a given package.
///
/// If `library` is set, it is interpreted as a filename inside the package's
/// `native/` directory. Otherwise, the default filename is derived from the
/// package name with the platform's shared-library extension.
pub fn resolve_native_library_path(pkg_dir: &Path, meta: &PackageMeta) -> PathBuf {
    let lib_filename = if meta.native.library.is_empty() {
        // Default: native/lib<pkg_name>.so
        let base = format!("lib{}", meta.name);
        native_library_filename(&base)
    } else {
        native_library_filename(&meta.native.library)
    };
    pkg_dir.join("native").join(lib_filename)
}

/// Resolve a native shared library and verify that both the package's
/// `native/` directory and the library are canonical paths inside the package.
pub fn checked_native_library_path(pkg_dir: &Path, meta: &PackageMeta) -> Result<PathBuf, String> {
    validate_native_library_name(meta)?;
    let package_metadata = fs::symlink_metadata(pkg_dir)
        .map_err(|error| format!("cannot inspect package directory: {}", error))?;
    if package_metadata.file_type().is_symlink() || !package_metadata.file_type().is_dir() {
        return Err("native package root must be a real directory, not a symlink".into());
    }
    let package_root = pkg_dir
        .canonicalize()
        .map_err(|error| format!("cannot resolve package directory: {}", error))?;

    let native_path = pkg_dir.join("native");
    let native_metadata = fs::symlink_metadata(&native_path)
        .map_err(|error| format!("cannot inspect native directory: {}", error))?;
    if native_metadata.file_type().is_symlink() || !native_metadata.file_type().is_dir() {
        return Err("package native directory must be a real directory, not a symlink".into());
    }
    let native_dir = native_path
        .canonicalize()
        .map_err(|error| format!("cannot resolve native directory: {}", error))?;
    if native_dir.parent() != Some(package_root.as_path()) {
        return Err("package native directory must be a direct child of the package root".into());
    }

    let requested = resolve_native_library_path(pkg_dir, meta);
    let library_metadata = fs::symlink_metadata(&requested)
        .map_err(|error| format!("native library not found: {}", error))?;
    if library_metadata.file_type().is_symlink() || !library_metadata.file_type().is_file() {
        return Err("native library must be a regular file, not a symlink".into());
    }
    let library_path = requested
        .canonicalize()
        .map_err(|error| format!("cannot resolve native library: {}", error))?;
    if library_path.parent() != Some(native_dir.as_path()) || !library_path.is_file() {
        return Err(format!(
            "refusing native library outside the package native directory: {}",
            library_path.display()
        ));
    }
    Ok(library_path)
}

#[cfg(test)]
mod package_kind_entry_tests {
    use super::{PackageKind, parse_package_toml, read_package_meta};
    use std::fs;

    #[test]
    fn manifest_reader_rejects_unsafe_package_names() {
        let package_dir =
            std::env::temp_dir().join(format!("azro-invalid-package-root-{}", std::process::id()));
        let _ = fs::remove_dir_all(&package_dir);
        fs::create_dir_all(&package_dir).expect("create package test directory");
        fs::write(
            package_dir.join("package.toml"),
            "name = \"../escape\"\nkind = \"az\"\n",
        )
        .expect("write package manifest");

        assert!(read_package_meta(&package_dir).is_err());

        fs::remove_dir_all(package_dir).expect("cleanup");
    }

    #[test]
    fn rejects_explicitly_empty_native_entry() {
        let result = parse_package_toml(
            "name = \"native_demo\"\nkind = \"native\"\nentry = \"\"\n[native]\n",
        );
        assert!(result.is_err());
    }

    #[test]
    fn native_only_manifest_may_omit_the_source_entry() {
        let meta = parse_package_toml(
            "name = \"native_demo\"\n[native]\nlibrary = \"libnative_demo.so\"\n",
        )
        .expect("native-only manifest should parse");
        assert_eq!(meta.kind, PackageKind::Native);
        assert!(meta.entry.is_empty());
    }

    #[test]
    fn hybrid_manifest_keeps_the_default_source_entry() {
        let meta = parse_package_toml(
            "name = \"hybrid_demo\"\nkind = \"hybrid\"\n[native]\nlibrary = \"libhybrid_demo.so\"\n",
        )
        .expect("hybrid manifest should parse");
        assert_eq!(meta.kind, PackageKind::Hybrid);
        assert_eq!(meta.entry, "lib.az");
        assert_eq!(meta.native.library, "libhybrid_demo.so");
    }

    #[test]
    fn mixed_manifest_alias_is_hybrid_even_with_native_library() {
        let meta = parse_package_toml(
            "name = \"mixed_demo\"\nkind = \"mixed\"\n[native]\nlibrary = \"libmixed_demo.so\"\n",
        )
        .expect("mixed manifest should parse");
        assert_eq!(meta.kind, PackageKind::Hybrid);
        assert_eq!(meta.entry, "lib.az");
    }

    #[test]
    fn native_manifest_preserves_an_explicit_wrapper_entry() {
        let meta = parse_package_toml(
            "name = \"wrapped_native\"\nkind = \"native\"\nentry = \"lib.az\"\n[native]\nlibrary = \"libwrapped_native.so\"\n",
        )
        .expect("native wrapper manifest should parse");
        assert_eq!(meta.kind, PackageKind::Native);
        assert_eq!(meta.entry, "lib.az");
    }
}

#[cfg(test)]
mod package_name_validation_tests {
    use super::validate_pkg_name;

    #[test]
    fn rejects_windows_reserved_device_names_on_every_platform() {
        for name in [
            "CON", "con.txt", "PRN", "AUX", "NUL", "COM1", "com9.log", "LPT1", "lpt9.az", "COM¹",
            "LPT²", "com1", "lPt9.txt",
        ] {
            assert!(validate_pkg_name(name).is_err(), "accepted {name}");
        }
    }

    #[test]
    fn accepts_non_reserved_com_and_lpt_names() {
        for name in ["com0", "com10", "lpt10", "company", "lptx", "com¹x"] {
            assert!(validate_pkg_name(name).is_ok(), "rejected {name}");
        }
    }

    #[test]
    fn update_backup_prefix_cannot_be_used_by_a_package() {
        let name = format!("{}demo", super::UPDATE_BACKUP_PREFIX);
        assert!(validate_pkg_name(&name).is_err());
        assert!(validate_pkg_name(".azro-update-demo").is_ok());
    }

    #[test]
    fn rejects_trailing_dot_and_accepts_portable_names() {
        assert!(validate_pkg_name("package.").is_err());
        assert!(validate_pkg_name("my_package-1.0").is_ok());
    }
}

#[cfg(test)]
mod installed_package_path_tests {
    use super::canonical_installed_package_child;
    use std::fs;
    use std::path::PathBuf;

    fn test_root(label: &str) -> PathBuf {
        let root = std::env::temp_dir().join(format!(
            "azro-package-path-{}-{}",
            std::process::id(),
            label
        ));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root).expect("create test root");
        root
    }

    #[test]
    fn resolves_a_regular_nested_package_entry() {
        let root = test_root("entry-nested");
        let source = root.join("src");
        fs::create_dir(&source).expect("create source directory");
        let entry = source.join("main.az");
        fs::write(&entry, "export answer = 42").expect("write package entry");

        assert_eq!(
            super::checked_package_entry_path(&root, "src/main.az")
                .expect("regular nested entry should resolve"),
            entry.canonicalize().expect("canonical entry")
        );
        fs::remove_dir_all(root).expect("cleanup");
    }

    #[cfg(unix)]
    #[test]
    fn rejects_symlinked_package_entry_files() {
        use std::os::unix::fs::symlink;

        let root = test_root("entry-symlink");
        let outside = root
            .parent()
            .expect("temp parent")
            .join(format!("azro-entry-outside-{}.az", std::process::id()));
        fs::write(&outside, "export secret = true").expect("write external file");
        symlink(&outside, root.join("lib.az")).expect("create entry symlink");

        assert!(super::checked_package_entry_path(&root, "lib.az").is_err());

        fs::remove_file(outside).expect("remove external file");
        fs::remove_dir_all(root).expect("cleanup");
    }

    #[test]
    fn rejects_absolute_and_parent_traversal_package_entries() {
        assert!(super::validate_package_entry_name("../outside.az").is_err());
        assert!(super::validate_package_entry_name("src/../../outside.az").is_err());
        assert!(super::validate_package_entry_name("/tmp/outside.az").is_err());
        assert!(super::validate_package_entry_name("C:\\outside.az").is_err());
    }

    #[test]
    fn accepts_a_normal_nested_relative_package_entry() {
        assert!(super::validate_package_entry_name("src/main.az").is_ok());
    }

    #[test]
    fn accepts_only_a_real_direct_package_directory() {
        let root = test_root("direct");
        let package = root.join("native_pkg");
        fs::create_dir(&package).expect("create package");
        let canonical_root = root.canonicalize().expect("canonical root");

        let resolved = canonical_installed_package_child(&canonical_root, &package, "native_pkg")
            .expect("direct package should be accepted");
        assert_eq!(resolved.parent(), Some(canonical_root.as_path()));
        assert_eq!(
            resolved.file_name().and_then(|name| name.to_str()),
            Some("native_pkg")
        );

        fs::remove_dir_all(root).expect("cleanup");
    }

    #[cfg(unix)]
    #[test]
    fn rejects_symlinked_package_directory_even_when_target_is_inside_packages_root() {
        use std::os::unix::fs::symlink;

        let root = test_root("symlink");
        let target = root.join("real_package");
        let link = root.join("alias_package");
        fs::create_dir(&target).expect("create target");
        symlink(&target, &link).expect("create package symlink");
        let canonical_root = root.canonicalize().expect("canonical root");

        assert!(
            canonical_installed_package_child(&canonical_root, &link, "alias_package").is_err()
        );

        fs::remove_dir_all(root).expect("cleanup");
    }
}

#[cfg(test)]
mod native_entry_symbol_validation_tests {
    use super::validate_native_entry_symbol;

    #[test]
    fn rejects_terminal_control_and_direction_override_characters() {
        for symbol in [
            "azro\u{1b}[2Jregister",
            "azro\nregister",
            "azro\u{202e}register",
        ] {
            assert!(
                validate_native_entry_symbol(symbol).is_err(),
                "accepted unsafe native entry symbol {symbol:?}"
            );
        }
    }

    #[test]
    fn accepts_the_default_native_entry_symbol() {
        assert!(validate_native_entry_symbol("azro_native_register").is_ok());
    }
}

#[cfg(test)]
mod native_path_validation_tests {
    use super::*;
    use std::fs;
    use std::path::PathBuf;

    fn test_package_root(label: &str) -> PathBuf {
        let root =
            std::env::temp_dir().join(format!("azro-native-path-{}-{}", std::process::id(), label));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root).expect("create package root");
        root
    }

    fn native_meta() -> PackageMeta {
        PackageMeta {
            name: "demo".into(),
            kind: PackageKind::Native,
            ..Default::default()
        }
    }

    #[test]
    fn rejects_windows_reserved_native_library_names_on_every_platform() {
        for library in [
            "CON",
            "con.dll",
            "PRN.so",
            "AUX.dylib",
            "NUL",
            "COM1.dll",
            "com9.so",
            "LPT1.dylib",
            "lpt9.dll",
        ] {
            let mut meta = native_meta();
            meta.native.library = library.to_owned();
            assert!(
                validate_native_library_name(&meta).is_err(),
                "accepted reserved native library name {library}"
            );
        }
    }

    #[test]
    fn accepts_non_reserved_com_and_lpt_native_library_names() {
        for library in [
            "com0.dll",
            "com10.dll",
            "lpt10.so",
            "company.dylib",
            "lptx.dll",
        ] {
            let mut meta = native_meta();
            meta.native.library = library.to_owned();
            assert!(
                validate_native_library_name(&meta).is_ok(),
                "rejected valid native library name {library}"
            );
        }
    }

    #[cfg(unix)]
    #[test]
    fn rejects_symlinked_native_directory() {
        use std::os::unix::fs::symlink;

        let root = test_package_root("native-dir-link");
        let actual_native = root.join("native-real");
        fs::create_dir(&actual_native).expect("create actual native directory");
        let library = resolve_native_library_path(&root, &native_meta())
            .file_name()
            .expect("library filename")
            .to_owned();
        fs::write(actual_native.join(library), b"test library").expect("create test library");
        symlink(&actual_native, root.join("native")).expect("create native directory symlink");

        assert!(checked_native_library_path(&root, &native_meta()).is_err());
        fs::remove_dir_all(root).expect("cleanup");
    }

    #[cfg(unix)]
    #[test]
    fn rejects_symlinked_native_library_even_when_target_is_inside_native_directory() {
        use std::os::unix::fs::symlink;

        let root = test_package_root("native-library-link");
        let native_dir = root.join("native");
        fs::create_dir(&native_dir).expect("create native directory");
        let requested = resolve_native_library_path(&root, &native_meta());
        let actual = native_dir.join("actual-library");
        fs::write(&actual, b"test library").expect("create actual library");
        symlink(&actual, &requested).expect("create native library symlink");

        assert!(checked_native_library_path(&root, &native_meta()).is_err());
        fs::remove_dir_all(root).expect("cleanup");
    }
}

#[cfg(test)]
mod bounded_source_read_tests {
    use super::*;
    use std::fs;

    #[test]
    fn rejects_source_larger_than_the_configured_budget() {
        let path =
            std::env::temp_dir().join(format!("azro-source-limit-{}.az", std::process::id()));
        fs::write(&path, "12345").expect("write source");
        assert!(read_source_file_with_limit(&path, 4).is_err());
        fs::remove_file(path).expect("cleanup");
    }

    #[test]
    fn accepts_source_within_the_configured_budget() {
        let path =
            std::env::temp_dir().join(format!("azro-source-limit-ok-{}.az", std::process::id()));
        fs::write(&path, "1234").expect("write source");
        assert_eq!(
            read_source_file_with_limit(&path, 4).expect("bounded source should load"),
            "1234"
        );
        fs::remove_file(path).expect("cleanup");
    }
}
