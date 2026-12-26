// azro-pkg — package management for azro lang
//
// Implements:
//   - package.toml parsing (including native library declarations)
//   - local package directory management (~/.azro/packages/)
//   - import resolution (cwd → script dir → global packages → native modules)
//   - registry reading (local registry/packages/*.toml)
//   - git-based package installation
//   - native library (Rust) loading via libloading / FFI
//
// Native library support:
//   A package can declare a `[native]` section in package.toml describing
//   a shared library (`.so` / `.dylib` / `.dll`) built from Rust (or any
//   language exporting the azro-native ABI). The library must export a
//   single entry-point symbol `azro_native_register` returning a boxed
//   `AzroNativeModule` (name + list of `(name, AzroNativeFn)` function
//   pointers). The loader converts these into azro `Value::NativeFunction`s.
//
// Does NOT implement:
//   - syntax.toml merging (planned for future)
//   - automatic downloads during program execution
use std::collections::{HashMap, HashSet};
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
    // echoed into terminal diagnostics when the symbol lookup fails.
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
    let limits = azro_interpreter::current_runtime_limits();
    let content = match read_source_file_with_limit(&path, limits.max_string_length) {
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
    // directories. Native packages must go through the interpreter's native
    // loader/consent hook, not through this source-only path resolver.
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

/// Read source code using the active interpreter's string budget.
pub fn read_source_file_bounded(path: &Path) -> Result<String, String> {
    let limits = azro_interpreter::current_runtime_limits();
    read_source_file_with_limit(path, limits.max_string_length)
}

/// Execute a resolved .az file and return its module exports.
/// A module's exports are the global variables/functions defined at the top level.
pub fn load_module_file(path: &Path) -> Result<HashMap<String, azro_interpreter::Value>, String> {
    let limits = azro_interpreter::current_runtime_limits();
    let source = read_source_file_with_limit(path, limits.max_string_length)?;

    // Parse the module.
    let module = azro_parser::parse(&source)
        .map_err(|error| format!("parse error in {}: {}", path.display(), error))?;

    // Execute the module with the active runtime limits and script directory.
    let mut interpreter = azro_interpreter::Interpreter::with_runtime_limits(limits);
    interpreter.script_dir = path.parent().map(Path::to_path_buf);
    interpreter
        .exec_module(&module)
        .map_err(|error| format!("runtime error in {}: {}", path.display(), error))?;

    // Extract globals as exports.
    let mut exports = HashMap::new();
    let globals = interpreter.globals.all_vars();
    for (name, value) in globals.iter() {
        if let azro_interpreter::Value::NativeFunction { .. } = value {
            continue;
        }
        exports.insert(name.clone(), value.clone());
    }

    Ok(exports)
}

// =========================================================================
// Native library (Rust/C) FFI support
// =========================================================================
//
// A native azro library is a shared object (.so / .dylib / .dll) that
// exports a single entry-point symbol:
//
//     pub extern "C" fn azro_native_register() -> *mut AzroNativeModule;
//
// `AzroNativeModule` is a plain C struct that the loader reads and
// converts into azro `Value::NativeFunction` entries.
//
// The native library is responsible for any internal state it needs —
// the loader simply hands the function pointers through. This means
// native libraries can use whatever Rust features they want (SIMD,
// threads, async runtimes, raw syscalls) without the interpreter
// caring.

use azro_interpreter::{AzResult, RuntimeError, Value};

/// A single native function exposed by a native azro library.
///
/// The function receives a pointer to an array of `AzroNativeValue`s
/// and a length, plus a pointer to a kwargs array and a length. It
/// returns an `AzroNativeValue` directly (no Result wrapper — errors
/// are signaled by returning a value of kind `AZRO_NATIVE_ERROR`).
///
/// This is a plain C ABI so any language that can produce a shared
/// library can implement it (Rust, C, C++, Zig, etc.).
pub type AzroNativeCallback = extern "C" fn(
    args_ptr: *const AzroNativeValue,
    args_len: usize,
    kwargs_ptr: *const AzroNativeKwarg,
    kwargs_len: usize,
) -> AzroNativeValue;

#[repr(C)]
pub struct AzroNativeFn {
    /// Name of the function (UTF-8, null-terminated). Owned by the library.
    pub name: *const std::os::raw::c_char,
    /// Nullable C function pointer; a null callback is rejected by the loader.
    pub func: Option<AzroNativeCallback>,
    /// Doc string (UTF-8, null-terminated). May be null.
    pub doc: *const std::os::raw::c_char,
}

/// A native value — the ABI representation of an Azro value.
///
/// Variants mirror the interpreter's `Value` enum in a C-friendly form.
/// During calls, argument strings borrow host memory and list arrays are
/// temporary host-owned buffers. Returned pointers borrow native-module
/// memory and must remain valid until Azro finishes copying the result.
#[repr(C)]
#[derive(Debug)]
pub struct AzroNativeValue {
    pub kind: AzroNativeValueKind,
    pub int_val: i64,
    pub float_val: f64,
    pub bool_val: u8, // 0 = false, 1 = true
    pub str_ptr: *const std::os::raw::c_char,
    pub str_len: usize,
    pub list_ptr: *const AzroNativeValue,
    pub list_len: usize,
}

impl Default for AzroNativeValue {
    fn default() -> Self {
        Self {
            kind: AzroNativeValueKind::None,
            int_val: 0,
            float_val: 0.0,
            bool_val: 0,
            str_ptr: std::ptr::null(),
            str_len: 0,
            list_ptr: std::ptr::null(),
            list_len: 0,
        }
    }
}

/// Numeric C ABI tag for an `AzroNativeValue`.
///
/// This is a transparent integer newtype rather than a Rust enum so an
/// extension returning an unknown tag is rejected safely instead of creating
/// an invalid Rust enum discriminant (which would be undefined behavior).
#[repr(transparent)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AzroNativeValueKind(pub i32);

impl AzroNativeValueKind {
    #[allow(non_upper_case_globals)]
    pub const None: Self = Self(0);
    #[allow(non_upper_case_globals)]
    pub const Int: Self = Self(1);
    #[allow(non_upper_case_globals)]
    pub const Float: Self = Self(2);
    #[allow(non_upper_case_globals)]
    pub const Bool: Self = Self(3);
    #[allow(non_upper_case_globals)]
    pub const Str: Self = Self(4);
    #[allow(non_upper_case_globals)]
    pub const List: Self = Self(5);
    #[allow(non_upper_case_globals)]
    pub const Error: Self = Self(6);
}

impl AzroNativeValue {
    /// Build a `None` value.
    pub fn none() -> Self {
        Self::default()
    }
    /// Build an `Int` value.
    pub fn int(n: i64) -> Self {
        Self {
            kind: AzroNativeValueKind::Int,
            int_val: n,
            ..Default::default()
        }
    }
    /// Build a `Float` value.
    pub fn float(n: f64) -> Self {
        Self {
            kind: AzroNativeValueKind::Float,
            float_val: n,
            ..Default::default()
        }
    }
    /// Build a `Bool` value.
    pub fn bool(b: bool) -> Self {
        Self {
            kind: AzroNativeValueKind::Bool,
            bool_val: if b { 1 } else { 0 },
            ..Default::default()
        }
    }
    /// Build a `Str` value from a borrowed `&str`.
    ///
    /// For a returned value, the source must outlive the native callback and
    /// Azro's immediate result conversion. Use static or module-owned storage;
    /// a pointer into a local variable that is dropped on return is invalid.
    pub fn str_ref(s: &str) -> Self {
        Self {
            kind: AzroNativeValueKind::Str,
            str_ptr: s.as_ptr() as *const std::os::raw::c_char,
            str_len: s.len(),
            ..Default::default()
        }
    }
    /// Build an `Error` value from a borrowed `&str` message.
    ///
    /// The message must remain valid until Azro has copied the callback result.
    pub fn error_ref(msg: &str) -> Self {
        Self {
            kind: AzroNativeValueKind::Error,
            str_ptr: msg.as_ptr() as *const std::os::raw::c_char,
            str_len: msg.len(),
            ..Default::default()
        }
    }
    /// Build a `List` value from a borrowed slice of `AzroNativeValue`s.
    ///
    /// The slice and all nested pointers must remain valid until Azro has
    /// copied the callback result. This is a borrowed view, not an owned list.
    pub fn list_ref(items: &[AzroNativeValue]) -> Self {
        Self {
            kind: AzroNativeValueKind::List,
            list_ptr: items.as_ptr(),
            list_len: items.len(),
            ..Default::default()
        }
    }
}

/// A single keyword argument passed to a native function.
#[repr(C)]
#[derive(Debug, Default)]
pub struct AzroNativeKwarg {
    pub key_ptr: *const std::os::raw::c_char,
    pub key_len: usize,
    pub value: AzroNativeValue,
}

/// A native module — a name plus a list of exported functions.
///
/// The registration symbol returns a pointer to this descriptor. The
/// descriptor, function table, names, and documentation strings must remain
/// valid until the loader finishes copying them. If the descriptor is
/// heap-allocated, export `azro_native_release_module` so the loader can
/// reclaim it on success and error paths. Without that symbol, the descriptor
/// must be static or otherwise owned for the lifetime of the library.
#[repr(C)]
pub struct AzroNativeModule {
    /// Module name (UTF-8, null-terminated). Should match the package name.
    pub name: *const std::os::raw::c_char,
    /// Pointer to the first `AzroNativeFn` in the function list.
    pub fns_ptr: *const AzroNativeFn,
    /// Number of functions in the list.
    pub fns_len: usize,
}

/// Type of the optional descriptor-release symbol.
///
/// If a native extension allocates its `AzroNativeModule` descriptor, it
/// should export `azro_native_release_module` with this signature. Extensions
/// that omit the symbol must return a static/library-owned descriptor.
pub type AzroNativeReleaseFn = unsafe extern "C" fn(*mut AzroNativeModule);

struct NativeModuleDescriptorGuard {
    module: *mut AzroNativeModule,
    release: Option<AzroNativeReleaseFn>,
}

impl NativeModuleDescriptorGuard {
    fn new(
        module: *mut AzroNativeModule,
        release: Option<AzroNativeReleaseFn>,
    ) -> Result<Self, String> {
        if module.is_null() {
            return Err("native registration returned a null module descriptor".into());
        }
        if !(module as usize).is_multiple_of(std::mem::align_of::<AzroNativeModule>()) {
            return Err("native registration returned a misaligned module descriptor".into());
        }
        Ok(Self { module, release })
    }

    fn module(&self) -> &AzroNativeModule {
        // SAFETY: the descriptor is required to remain valid until this guard
        // is dropped. The native registration contract guarantees that.
        unsafe { &*self.module }
    }
}

impl Drop for NativeModuleDescriptorGuard {
    fn drop(&mut self) {
        if let Some(release) = self.release {
            // SAFETY: the matching extension-provided release callback owns
            // the descriptor allocation and is called while its library is
            // still retained by the loader.
            unsafe { release(self.module) };
        }
    }
}

/// Type of the entry-point symbol that every native azro library must export.
pub type AzroRegisterFn = unsafe extern "C" fn() -> *mut AzroNativeModule;

const MAX_NATIVE_VALUE_DEPTH: usize = 128;

/// Convert a `AzroNativeValue` (C ABI) into an owned Azro value.
///
/// Returned pointers are borrowed from the native module and must remain valid
/// until this conversion finishes. Lengths, nesting, and cyclic list graphs are
/// checked before host allocations are made.
fn native_value_to_value(v: &AzroNativeValue) -> AzResult<Value> {
    let limits = azro_interpreter::current_runtime_limits();
    let mut active_lists = HashSet::new();
    let mut total_elements = 0usize;
    let mut total_string_bytes = 0usize;
    native_value_to_value_inner(
        v,
        &limits,
        0,
        &mut active_lists,
        &mut total_elements,
        &mut total_string_bytes,
    )
}

fn native_value_to_value_inner(
    value: &AzroNativeValue,
    limits: &azro_interpreter::RuntimeLimits,
    depth: usize,
    active_lists: &mut HashSet<usize>,
    total_elements: &mut usize,
    total_string_bytes: &mut usize,
) -> AzResult<Value> {
    if depth > MAX_NATIVE_VALUE_DEPTH {
        return Err(RuntimeError::TypeError {
            msg: "native value nesting exceeds the ABI depth limit".into(),
        });
    }

    unsafe {
        match value.kind {
            AzroNativeValueKind::None => Ok(Value::None),
            AzroNativeValueKind::Int => Ok(Value::Int(value.int_val)),
            AzroNativeValueKind::Float => Ok(Value::Float(value.float_val)),
            AzroNativeValueKind::Bool => match value.bool_val {
                0 => Ok(Value::Bool(false)),
                1 => Ok(Value::Bool(true)),
                _ => Err(RuntimeError::TypeError {
                    msg: format!(
                        "native function returned invalid boolean value {} (expected 0 or 1)",
                        value.bool_val
                    ),
                }),
            },
            AzroNativeValueKind::Str => {
                if value.str_len == 0 {
                    return Ok(Value::Str(String::new()));
                }
                if value.str_ptr.is_null() {
                    return Err(RuntimeError::TypeError {
                        msg: "native string has a null pointer and non-zero length".into(),
                    });
                }
                let total = total_string_bytes
                    .checked_add(value.str_len)
                    .ok_or_else(|| RuntimeError::TypeError {
                        msg: "native string byte count overflowed".into(),
                    })?;
                if value.str_len > limits.max_string_length
                    || value.str_len > isize::MAX as usize
                    || total > limits.max_string_length
                {
                    return Err(RuntimeError::TypeError {
                        msg: "native result strings exceed the aggregate runtime string limit"
                            .into(),
                    });
                }
                *total_string_bytes = total;
                let bytes = std::slice::from_raw_parts(value.str_ptr as *const u8, value.str_len);
                let text = std::str::from_utf8(bytes).map_err(|_| RuntimeError::TypeError {
                    msg: "native function returned invalid UTF-8 string".into(),
                })?;
                Ok(Value::Str(text.to_owned()))
            }
            AzroNativeValueKind::List => {
                if value.list_len == 0 {
                    return Ok(Value::List(std::rc::Rc::new(std::cell::RefCell::new(
                        Vec::new(),
                    ))));
                }
                if value.list_ptr.is_null() {
                    return Err(RuntimeError::TypeError {
                        msg: "native list has a null pointer and non-zero length".into(),
                    });
                }
                if !(value.list_ptr as usize)
                    .is_multiple_of(std::mem::align_of::<AzroNativeValue>())
                {
                    return Err(RuntimeError::TypeError {
                        msg: "native list pointer is not correctly aligned".into(),
                    });
                }
                let total = total_elements.checked_add(value.list_len).ok_or_else(|| {
                    RuntimeError::TypeError {
                        msg: "native result element count overflowed".into(),
                    }
                })?;
                if value.list_len > limits.max_collection_size
                    || value.list_len > isize::MAX as usize / std::mem::size_of::<AzroNativeValue>()
                    || total > limits.max_collection_size
                {
                    return Err(RuntimeError::TypeError {
                        msg:
                            "native result list tree exceeds the aggregate runtime collection limit"
                                .into(),
                    });
                }
                *total_elements = total;

                let identity = value.list_ptr as usize;
                if !active_lists.insert(identity) {
                    return Err(RuntimeError::TypeError {
                        msg: "native function returned a cyclic list".into(),
                    });
                }

                let converted = (|| -> AzResult<Value> {
                    let slice = std::slice::from_raw_parts(value.list_ptr, value.list_len);
                    let mut items = Vec::new();
                    items.try_reserve_exact(value.list_len).map_err(|_| {
                        RuntimeError::SizeLimitExceeded {
                            limit: limits.max_collection_size,
                        }
                    })?;
                    for item in slice {
                        items.push(native_value_to_value_inner(
                            item,
                            limits,
                            depth + 1,
                            active_lists,
                            total_elements,
                            total_string_bytes,
                        )?);
                    }
                    Ok(Value::List(std::rc::Rc::new(std::cell::RefCell::new(
                        items,
                    ))))
                })();
                active_lists.remove(&identity);
                converted
            }
            AzroNativeValueKind::Error => {
                if value.str_len == 0 {
                    return Err(RuntimeError::TypeError {
                        msg: "native function error".into(),
                    });
                }
                if value.str_ptr.is_null() {
                    return Err(RuntimeError::TypeError {
                        msg: "native error has a null message pointer".into(),
                    });
                }
                let total = total_string_bytes
                    .checked_add(value.str_len)
                    .ok_or_else(|| RuntimeError::TypeError {
                        msg: "native error message byte count overflowed".into(),
                    })?;
                if value.str_len > limits.max_string_length
                    || value.str_len > isize::MAX as usize
                    || total > limits.max_string_length
                {
                    return Err(RuntimeError::TypeError {
                        msg: "native error message exceeds the aggregate runtime string limit"
                            .into(),
                    });
                }
                *total_string_bytes = total;
                let bytes = std::slice::from_raw_parts(value.str_ptr as *const u8, value.str_len);
                let message = String::from_utf8_lossy(bytes).into_owned();
                Err(RuntimeError::TypeError { msg: message })
            }
            _ => Err(RuntimeError::TypeError {
                msg: format!(
                    "native function returned unknown value kind {}",
                    value.kind.0
                ),
            }),
        }
    }
}

/// Owns every list backing buffer passed to one native call.
///
/// Keeping the allocations separately from the ABI descriptors means native
/// code cannot redirect cleanup by mutating a descriptor's pointer or length.
#[derive(Default)]
struct NativeValueArena {
    lists: Vec<Box<[AzroNativeValue]>>,
    max_elements: usize,
    total_elements: usize,
    max_string_bytes: usize,
    total_string_bytes: usize,
}

impl NativeValueArena {
    fn new(limits: &azro_interpreter::RuntimeLimits, root_values: usize) -> AzResult<Self> {
        if root_values > limits.max_collection_size {
            return Err(RuntimeError::TypeError {
                msg: "native call argument count exceeds the runtime collection limit".into(),
            });
        }
        Ok(Self {
            lists: Vec::new(),
            max_elements: limits.max_collection_size,
            total_elements: root_values,
            max_string_bytes: limits.max_string_length,
            total_string_bytes: 0,
        })
    }

    fn track_string(&mut self, length: usize) -> AzResult<()> {
        let total =
            self.total_string_bytes
                .checked_add(length)
                .ok_or_else(|| RuntimeError::TypeError {
                    msg: "native call string byte count overflowed".into(),
                })?;
        if total > self.max_string_bytes {
            return Err(RuntimeError::TypeError {
                msg: "native call strings exceed the aggregate runtime string limit".into(),
            });
        }
        self.total_string_bytes = total;
        Ok(())
    }

    /// Reserve list elements before allocating their converted ABI descriptors.
    /// Failed conversion discards the whole arena, so reservations need no rollback.
    fn reserve_list_elements(&mut self, count: usize) -> AzResult<()> {
        let total =
            self.total_elements
                .checked_add(count)
                .ok_or_else(|| RuntimeError::TypeError {
                    msg: "native call collection element count overflowed".into(),
                })?;
        if total > self.max_elements {
            return Err(RuntimeError::TypeError {
                msg: "native call list tree exceeds the aggregate runtime collection limit".into(),
            });
        }
        self.total_elements = total;
        Ok(())
    }

    fn store_list(&mut self, items: Vec<AzroNativeValue>) -> AzroNativeValue {
        if items.is_empty() {
            return AzroNativeValue {
                kind: AzroNativeValueKind::List,
                ..Default::default()
            };
        }

        let boxed = items.into_boxed_slice();
        let pointer = boxed.as_ptr();
        let length = boxed.len();
        self.lists.push(boxed);
        AzroNativeValue {
            kind: AzroNativeValueKind::List,
            list_ptr: pointer,
            list_len: length,
            ..Default::default()
        }
    }
}

fn native_callback(
    descriptor: &AzroNativeFn,
    module_name: &str,
    function_name: &str,
) -> Result<AzroNativeCallback, String> {
    descriptor.func.ok_or_else(|| {
        format!(
            "native module '{}' exports '{}' with a null function pointer",
            module_name, function_name
        )
    })
}

/// Convert an Azro value into an ABI value for one synchronous native call.
///
/// String pointers borrow the source Azro string. List pointers refer to
/// buffers owned by `arena`, which outlives the native call and result copy.
/// Native code must not retain or mutate these borrowed pointers.
fn value_to_native_value(
    value: &Value,
    limits: &azro_interpreter::RuntimeLimits,
    active_lists: &mut HashSet<usize>,
    arena: &mut NativeValueArena,
) -> AzResult<AzroNativeValue> {
    value_to_native_value_inner(value, limits, 0, active_lists, arena)
}

fn value_to_native_value_inner(
    value: &Value,
    limits: &azro_interpreter::RuntimeLimits,
    depth: usize,
    active_lists: &mut HashSet<usize>,
    arena: &mut NativeValueArena,
) -> AzResult<AzroNativeValue> {
    if depth > MAX_NATIVE_VALUE_DEPTH {
        return Err(RuntimeError::TypeError {
            msg: "Azro value nesting exceeds the native ABI depth limit".into(),
        });
    }

    match value {
        Value::None => Ok(AzroNativeValue::none()),
        Value::Int(number) => Ok(AzroNativeValue::int(*number)),
        Value::Float(number) => Ok(AzroNativeValue::float(*number)),
        Value::Bool(boolean) => Ok(AzroNativeValue::bool(*boolean)),
        Value::Str(text) => {
            if text.len() > limits.max_string_length {
                return Err(RuntimeError::TypeError {
                    msg: "string argument exceeds the runtime string limit".into(),
                });
            }
            arena.track_string(text.len())?;
            Ok(AzroNativeValue::str_ref(text))
        }
        Value::List(list) => {
            let identity = std::rc::Rc::as_ptr(list) as usize;
            if !active_lists.insert(identity) {
                return Err(RuntimeError::TypeError {
                    msg: "cyclic Azro lists cannot be passed to native functions".into(),
                });
            }

            let borrowed = match list.try_borrow() {
                Ok(values) => values,
                Err(_) => {
                    active_lists.remove(&identity);
                    return Err(RuntimeError::TypeError {
                        msg: "cannot borrow a mutably borrowed list for native conversion".into(),
                    });
                }
            };
            if borrowed.len() > limits.max_collection_size
                || borrowed.len() > isize::MAX as usize / std::mem::size_of::<AzroNativeValue>()
            {
                active_lists.remove(&identity);
                return Err(RuntimeError::TypeError {
                    msg: "list argument exceeds the runtime collection or address-space limit"
                        .into(),
                });
            }

            // Account for this list before allocating its ABI descriptor vector.
            arena.reserve_list_elements(borrowed.len())?;
            let mut native_items = Vec::new();
            native_items
                .try_reserve_exact(borrowed.len())
                .map_err(|_| RuntimeError::SizeLimitExceeded {
                    limit: limits.max_collection_size,
                })?;
            for item in borrowed.iter() {
                match value_to_native_value_inner(item, limits, depth + 1, active_lists, arena) {
                    Ok(native_item) => native_items.push(native_item),
                    Err(error) => {
                        active_lists.remove(&identity);
                        return Err(error);
                    }
                }
            }
            active_lists.remove(&identity);
            Ok(arena.store_list(native_items))
        }
        // Functions, instances, classes, tuples, and dictionaries are not
        // represented by the current native ABI; fail rather than silently
        // converting them to null and changing program semantics.
        _ => Err(RuntimeError::TypeError {
            msg: format!(
                "native ABI does not support Azro value type '{}'",
                azro_interpreter::type_name(value)
            ),
        }),
    }
}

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

/// Validate a native entry-point symbol before passing it to the dynamic
/// loader or including it in diagnostics. Symbols must be bounded, non-empty,
/// NUL-free, and safe to print in a terminal.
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

/// Copy a bounded NUL-terminated UTF-8 string from a native module.
///
/// # Safety
/// When non-null, `pointer` must point to a readable NUL-terminated byte
/// string whose terminator occurs within `max_bytes`. Every byte through that
/// terminator must belong to one readable allocation that remains valid for
/// this call. This helper cannot validate an arbitrary or dangling pointer.
unsafe fn read_native_c_string(
    pointer: *const std::os::raw::c_char,
    max_bytes: usize,
    description: &str,
) -> Result<String, String> {
    if pointer.is_null() {
        return Err(format!("native {} pointer is null", description));
    }

    let bytes = pointer.cast::<u8>();
    let mut length = None;
    for offset in 0..=max_bytes {
        if unsafe { bytes.add(offset).read() } == 0 {
            length = Some(offset);
            break;
        }
    }
    let length = length.ok_or_else(|| {
        format!(
            "native {} is not NUL-terminated within {} bytes",
            description, max_bytes
        )
    })?;
    if length == 0 {
        return Err(format!("native {} is empty", description));
    }

    let value = unsafe { std::slice::from_raw_parts(bytes, length) };
    let value = std::str::from_utf8(value)
        .map_err(|error| format!("native {} is not valid UTF-8: {}", description, error))?;
    Ok(value.to_owned())
}

/// Read and validate the native module's required UTF-8 name.
///
/// # Safety
/// `name_ptr` must point to at least 129 readable bytes in one allocation,
/// owned by the loaded library, and remain valid until this function returns.
unsafe fn read_native_module_name(
    name_ptr: *const std::os::raw::c_char,
    expected_name: &str,
) -> Result<String, String> {
    let name = unsafe { read_native_c_string(name_ptr, 128, "module name")? };
    if name != expected_name {
        return Err(format!(
            "native library identity mismatch: manifest declares '{}', library exports '{}'",
            expected_name, name
        ));
    }
    Ok(name)
}

fn validate_native_function_table(
    module_name: &str,
    functions: *const AzroNativeFn,
    length: usize,
) -> Result<(), String> {
    if length > 4096 {
        return Err(format!(
            "native module '{}' declares too many functions ({})",
            module_name, length
        ));
    }
    if length > 0 && functions.is_null() {
        return Err(format!(
            "native module '{}' has a null function table with non-zero length",
            module_name
        ));
    }
    if length > 0 && !(functions as usize).is_multiple_of(std::mem::align_of::<AzroNativeFn>()) {
        return Err(format!(
            "native module '{}' has a misaligned function table",
            module_name
        ));
    }
    Ok(())
}

fn validate_native_function_name(module_name: &str, function_name: &str) -> Result<(), String> {
    if sanitize_terminal_text(function_name, 128) != function_name {
        return Err(format!(
            "native module '{}' exports a function name containing terminal control or text-direction characters",
            module_name
        ));
    }
    Ok(())
}

/// Load a trusted native (Rust/C) extension and register it with the
/// interpreter. Native extensions execute with the full privileges of the
/// hosting process; RuntimeLimits do not isolate native code.
///
/// The library must export `azro_native_register` (or the symbol
/// configured via `meta.native.entry_symbol`) returning a
/// `*mut AzroNativeModule`.
///
/// Returns the module name and the list of function names registered.
///
/// # Safety
/// This function loads arbitrary shared-library code and calls into it.
/// Only load extensions whose source and build process you trust.
pub unsafe fn load_native_module(pkg_dir: &Path, meta: &PackageMeta) -> Result<String, String> {
    validate_native_library_name(meta)?;
    validate_native_entry_symbol(&meta.native.entry_symbol)?;

    validate_pkg_name(&meta.name)?;
    let lib_path = checked_native_library_path(pkg_dir, meta)?;

    // Load the shared library
    let lib = unsafe {
        libloading::Library::new(&lib_path).map_err(|e| {
            format!(
                "failed to load native library {}: {}",
                lib_path.display(),
                e
            )
        })?
    };

    // Look up the entry-point symbol
    let symbol_bytes = meta.native.entry_symbol.as_bytes();
    let register_fn: libloading::Symbol<AzroRegisterFn> = unsafe {
        // libloading requires a null-terminated symbol name as &[u8]
        let mut c_name: Vec<u8> = symbol_bytes.to_vec();
        c_name.push(0);
        lib.get(c_name.as_slice()).map_err(|e| {
            format!(
                "symbol '{}' not found in native library {}: {}",
                meta.native.entry_symbol,
                lib_path.display(),
                e
            )
        })?
    };

    // Copy the entry point and release the temporary Symbol borrow before
    // moving the library handle into an Arc retained by registered callbacks.
    let register_fn_ptr: AzroRegisterFn = *register_fn;
    // The Symbol borrow ends after its last use above (non-lexical lifetimes),
    // so the library handle can now be moved into the shared Arc.
    let library = std::sync::Arc::new(lib);

    // Call the entry-point to get the module descriptor. If the library
    // exports a matching release function, the guard reclaims heap-allocated
    // descriptors on both success and every error path.
    let module_ptr = unsafe { register_fn_ptr() };
    let release_module = unsafe {
        library
            .get::<AzroNativeReleaseFn>(b"azro_native_release_module\0")
            .ok()
            .map(|symbol| *symbol)
    };
    let module_guard = NativeModuleDescriptorGuard::new(module_ptr, release_module)?;
    let module = module_guard.module();

    // A module identity is mandatory. Do not silently substitute the
    // package name when the native descriptor omits it.
    let module_name = unsafe { read_native_module_name(module.name, &meta.name)? };

    // Validate length, nullness, and alignment before constructing a slice.
    validate_native_function_table(&module_name, module.fns_ptr, module.fns_len)?;
    let fns_slice = if module.fns_len == 0 {
        &[][..]
    } else {
        unsafe { std::slice::from_raw_parts(module.fns_ptr, module.fns_len) }
    };

    let mut members: HashMap<String, azro_interpreter::Value> = HashMap::new();

    for fn_desc in fns_slice {
        if fn_desc.name.is_null() {
            return Err(format!(
                "native module '{}' contains a function with a null name",
                module_name
            ));
        }
        let fn_name = unsafe { read_native_c_string(fn_desc.name, 128, "function name")? };
        validate_native_function_name(&module_name, &fn_name)?;
        if members.contains_key(&fn_name) {
            return Err(format!(
                "native module '{}' exports duplicate function '{}'",
                module_name, fn_name
            ));
        }

        let func_ptr = native_callback(fn_desc, &module_name, &fn_name)?;
        let captured_name = fn_name.clone();
        let library_guard = std::sync::Arc::clone(&library);
        let value = azro_interpreter::native_function(
            &format!("{}.{}", module_name, captured_name),
            move |args: Vec<Value>, kwargs: Vec<(String, Value)>| -> AzResult<Value> {
                // Retain the shared library for as long as this callback exists.
                let _keep_library_loaded = &library_guard;
                let limits = azro_interpreter::current_runtime_limits();
                if args.len() > limits.max_collection_size
                    || kwargs.len() > limits.max_collection_size
                {
                    return Err(RuntimeError::TypeError {
                        msg: "native call argument count exceeds the runtime collection limit"
                            .into(),
                    });
                }

                let mut arena =
                    NativeValueArena::new(&limits, args.len().saturating_add(kwargs.len()))?;
                let mut active_lists = HashSet::new();
                let mut native_args = Vec::with_capacity(args.len());
                for argument in &args {
                    native_args.push(value_to_native_value(
                        argument,
                        &limits,
                        &mut active_lists,
                        &mut arena,
                    )?);
                }

                let mut native_kwargs = Vec::with_capacity(kwargs.len());
                for (key, value) in &kwargs {
                    if key.len() > limits.max_string_length {
                        return Err(RuntimeError::TypeError {
                            msg: "native keyword name exceeds the runtime string limit".into(),
                        });
                    }
                    arena.track_string(key.len())?;
                    native_kwargs.push(AzroNativeKwarg {
                        key_ptr: key.as_ptr() as *const std::os::raw::c_char,
                        key_len: key.len(),
                        value: value_to_native_value(
                            value,
                            &limits,
                            &mut active_lists,
                            &mut arena,
                        )?,
                    });
                }

                let result = func_ptr(
                    native_args.as_ptr(),
                    native_args.len(),
                    native_kwargs.as_ptr(),
                    native_kwargs.len(),
                );

                // Clone the result while borrowed input buffers are still alive.
                // A native function may legally return a borrowed input value.
                let converted_result = native_value_to_value(&result);

                // `arena` owns all temporary list buffers and releases them
                // without consulting descriptors that native code may have altered.
                drop(arena);

                converted_result
            },
        );

        members.insert(fn_name, value);
    }

    // Register the module with the interpreter
    azro_interpreter::register_module(&module_name, members);

    // Each registered callback owns an Arc to the library. This keeps the
    // machine code mapped while any callback remains reachable, without
    // permanently leaking one library handle per import.

    Ok(format!(
        "loaded native module '{}' ({} functions)",
        module_name,
        fns_slice.len()
    ))
}

/// Resolve and load a trusted native module by package name.
///
/// # Safety
/// Loading a shared library executes arbitrary native code with the
/// privileges of the current process. The caller must trust the package,
/// its binary artifact, and its ABI implementation.
pub unsafe fn load_installed_native_module(name: &str) -> Result<String, String> {
    let pkg_dir = installed_package_dir(name)?;
    let meta = read_package_meta(&pkg_dir)?;
    if meta.name != name {
        return Err(format!(
            "installed package name mismatch: requested '{}', manifest declares '{}'",
            name, meta.name
        ));
    }
    if meta.kind == azro_interpreter_compat::PackageKindCompat::Az {
        return Err(format!(
            "package '{}' is not a native module (kind = az)",
            name
        ));
    }
    // SAFETY: the caller accepts the native-code trust contract documented above.
    unsafe { load_native_module(&pkg_dir, &meta) }
}

/// Small helper module to break the cyclic dependency between
/// azro-pkg and the interpreter crate for the `PackageKind` type.
///
/// We can't import `PackageKind` from azro-pkg into the interpreter
/// (that would create a cycle), so we re-export a compatible enum here.
mod azro_interpreter_compat {
    pub use super::PackageKind as PackageKindCompat;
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
mod native_ffi_conversion_tests {
    use super::*;

    #[test]
    fn releases_heap_allocated_module_descriptor_when_guard_drops() {
        use std::sync::atomic::{AtomicUsize, Ordering};

        static RELEASE_COUNT: AtomicUsize = AtomicUsize::new(0);

        unsafe extern "C" fn release(module: *mut AzroNativeModule) {
            // SAFETY: the pointer is the descriptor this test created with
            // `Box::into_raw`. It is handed to exactly one guard, so it stays
            // valid, aligned and unaliased until the guard drops and releases
            // it once.
            unsafe {
                if !module.is_null() {
                    drop(Box::from_raw(module));
                    RELEASE_COUNT.fetch_add(1, Ordering::SeqCst);
                }
            }
        }

        let before = RELEASE_COUNT.load(Ordering::SeqCst);
        let module = Box::into_raw(Box::new(AzroNativeModule {
            name: std::ptr::null(),
            fns_ptr: std::ptr::null(),
            fns_len: 0,
        }));
        {
            let _guard = NativeModuleDescriptorGuard::new(module, Some(release))
                .expect("nonnull descriptor should be accepted");
        }
        assert_eq!(RELEASE_COUNT.load(Ordering::SeqCst), before + 1);
    }

    #[test]
    fn rejects_unterminated_native_module_name_within_limit() {
        let bytes = [b'a'; 129];
        assert!(
            unsafe {
                read_native_module_name(bytes.as_ptr() as *const std::os::raw::c_char, "demo")
            }
            .is_err()
        );
    }

    #[test]
    fn rejects_unterminated_native_function_name_within_limit() {
        let bytes = [b'a'; 129];
        assert!(
            unsafe {
                read_native_c_string(
                    bytes.as_ptr() as *const std::os::raw::c_char,
                    128,
                    "function name",
                )
            }
            .is_err()
        );
    }

    #[test]
    fn rejects_null_native_module_name() {
        assert!(unsafe { read_native_module_name(std::ptr::null(), "demo") }.is_err());
    }

    #[test]
    fn requires_native_module_name_to_match_package() {
        let name = b"other_module\0";
        assert!(
            unsafe {
                read_native_module_name(name.as_ptr() as *const std::os::raw::c_char, "demo")
            }
            .is_err()
        );
    }

    #[test]
    fn accepts_the_expected_native_module_name() {
        let name = b"demo\0";
        assert_eq!(
            unsafe {
                read_native_module_name(name.as_ptr() as *const std::os::raw::c_char, "demo")
            }
            .expect("matching module name"),
            "demo"
        );
    }

    #[test]
    fn rejects_misaligned_native_module_descriptor_pointer() {
        assert!(
            NativeModuleDescriptorGuard::new(
                std::ptr::dangling_mut::<AzroNativeModule>()
                    .cast::<u8>()
                    .wrapping_add(1)
                    .cast(),
                None
            )
            .is_err()
        );
    }

    #[test]
    fn rejects_misaligned_native_function_table_pointer() {
        assert!(
            validate_native_function_table(
                "demo",
                std::ptr::dangling::<AzroNativeFn>()
                    .cast::<u8>()
                    .wrapping_add(1)
                    .cast(),
                1
            )
            .is_err()
        );
    }

    #[test]
    fn rejects_native_function_names_with_direction_overrides() {
        assert!(validate_native_function_name("demo", "run\u{202e}evil").is_err());
    }

    #[test]
    fn accepts_plain_native_function_names() {
        assert!(validate_native_function_name("demo", "run_native").is_ok());
    }

    #[test]
    fn rejects_null_native_callback_pointer() {
        let descriptor = AzroNativeFn {
            name: std::ptr::null(),
            func: None,
            doc: std::ptr::null(),
        };
        assert!(native_callback(&descriptor, "sample", "run").is_err());
    }

    #[test]
    fn rejects_cyclic_azro_lists_before_native_conversion() {
        let values = std::rc::Rc::new(std::cell::RefCell::new(Vec::new()));
        values.borrow_mut().push(Value::List(values.clone()));

        let limits = azro_interpreter::RuntimeLimits::default();
        let mut arena = NativeValueArena::new(&limits, 0).expect("valid test arena");
        let mut active_lists = HashSet::new();
        let converted = value_to_native_value(
            &Value::List(values.clone()),
            &limits,
            &mut active_lists,
            &mut arena,
        );
        assert!(converted.is_err());
        assert!(arena.lists.is_empty());

        // Break the intentional test cycle so the Rc allocation is reclaimed.
        values.borrow_mut().clear();
    }

    #[test]
    fn rejects_input_list_tree_over_aggregate_element_budget() {
        let limits = azro_interpreter::RuntimeLimits {
            max_collection_size: 3,
            ..Default::default()
        };
        let inner_a = Value::List(std::rc::Rc::new(std::cell::RefCell::new(vec![
            Value::Int(1),
            Value::Int(2),
        ])));
        let inner_b = Value::List(std::rc::Rc::new(std::cell::RefCell::new(vec![
            Value::Int(3),
            Value::Int(4),
        ])));
        let outer = Value::List(std::rc::Rc::new(std::cell::RefCell::new(vec![
            inner_a, inner_b,
        ])));
        let mut arena = NativeValueArena::new(&limits, 1).expect("valid test arena");
        let mut active_lists = HashSet::new();

        assert!(value_to_native_value(&outer, &limits, &mut active_lists, &mut arena).is_err());
        // The outer list reserves its two slots; the first nested list is
        // rejected before allocating or storing any child descriptor buffer.
        assert_eq!(arena.total_elements, 3);
        assert!(arena.lists.is_empty());
    }

    #[test]
    fn rejects_input_strings_over_aggregate_byte_budget() {
        let limits = azro_interpreter::RuntimeLimits {
            max_string_length: 3,
            ..Default::default()
        };
        let values = Value::List(std::rc::Rc::new(std::cell::RefCell::new(vec![
            Value::Str("ab".into()),
            Value::Str("cd".into()),
        ])));
        let mut arena = NativeValueArena::new(&limits, 1).expect("valid test arena");
        let mut active_lists = HashSet::new();

        assert!(value_to_native_value(&values, &limits, &mut active_lists, &mut arena).is_err());
    }

    #[test]
    fn rejects_invalid_native_boolean_payloads() {
        for invalid in [2, 255] {
            let value = AzroNativeValue {
                kind: AzroNativeValueKind::Bool,
                bool_val: invalid,
                ..Default::default()
            };
            assert!(native_value_to_value(&value).is_err());
        }

        for (payload, expected) in [(0, false), (1, true)] {
            let value = AzroNativeValue {
                kind: AzroNativeValueKind::Bool,
                bool_val: payload,
                ..Default::default()
            };
            assert!(matches!(
                native_value_to_value(&value),
                Ok(Value::Bool(actual)) if actual == expected
            ));
        }
    }

    #[test]
    fn rejects_unknown_native_value_kind_without_invalid_enum_discriminant() {
        let invalid = AzroNativeValue {
            kind: AzroNativeValueKind(99),
            ..Default::default()
        };
        assert!(native_value_to_value(&invalid).is_err());
    }

    #[test]
    fn rejects_native_list_with_null_pointer_and_nonzero_length() {
        let native = AzroNativeValue {
            kind: AzroNativeValueKind::List,
            list_ptr: std::ptr::null(),
            list_len: 1,
            ..Default::default()
        };
        assert!(native_value_to_value(&native).is_err());
    }

    #[test]
    fn rejects_misaligned_native_result_list_pointer() {
        let native = AzroNativeValue {
            kind: AzroNativeValueKind::List,
            list_ptr: std::ptr::dangling::<AzroNativeValue>()
                .cast::<u8>()
                .wrapping_add(1)
                .cast(),
            list_len: 1,
            ..Default::default()
        };
        assert!(native_value_to_value(&native).is_err());
    }

    #[test]
    fn rejects_native_list_tree_over_aggregate_element_budget() {
        let limits = azro_interpreter::RuntimeLimits {
            max_collection_size: 3,
            ..Default::default()
        };
        let mut active_lists = HashSet::new();
        let mut total_elements = 0usize;
        let mut total_string_bytes = 0usize;

        let children = [AzroNativeValue::int(1), AzroNativeValue::int(2)];
        let root_items = [
            AzroNativeValue {
                kind: AzroNativeValueKind::List,
                list_ptr: children.as_ptr(),
                list_len: children.len(),
                ..Default::default()
            },
            AzroNativeValue {
                kind: AzroNativeValueKind::List,
                list_ptr: children.as_ptr(),
                list_len: children.len(),
                ..Default::default()
            },
        ];
        let root = AzroNativeValue {
            kind: AzroNativeValueKind::List,
            list_ptr: root_items.as_ptr(),
            list_len: root_items.len(),
            ..Default::default()
        };

        assert!(
            native_value_to_value_inner(
                &root,
                &limits,
                0,
                &mut active_lists,
                &mut total_elements,
                &mut total_string_bytes,
            )
            .is_err()
        );
    }

    #[test]
    fn rejects_cyclic_native_result_lists() {
        let mut items = vec![AzroNativeValue::default()].into_boxed_slice();
        let pointer = items.as_ptr();
        items[0] = AzroNativeValue {
            kind: AzroNativeValueKind::List,
            list_ptr: pointer,
            list_len: 1,
            ..Default::default()
        };

        assert!(native_value_to_value(&items[0]).is_err());
    }

    #[test]
    fn arena_retains_nested_allocations_independently_of_abi_descriptors() {
        let nested = Value::List(std::rc::Rc::new(std::cell::RefCell::new(vec![Value::Int(
            7,
        )])));
        let outer = Value::List(std::rc::Rc::new(std::cell::RefCell::new(vec![nested])));
        let limits = azro_interpreter::RuntimeLimits::default();
        let mut arena = NativeValueArena::new(&limits, 1).expect("valid test arena");
        let mut active_lists = HashSet::new();

        let mut descriptor = value_to_native_value(&outer, &limits, &mut active_lists, &mut arena)
            .expect("nested values should convert");
        assert_eq!(descriptor.kind, AzroNativeValueKind::List);
        assert_eq!(arena.lists.len(), 2);

        // Simulate native code altering the descriptor. Arena cleanup remains
        // independent of the descriptor's now-corrupted pointer and length.
        descriptor.list_ptr = std::ptr::null();
        descriptor.list_len = usize::MAX;
        assert!(descriptor.list_ptr.is_null());
        assert_eq!(descriptor.list_len, usize::MAX);
        drop(arena);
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
