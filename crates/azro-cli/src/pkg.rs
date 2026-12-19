// azro — package manager + syntax profile manager + runner for azro lang
mod native_consent;

use clap::{Parser, Subcommand};
use colored::Colorize;
use std::fs;
use std::io::Write;
use std::path::{Path, PathBuf};

use azro_interpreter::{Interpreter, Value};
use std::sync::atomic::{AtomicBool, Ordering};

static NATIVE_LOAD_ASSUME_YES: AtomicBool = AtomicBool::new(false);

#[derive(Parser)]
#[command(
    name = "azro",
    version = env!("AZRO_BUILD_VERSION"),
    author = "Abed Rafik",
    about = "azro package manager, syntax profile manager, and runner"
)]
struct Cli {
    /// Skip native-module confirmation prompts; security warnings remain visible.
    #[arg(short = 'y', long = "yes", global = true)]
    yes: bool,
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    // ─────────────────── Package management ───────────────────
    /// Install a package: `azro add User/Lib` (GitHub shorthand) or `azro add name` (registry)
    Add {
        /// Package source: `User/Lib` (GitHub), `name` (registry), or `git:<url>`
        package: String,
        /// Override the local package name
        #[arg(long)]
        name: Option<String>,
    },
    /// Remove an installed package
    Remove { package: String },
    /// Update all installed packages to their latest versions
    Update,
    /// Upgrade the azro language itself to the latest release
    Upgrade,
    /// Search the official registry
    Search { query: String },
    /// List installed packages
    List,
    /// List packages in the official registry
    Registry,
    /// Show info about a package
    Info { package: String },

    // ─────────────────── Package development ───────────────────
    /// Create a new package project from a template: `azro new my_lib`
    New {
        /// Package name (must be a valid identifier: letters, digits, underscores)
        name: String,
        /// Template type: lib (default), app, or minimal
        #[arg(long, default_value = "lib")]
        template: String,
        /// Initialize a git repository in the new package
        #[arg(long)]
        git: bool,
    },
    /// Initialize a package in the current directory (creates package.toml + lib.az)
    Init {
        /// Package name (defaults to current directory name)
        #[arg(long)]
        name: Option<String>,
        /// Template type: lib (default), app, or minimal
        #[arg(long, default_value = "lib")]
        template: String,
    },
    /// Verify a package structure: checks package.toml, entry file, and syntax
    Verify,
    /// Guide for publishing a package to GitHub (decentralized registry)
    Publish,

    // ─────────────────── Native extensions ───────────────────
    /// Build / load / list native (Rust/C) extensions
    Native {
        #[command(subcommand)]
        action: NativeAction,
    },

    // ─────────────────── Syntax profiles ───────────────────
    /// Manage syntax profiles (init / apply / validate / info)
    Syntax {
        #[command(subcommand)]
        action: SyntaxAction,
    },

    // ─────────────────── Execution ───────────────────
    /// Run an Azro source file (with syntax profile discovery)
    Run { file: PathBuf },
}

#[derive(Subcommand)]
enum NativeAction {
    /// Build the native extension in `./native/` via `cargo build --release`
    Build {
        /// Build in debug mode instead of release
        #[arg(long)]
        debug: bool,
    },
    /// Manually load (register) an installed native module without running a script
    Load {
        /// Package name (must be installed under ~/.azro/packages/<name>/)
        package: String,
    },
    /// List installed native packages
    List,
}

#[derive(Subcommand)]
enum SyntaxAction {
    /// Create a new syntax.toml in the current directory
    Init {
        /// Profile template to use: arabic, hindi, python, or blank
        #[arg(long, default_value = "blank")]
        template: String,
        /// Output filename (default: syntax.toml)
        #[arg(long)]
        output: Option<String>,
    },
    /// Rewrite source files in the profile's preferred form
    Apply {
        /// File to rewrite, or "*" to rewrite all .az files in the current directory
        target: String,
    },
    /// Validate the current syntax.toml
    Validate,
    /// Display loaded syntax information
    Info,
}

fn main() {
    azro_std::register_all();
    install_native_loader_hook();
    let cli = Cli::parse();
    NATIVE_LOAD_ASSUME_YES.store(cli.yes, Ordering::Relaxed);
    let result = match cli.command {
        Command::Add { package, name } => cmd_add(&package, name),
        Command::Remove { package } => cmd_remove(&package),
        Command::Update => cmd_update(),
        Command::Upgrade => cmd_upgrade(),
        Command::Search { query } => cmd_search(&query),
        Command::List => cmd_list(),
        Command::Registry => cmd_registry(),
        Command::Info { package } => cmd_info(&package),
        Command::New {
            name,
            template,
            git,
        } => cmd_new(&name, &template, git),
        Command::Init { name, template } => cmd_init(name, &template),
        Command::Verify => cmd_verify(),
        Command::Publish => cmd_publish(),
        Command::Native { action } => cmd_native(action),
        Command::Syntax { action } => cmd_syntax(action),
        Command::Run { file } => cmd_run(&file),
    };
    if let Err(error) = result {
        let safe_error = azro_pkg::sanitize_terminal_text(&error, 4096);
        eprintln!("{} {}", "error:".red().bold(), safe_error);
        std::process::exit(1);
    }
}

/// Install the native-module loader hook so `import <native_pkg>` works
/// for packages installed under `~/.azro/packages/<name>/` with a
/// `[native]` section. See `azro-cli/src/main.rs` for the same install.
fn install_native_loader_hook() {
    fn hook(
        _pkg_dir: &std::path::Path,
        _lib_path: &std::path::Path,
        _entry_symbol: &str,
        module_name: &str,
    ) -> Result<String, String> {
        // Resolve the canonical installed path again at the load boundary.
        // Do not trust paths or metadata supplied by the interpreter's
        // lightweight manifest parser.
        let pkg_dir = azro_pkg::installed_package_dir(module_name)?;
        let meta = azro_pkg::read_package_meta(&pkg_dir)?;
        if meta.name != module_name {
            return Err(format!(
                "installed package name mismatch: requested '{}', manifest declares '{}'",
                module_name, meta.name
            ));
        }
        if meta.kind == azro_pkg::PackageKind::Az {
            return Err(format!("package '{}' is not a native module", module_name));
        }
        let library_path = azro_pkg::checked_native_library_path(&pkg_dir, &meta)?;
        native_consent::confirm_native_module_load(
            module_name,
            &library_path,
            NATIVE_LOAD_ASSUME_YES.load(Ordering::Relaxed),
        )?;
        // Use the exact metadata snapshot that was checked and shown to the
        // user before approval. Do not re-read package.toml after consent.
        // SAFETY: the user approved this native module (or supplied -y).
        // This is consent UX only; the library still has host-process privileges.
        unsafe { azro_pkg::load_native_module(&pkg_dir, &meta) }
    }
    azro_interpreter::set_native_loader_hook(hook);
}

// =========================================================================
// Package management
// =========================================================================

fn cmd_add(package: &str, name_override: Option<String>) -> Result<(), String> {
    // Determine the package name and source.
    // Supported formats:
    //   1. `User/Lib`       — GitHub shorthand → https://github.com/User/Lib
    //   2. `name`           — official registry lookup
    //   3. `git:<url>`      — raw Git URL
    //   4. `github:User/Lib`— explicit GitHub (legacy, still works)
    let (pkg_name, source) = if let Some(rest) = package.strip_prefix("github:") {
        // Legacy explicit GitHub form.
        let name = name_override.unwrap_or_else(|| {
            rest.trim_end_matches('/')
                .split('/')
                .next_back()
                .unwrap_or(rest)
                .trim_end_matches(".git")
                .to_string()
        });
        (name, format!("https://github.com/{}", rest))
    } else if let Some(url) = package.strip_prefix("git:") {
        // Raw HTTPS Git URL. Remove the transport prefix before calling Git.
        let name = name_override.unwrap_or_else(|| {
            let path = url
                .split(['?', '#'])
                .next()
                .unwrap_or(url)
                .trim_end_matches('/');
            path.rsplit('/')
                .next()
                .unwrap_or(path)
                .trim_end_matches(".git")
                .to_string()
        });
        (name, url.to_string())
    } else if package.contains('/') {
        // User/Lib shorthand → GitHub.
        let name = name_override.unwrap_or_else(|| {
            package
                .trim_end_matches('/')
                .split('/')
                .next_back()
                .unwrap_or(package)
                .trim_end_matches(".git")
                .to_string()
        });
        let url = format!("https://github.com/{}", package);
        (name, url)
    } else {
        // Official registry lookup
        let entry = azro_pkg::read_registry_entry(package)
            .ok_or_else(|| format!("package '{}' not found in registry", package))?;
        let name = name_override.unwrap_or_else(|| entry.name.clone());
        (name, entry.repository)
    };

    // Validate before writing package-controlled text to the terminal.
    azro_pkg::validate_pkg_name(&pkg_name)?;
    println!(
        "{} installing {}...",
        "→".cyan(),
        azro_pkg::sanitize_terminal_text(&pkg_name, 128).bold()
    );

    let result = azro_pkg::install_from_git(&source, &pkg_name);

    match result {
        Ok(msg) => {
            println!("{} {}", "✓".green().bold(), msg);
            Ok(())
        }
        Err(e) => Err(e),
    }
}

fn cmd_remove(package: &str) -> Result<(), String> {
    azro_pkg::validate_pkg_name(package)?;
    println!(
        "{} removing {}...",
        "→".cyan(),
        azro_pkg::sanitize_terminal_text(package, 128).bold()
    );
    let msg = azro_pkg::remove_package(package)?;
    println!("{} {}", "✓".green().bold(), msg);
    Ok(())
}

fn cmd_update() -> Result<(), String> {
    let installed = azro_pkg::list_installed();
    if installed.is_empty() {
        println!("No packages installed.");
        println!("Use '{}' to install a package.", "azro add User/Lib".cyan());
        return Ok(());
    }

    println!("{} updating {} package(s)...", "→".cyan(), installed.len());
    let mut updated = 0;
    let mut failed = 0;
    for pkg_info in &installed {
        // Package names cannot contain whitespace, so the first token is stable.
        let name = pkg_info.split_whitespace().next().unwrap_or("");
        if name.is_empty() {
            continue;
        }
        print!("  {} {}... ", "•".dimmed(), name.bold());

        // Read and validate everything before moving the old installation.
        let package_dir = match azro_pkg::installed_package_dir(name) {
            Ok(path) => path,
            Err(error) => {
                println!("{} {}", "failed".red(), error);
                failed += 1;
                continue;
            }
        };
        let source = azro_pkg::installed_package_source(name)
            .ok()
            .flatten()
            .or_else(|| azro_pkg::read_registry_entry(name).map(|entry| entry.repository));
        let Some(source) = source else {
            println!("{}", "no source found; existing package kept".yellow());
            failed += 1;
            continue;
        };

        // Move the previous package aside on the same filesystem. If the
        // download/validation fails, restore it instead of losing the install.
        let packages_root = package_dir
            .parent()
            .ok_or_else(|| format!("invalid package path for '{}'", name))?;
        let backup = (0..1000)
            .map(|attempt| {
                packages_root.join(format!(
                    "{}{}-{}-{}",
                    azro_pkg::UPDATE_BACKUP_PREFIX,
                    name,
                    std::process::id(),
                    attempt
                ))
            })
            .find(|candidate| std::fs::symlink_metadata(candidate).is_err())
            .ok_or_else(|| format!("cannot allocate update backup path for '{}'", name))?;

        if let Err(error) = std::fs::rename(&package_dir, &backup) {
            println!("{} cannot stage current package: {}", "failed".red(), error);
            failed += 1;
            continue;
        }

        match azro_pkg::install_from_git(&source, name) {
            Ok(message) => {
                match std::fs::remove_dir_all(&backup) {
                    Ok(()) => println!("{}", "updated".green()),
                    Err(error) => println!(
                        "{} updated, but could not remove backup {}: {} ({})",
                        "!".yellow(),
                        backup.display(),
                        error,
                        message
                    ),
                }
                updated += 1;
            }
            Err(error) => {
                let new_install = azro_pkg::install_path(name);
                if std::fs::symlink_metadata(&new_install).is_ok() {
                    if let Err(cleanup_error) = azro_pkg::remove_package(name) {
                        println!(
                            "{} update failed: {}; cannot safely clean partial install: {}; old package retained at {}",
                            "failed".red(),
                            error,
                            cleanup_error,
                            backup.display()
                        );
                        failed += 1;
                        continue;
                    }
                }
                match std::fs::rename(&backup, &new_install) {
                    Ok(()) => println!(
                        "{} update failed; previous package restored: {}",
                        "failed".red(),
                        error
                    ),
                    Err(restore_error) => println!(
                        "{} update failed: {}; restoration also failed: {}. Previous package is at {}",
                        "failed".red(),
                        error,
                        restore_error,
                        backup.display()
                    ),
                }
                failed += 1;
            }
        }
    }
    println!();
    println!(
        "{} {} updated, {} failed",
        "✓".green().bold(),
        updated,
        failed
    );
    Ok(())
}

fn cmd_upgrade() -> Result<(), String> {
    println!("{} checking for azro language updates...", "→".cyan());

    // Try to fetch the latest release tag from GitHub
    let url = "https://github.com/AbedRafik/azro-lang";
    println!("  Repository: {}", url);
    println!();
    println!("To upgrade azro manually:");
    println!(
        "  1. Pull the latest changes:  {}",
        "git pull origin main".cyan()
    );
    println!(
        "  2. Rebuild:                  {}",
        "cargo build --release".cyan()
    );
    println!("  3. Reinstall:                {}", "./install.sh".cyan());
    println!();
    println!("Or re-clone from scratch:");
    println!(
        "  {}",
        "git clone https://github.com/AbedRafik/azro-lang.git".cyan()
    );
    Ok(())
}

fn cmd_search(query: &str) -> Result<(), String> {
    let results = azro_pkg::search_registry(query);
    if results.is_empty() {
        println!(
            "No packages found matching '{}'.",
            azro_pkg::sanitize_terminal_text(query, 200)
        );
        return Ok(());
    }
    println!("Found {} package(s):", results.len());
    for entry in results {
        println!(
            "  {} {} — {}",
            azro_pkg::sanitize_terminal_text(&entry.name, 128).bold(),
            format!("v{}", azro_pkg::sanitize_terminal_text(&entry.version, 64)).dimmed(),
            azro_pkg::sanitize_terminal_text(&entry.description, 200)
        );
    }
    Ok(())
}

fn cmd_list() -> Result<(), String> {
    let installed = azro_pkg::list_installed();
    if installed.is_empty() {
        println!("No packages installed.");
        println!("Use '{}' to install a package.", "azro add User/Lib".cyan());
        return Ok(());
    }
    println!("Installed packages ({}):", installed.len());
    for pkg in &installed {
        println!("  {} {}", "✓".green(), pkg);
    }
    Ok(())
}

fn cmd_registry() -> Result<(), String> {
    let entries = azro_pkg::list_registry();
    if entries.is_empty() {
        println!("Registry is empty.");
        return Ok(());
    }
    println!("Official registry packages ({}):", entries.len());
    for entry in entries {
        let installed = if azro_pkg::is_installed(&entry.name) {
            " [installed]".green().to_string()
        } else {
            String::new()
        };
        println!(
            "  {} {} — {}{}",
            azro_pkg::sanitize_terminal_text(&entry.name, 128).bold(),
            format!("v{}", azro_pkg::sanitize_terminal_text(&entry.version, 64)).dimmed(),
            azro_pkg::sanitize_terminal_text(&entry.description, 200),
            installed
        );
    }
    Ok(())
}

fn cmd_info(package: &str) -> Result<(), String> {
    if azro_pkg::is_installed(package) {
        let path = azro_pkg::install_path(package);
        match azro_pkg::read_package_meta(&path) {
            Ok(meta) => {
                println!(
                    "{} {} {}",
                    azro_pkg::sanitize_terminal_text(package, 128).bold(),
                    format!("v{}", azro_pkg::sanitize_terminal_text(&meta.version, 64)).cyan(),
                    "[installed]".green()
                );
                println!(
                    "  description: {}",
                    azro_pkg::sanitize_terminal_text(&meta.description, 200)
                );
                println!(
                    "  author:      {}",
                    azro_pkg::sanitize_terminal_text(&meta.author, 100)
                );
                println!(
                    "  license:     {}",
                    azro_pkg::sanitize_terminal_text(&meta.license, 80)
                );
                println!(
                    "  repository:  {}",
                    azro_pkg::sanitize_terminal_text(
                        &azro_pkg::sanitize_package_source_url(&meta.repository),
                        512
                    )
                );
                println!(
                    "  entry:       {}",
                    azro_pkg::sanitize_terminal_text(&meta.entry, 160)
                );
                if !meta.dependencies.is_empty() {
                    println!("  dependencies:");
                    for dep in &meta.dependencies {
                        println!("    - {}", azro_pkg::sanitize_terminal_text(dep, 160));
                    }
                }
                return Ok(());
            }
            Err(_) => {
                println!(
                    "{} [installed] (no package.toml)",
                    azro_pkg::sanitize_terminal_text(package, 128).bold()
                );
                return Ok(());
            }
        }
    }

    if let Some(entry) = azro_pkg::read_registry_entry(package) {
        println!(
            "{} {} {}",
            azro_pkg::sanitize_terminal_text(&entry.name, 128).bold(),
            format!("v{}", azro_pkg::sanitize_terminal_text(&entry.version, 64)).cyan(),
            "[registry]".dimmed()
        );
        println!(
            "  description: {}",
            azro_pkg::sanitize_terminal_text(&entry.description, 200)
        );
        println!(
            "  author:      {}",
            azro_pkg::sanitize_terminal_text(&entry.author, 100)
        );
        println!(
            "  license:     {}",
            azro_pkg::sanitize_terminal_text(&entry.license, 80)
        );
        println!(
            "  repository:  {}",
            azro_pkg::sanitize_terminal_text(
                &azro_pkg::sanitize_package_source_url(&entry.repository),
                512
            )
        );
        return Ok(());
    }

    Err(format!(
        "package '{}' not found in installed packages or registry",
        azro_pkg::sanitize_terminal_text(package, 128)
    ))
}

// =========================================================================
// Package development — new, init, verify, publish
// =========================================================================

/// `azro new <name>` — create a new package project from a template.
///
/// Creates a new directory `<name>/` with:
///   - `package.toml` — package metadata
///   - `lib.az` — entry point with example functions
///   - `README.md` — package documentation
///   - `.gitignore` — ignores build artifacts
///   - (optionally) `tests/test.az` — example test file
fn cmd_new(name: &str, template: &str, init_git: bool) -> Result<(), String> {
    // Validate the package name
    azro_pkg::validate_pkg_name(name)?;

    // Check the target directory doesn't already exist
    let target_dir = PathBuf::from(name);
    if target_dir.exists() {
        return Err(format!("directory '{}' already exists", name));
    }

    println!(
        "{} creating new package '{}' (template: {})...",
        "→".cyan(),
        name.bold(),
        template
    );

    // Create the directory structure
    fs::create_dir_all(&target_dir)
        .map_err(|e| format!("cannot create directory '{}': {}", name, e))?;

    let template_files = generate_template(name, template);

    for (path, content) in &template_files {
        let full_path = target_dir.join(path);
        if let Some(parent) = full_path.parent() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("cannot create directory '{}': {}", parent.display(), e))?;
        }
        fs::write(&full_path, content)
            .map_err(|e| format!("cannot write '{}': {}", full_path.display(), e))?;
        println!("  {} {}", "✓".green(), path);
    }

    // Optionally initialize a git repository
    if init_git {
        println!("\n{} initializing git repository...", "→".cyan());
        let status = std::process::Command::new("git")
            .args(["init", name])
            .status()
            .map_err(|e| format!("failed to run git init: {}", e))?;
        if status.success() {
            println!("  {} git repository initialized", "✓".green());
        }
    }

    println!(
        "\n{} package '{}' created successfully!",
        "✓".green().bold(),
        name
    );
    println!("\nNext steps:");
    println!("  cd {}", name);
    println!("  azro run lib.az          # test your package");
    println!("  azro verify              # verify package structure");
    println!("  azro publish             # guide for publishing to GitHub");
    println!("\nEdit lib.az to start writing your package.");

    Ok(())
}

/// `azro init` — initialize a package in the current directory.
///
/// Creates `package.toml` and `lib.az` in the current directory.
/// The package name defaults to the current directory name.
fn cmd_init(name: Option<String>, template: &str) -> Result<(), String> {
    let pkg_name = match name {
        Some(n) => {
            azro_pkg::validate_pkg_name(&n)?;
            n
        }
        None => {
            let cwd = std::env::current_dir()
                .map_err(|e| format!("cannot get current directory: {}", e))?;
            let dir_name = cwd
                .file_name()
                .and_then(|n| n.to_str())
                .unwrap_or("my_package");
            // Sanitize: replace invalid chars with underscore
            let sanitized: String = dir_name
                .chars()
                .map(|c| {
                    if c.is_alphanumeric() || c == '_' || c == '-' || c == '.' {
                        c
                    } else {
                        '_'
                    }
                })
                .collect();
            if sanitized.is_empty() {
                return Err("cannot derive package name from current directory; use --name".into());
            }
            sanitized
        }
    };

    let package_toml_path = PathBuf::from("package.toml");
    if package_toml_path.exists() {
        return Err("package.toml already exists in the current directory".into());
    }

    println!(
        "{} initializing package '{}' in current directory...",
        "→".cyan(),
        pkg_name.bold()
    );

    let template_files = generate_template(&pkg_name, template);

    for (path, content) in &template_files {
        // Skip creating lib.az if it already exists
        let full_path = PathBuf::from(path);
        if full_path.exists() {
            println!("  {} {} (already exists, skipped)", "•".dimmed(), path);
            continue;
        }
        if let Some(parent) = full_path.parent() {
            fs::create_dir_all(parent)
                .map_err(|e| format!("cannot create directory '{}': {}", parent.display(), e))?;
        }
        fs::write(&full_path, content).map_err(|e| format!("cannot write '{}': {}", path, e))?;
        println!("  {} {}", "✓".green(), path);
    }

    println!(
        "\n{} package '{}' initialized!",
        "✓".green().bold(),
        pkg_name
    );
    println!("\nNext steps:");
    println!("  azro run lib.az          # test your package");
    println!("  azro verify              # verify package structure");

    Ok(())
}

/// `azro verify` — verify the package structure in the current directory.
///
/// Checks:
///   1. `package.toml` exists and is valid
///   2. Entry file (lib.az or main.az) exists
///   3. Entry file parses without errors
///   4. All declared dependencies are installed
fn cmd_verify() -> Result<(), String> {
    let cwd =
        std::env::current_dir().map_err(|e| format!("cannot get current directory: {}", e))?;

    println!(
        "{} verifying package in {}...",
        "→".cyan(),
        azro_pkg::sanitize_terminal_text(&cwd.display().to_string(), 240)
    );
    println!();

    let mut errors = 0;
    let mut warnings = 0;

    // 1. Check package.toml
    let pkg_toml = cwd.join("package.toml");
    if !pkg_toml.exists() {
        println!("  {} package.toml — MISSING", "✗".red());
        errors += 1;
    } else {
        match azro_pkg::read_package_meta(&cwd) {
            Ok(meta) => {
                println!("  {} package.toml — valid", "✓".green());
                println!(
                    "    name:        {}",
                    azro_pkg::sanitize_terminal_text(&meta.name, 128)
                );
                println!(
                    "    version:     {}",
                    azro_pkg::sanitize_terminal_text(&meta.version, 64)
                );
                println!(
                    "    description: {}",
                    azro_pkg::sanitize_terminal_text(&meta.description, 200)
                );
                println!(
                    "    entry:       {}",
                    azro_pkg::sanitize_terminal_text(&meta.entry, 160)
                );
                if meta.author.is_empty() {
                    println!("  {} author field is empty", "!".yellow());
                    warnings += 1;
                }
                if meta.license.is_empty() {
                    println!("  {} license field is empty", "!".yellow());
                    warnings += 1;
                }
                if meta.repository.is_empty() {
                    println!(
                        "  {} repository field is empty (needed for publishing)",
                        "!".yellow()
                    );
                    warnings += 1;
                }

                // 2. Native-only packages may intentionally have no Azro wrapper.
                if meta.kind == azro_pkg::PackageKind::Native && meta.entry.is_empty() {
                    println!(
                        "  {} native-only package — no Azro source wrapper declared",
                        "•".dimmed()
                    );
                } else {
                    // Resolve a regular package entry without following symlinks.
                    match azro_pkg::checked_package_entry_path(&cwd, &meta.entry) {
                        Ok(entry_path) => {
                            println!(
                                "  {} entry file '{}' — exists",
                                "✓".green(),
                                azro_pkg::sanitize_terminal_text(&meta.entry, 160)
                            );

                            // 3. Check entry file parses.
                            let src = azro_pkg::read_source_file_bounded(&entry_path)?;
                            match azro_parser::parse(&src) {
                                Ok(_) => println!("  {} entry file parses — OK", "✓".green()),
                                Err(error) => {
                                    println!(
                                        "  {} entry file parse error: {}",
                                        "✗".red(),
                                        azro_pkg::sanitize_terminal_text(&error.to_string(), 240)
                                    );
                                    errors += 1;
                                }
                            }
                        }
                        Err(error) => {
                            println!(
                                "  {} entry file '{}' — invalid or unavailable: {}",
                                "✗".red(),
                                azro_pkg::sanitize_terminal_text(&meta.entry, 160),
                                azro_pkg::sanitize_terminal_text(&error, 240)
                            );
                            errors += 1;
                        }
                    }
                }

                // 4. Check dependencies
                if meta.dependencies.is_empty() {
                    println!("  {} no dependencies", "•".dimmed());
                } else {
                    for dep in &meta.dependencies {
                        let dep_name = dep.split_whitespace().next().unwrap_or(dep);
                        if azro_pkg::is_installed(dep_name) {
                            println!(
                                "  {} dependency '{}' — installed",
                                "✓".green(),
                                azro_pkg::sanitize_terminal_text(dep_name, 128)
                            );
                        } else {
                            println!(
                                "  {} dependency '{}' — NOT installed",
                                "✗".red(),
                                azro_pkg::sanitize_terminal_text(dep_name, 128)
                            );
                            errors += 1;
                        }
                    }
                }

                // 5. Check native library (if kind != az)
                if meta.kind != azro_pkg::PackageKind::Az {
                    println!();
                    println!(
                        "  {} native extension package (kind = {})",
                        "•".dimmed(),
                        meta.kind.as_str()
                    );
                    println!(
                        "    entry symbol: {}",
                        azro_pkg::sanitize_terminal_text(&meta.native.entry_symbol, 255)
                    );

                    match azro_pkg::checked_native_library_path(&cwd, &meta) {
                        Ok(lib_path) => {
                            let size = std::fs::metadata(&lib_path)
                                .map(|metadata| metadata.len())
                                .unwrap_or(0);
                            println!("  {} native library — valid ({} bytes)", "✓".green(), size);
                            println!(
                                "    path: {}",
                                azro_pkg::sanitize_terminal_text(
                                    &lib_path.display().to_string(),
                                    240
                                )
                            );
                        }
                        Err(error) => {
                            println!(
                                "  {} native library — invalid or missing: {}",
                                "✗".red(),
                                azro_pkg::sanitize_terminal_text(&error, 240)
                            );
                            println!();
                            println!(
                                "  {} hint: run {} to build the extension after reviewing its source",
                                "→".cyan(),
                                "azro native build".cyan()
                            );
                            errors += 1;
                        }
                    }

                    // A Rust native build requires a real native/ directory and
                    // a regular Cargo.toml, not symlinks to external projects.
                    let native_dir = cwd.join("native");
                    let native_cargo = native_dir.join("Cargo.toml");
                    let native_dir_is_real = std::fs::symlink_metadata(&native_dir)
                        .map(|metadata| {
                            metadata.file_type().is_dir() && !metadata.file_type().is_symlink()
                        })
                        .unwrap_or(false);
                    let cargo_is_real = std::fs::symlink_metadata(&native_cargo)
                        .map(|metadata| {
                            metadata.file_type().is_file() && !metadata.file_type().is_symlink()
                        })
                        .unwrap_or(false);
                    if native_dir_is_real && cargo_is_real {
                        println!("  {} native/Cargo.toml — valid", "✓".green());
                    } else {
                        println!(
                            "  {} native/Cargo.toml — missing or not a regular file (required for `azro native build`)",
                            "!".yellow()
                        );
                        warnings += 1;
                    }
                }
            }
            Err(e) => {
                println!(
                    "  {} package.toml — INVALID: {}",
                    "✗".red(),
                    azro_pkg::sanitize_terminal_text(&e, 240)
                );
                errors += 1;
            }
        }
    }

    // Check for README.md
    let readme = cwd.join("README.md");
    if !readme.exists() {
        println!("  {} README.md — missing (recommended)", "!".yellow());
        warnings += 1;
    } else {
        println!("  {} README.md — exists", "✓".green());
    }

    println!();
    if errors > 0 {
        println!(
            "{} {} error(s), {} warning(s)",
            "✗".red().bold(),
            errors,
            warnings
        );
        Err(format!(
            "package verification failed with {} error(s)",
            errors
        ))
    } else if warnings > 0 {
        println!("{} 0 errors, {} warning(s)", "!".yellow().bold(), warnings);
        Ok(())
    } else {
        println!("{} package is valid, 0 warnings", "✓".green().bold());
        Ok(())
    }
}

/// `azro publish` — guide for publishing a package to GitHub (decentralized registry).
fn cmd_publish() -> Result<(), String> {
    let cwd =
        std::env::current_dir().map_err(|e| format!("cannot get current directory: {}", e))?;

    println!("{}", "=== azro publish guide ===".cyan().bold());
    println!();

    // Check if this is a valid package
    let pkg_toml = cwd.join("package.toml");
    if !pkg_toml.exists() {
        println!(
            "{} No package.toml found in the current directory.",
            "!".yellow()
        );
        println!("   Run 'azro init' first to create a package.");
        return Ok(());
    }

    let meta = azro_pkg::read_package_meta(&cwd)?;
    println!(
        "{} Package: {} v{}",
        "→".cyan(),
        azro_pkg::sanitize_terminal_text(&meta.name, 128),
        azro_pkg::sanitize_terminal_text(&meta.version, 64)
    );
    println!();

    println!("{}", "Step 1: Verify your package".cyan().bold());
    println!("  Run: {}", "azro verify".cyan());
    println!("  Fix any errors before publishing.");
    println!();

    println!("{}", "Step 2: Create a GitHub repository".cyan().bold());
    println!("  1. Go to https://github.com/new");
    println!(
        "  2. Repository name: {} (or any name you prefer)",
        azro_pkg::sanitize_terminal_text(&meta.name, 128)
    );
    println!("  3. Set to Public");
    println!("  4. Do NOT initialize with README (you have one already)");
    println!();

    println!("{}", "Step 3: Push your code to GitHub".cyan().bold());
    println!("  git init");
    println!("  git add .");
    println!(
        "  git commit -m \"feat: initial release of {}\"",
        azro_pkg::sanitize_terminal_text(&meta.name, 128)
    );
    println!("  git branch -M main");
    println!("  git remote add origin https://github.com/YOUR_USERNAME/YOUR_REPO.git");
    println!("  git push -u origin main");
    println!();

    println!("{}", "Step 4: Test installation".cyan().bold());
    println!("  Others can now install your package with:");
    println!("  {}", "azro add YOUR_USERNAME/YOUR_REPO".cyan());
    println!();
    println!("  Or, if the repo name matches your package name:");
    println!(
        "  {}",
        format!(
            "azro add YOUR_USERNAME/{}",
            azro_pkg::sanitize_terminal_text(&meta.name, 128)
        )
        .cyan()
    );
    println!();

    println!(
        "{}",
        "Step 5: (Optional) Add to official registry".cyan().bold()
    );
    println!("  To be listed in the official registry, open a PR adding a");
    println!("  [[package]] block to registry/official.toml in the azro-lang repo.");
    println!();

    println!("{}", "Publishing tips:".cyan().bold());
    println!("  - Tag releases: git tag v1.0.0 && git push --tags");
    println!("  - Update package.toml version before each release");
    println!("  - Include a README.md with usage examples");
    println!("  - Test with 'azro verify' before pushing");
    println!();

    Ok(())
}

/// Generate template files for a new package.
///
/// Returns a list of (relative_path, content) pairs.
fn generate_template(name: &str, template: &str) -> Vec<(&'static str, String)> {
    match template {
        "minimal" => vec![
            (
                "package.toml",
                format!(
                    r#"# azro package: {}
name = "{}"
version = "0.1.0"
description = "A minimal azro package"
entry = "lib.az"

[dependencies]
"#,
                    name, name
                ),
            ),
            (
                "lib.az",
                format!(
                    r#"# {} — minimal azro package

fn hello()
    "Hello from {}!"

export hello
"#,
                    name, name
                ),
            ),
        ],
        "app" => vec![
            (
                "package.toml",
                format!(
                    r#"# azro package: {}
name = "{}"
version = "0.1.0"
description = "An azro application"
author = ""
license = "Apache-2.0"
repository = ""
entry = "main.az"

[dependencies]
"#,
                    name, name
                ),
            ),
            (
                "main.az",
                format!(
                    r#"# {} — azro application
# Run with: azro run main.az

import io

fn main()
    ? "Welcome to {}!"
    ? "This is an azro application."
    name = "World"
    ? $"Hello, $name!"

main()
"#,
                    name, name
                ),
            ),
            (
                "README.md",
                format!(
                    r#"# {}

An azro application.

## Usage

```bash
azro run main.az
```

## License

Apache-2.0
"#,
                    name
                ),
            ),
            (".gitignore", "/target/\n*.az.bk\noutput.txt\n".to_string()),
        ],
        "native" => vec![
            (
                "package.toml",
                format!(
                    r#"# azro package: {name} (native extension in Rust)
#
# This package is implemented in Rust and compiled to a shared library
# that azro loads via FFI. Use this template for performance-critical
# libraries (image processing, math, parsing) where the tree-walking
# interpreter would be too slow.

name = "{name}"
version = "0.1.0"
description = "A native azro extension written in Rust"
author = ""
license = "Apache-2.0"
repository = ""
entry = "lib.az"
kind = "native"

[native]
# Shared-library filename inside native/ (no directory components).
# Leave empty to use the default: lib{name}.so / .dylib / .dll
# library = "lib{name}.so"
entry_symbol = "azro_native_register"

[dependencies]
"#,
                    name = name
                ),
            ),
            (
                "lib.az",
                format!(
                    r#"# {name} — azro wrapper for a native Rust extension
#
# This file re-exports the native functions so that
#   import {name}
# gives azro scripts access to the Rust-backed functions.
#
# The native loader registers this package's FFI exports before
# executing this wrapper. Importing the same package name here therefore
# resolves to the already-registered native module, not back to this file.
import {name}

# After install, the following functions become available:
#   {name}.add(a, b)      -> int       (example)
#   {name}.fib(n)         -> int       (example)
#   {name}.sha256(s)      -> str       (example, requires `sha2` in Cargo.toml)

# You can also add pure-azro helpers that wrap the native calls:
fn double_add(a, b)
    {name}.add(a, a) + {name}.add(b, b)

export double_add
"#,
                    name = name
                ),
            ),
            (
                "README.md",
                format!(
                    r#"# {name} (native)

A native azro extension written in Rust.

## Why native?

When a library does heavy compute (image processing, math, parsing,
crypto, signal processing), azro's tree-walking interpreter can be
10-100x slower than compiled Rust. The native extension template
lets you write the hot loop in Rust and call it from azro with zero
boilerplate.

## Build

From the package root, use the Azro build command:

```bash
azro native build
```

The CLI asks for approval before Cargo runs build scripts or procedural
macros. Use `-y` only in automation after reviewing the package and its
dependencies. The shared library is copied from `native/target/release/`
into `native/` atomically; an older library is not treated as fresh output.

## Install

From the package root:

```bash
azro verify     # checks package.toml + that the .so exists
```

Or from any azro project:

```bash
azro add /path/to/{name}
```

## Usage

```python
import {name}

? {name}.add(2, 3)         # 5  (computed in Rust)
? {name}.fib(30)          # 832040  (fast Rust fibonacci)
```

## Layout

```
{name}/
├── package.toml          # kind = native
├── lib.az                # thin wrapper that re-exports the native module
├── native/               # the Rust crate that builds the .so
│   ├── Cargo.toml
│   └── src/
│       └── lib.rs        # implements azro_native_register
└── README.md
```

## License

Apache-2.0
"#,
                    name = name
                ),
            ),
            (
                "native/Cargo.toml",
                format!(
                    r#"[package]
name = "{name}-native"
version = "0.1.0"
edition = "2021"

[lib]
name = "{name}"
crate-type = ["cdylib"]

# The FFI types (AzroNativeValue, AzroNativeFn, etc.) are defined
# inline in src/lib.rs, so this crate has no external dependencies
# by default. Add whatever crates your extension needs here:
#
# [dependencies]
# sha2 = "0.10"
# rayon = "1"
# serde = {{ version = "1", features = ["derive"] }}
"#,
                    name = name
                ),
            ),
            (
                "native/src/lib.rs",
                format!(
                    r#"//! {name} -- a native azro extension in Rust.
//!
//! This crate is compiled as a `cdylib` and exports a single entry-point
//! symbol `azro_native_register` that azro's package loader looks up.
//! The function returns a `*mut AzroNativeModule` describing every
//! function this package exposes to azro scripts.
//!
//! ## The FFI contract
//!
//! Every native function has the signature:
//!
//! ```ignore
//! extern "C" fn(
//!     args_ptr:   *const AzroNativeValue,  // positional args
//!     args_len:   usize,
//!     kwargs_ptr: *const AzroNativeKwarg,  // keyword args
//!     kwargs_len: usize,
//! ) -> AzroNativeValue;
//! ```
//!
//! `AzroNativeValue` is a tagged struct covering int, float, bool,
//! str, list, null, and error. Its tag is a transparent `i32` newtype,
//! not a Rust enum, so unknown values can be rejected without invalid
//! enum discriminants. Argument pointers are borrowed only for the
//! callback; returned pointers must remain valid until Azro copies them.
//!
//! The ABI types below are self-contained in this file -- you do NOT
//! need to add `azro-pkg` as a dependency unless you want to share the
//! types with other native packages. Copying them in keeps your
//! package buildable in isolation.

#![allow(non_camel_case_types)]

use std::os::raw::c_char;

// ─── FFI ABI types (self-contained; mirrors azro_pkg::AzroNative*) ────

#[repr(transparent)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct AzroNativeValueKind(pub i32);

impl AzroNativeValueKind {{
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
}}

#[repr(C)]
#[derive(Debug)]
pub struct AzroNativeValue {{
    pub kind: AzroNativeValueKind,
    pub int_val: i64,
    pub float_val: f64,
    pub bool_val: u8, // 0 = false, 1 = true
    pub str_ptr: *const c_char,
    pub str_len: usize,
    pub list_ptr: *const AzroNativeValue,
    pub list_len: usize,
}}

impl AzroNativeValue {{
    pub fn none() -> Self {{
        Self::default()
    }}
    pub fn int(n: i64) -> Self {{
        Self {{
            kind: AzroNativeValueKind::Int,
            int_val: n,
            ..Default::default()
        }}
    }}
    pub fn float(n: f64) -> Self {{
        Self {{
            kind: AzroNativeValueKind::Float,
            float_val: n,
            ..Default::default()
        }}
    }}
    pub fn bool(b: bool) -> Self {{
        Self {{
            kind: AzroNativeValueKind::Bool,
            bool_val: if b {{ 1 }} else {{ 0 }},
            ..Default::default()
        }}
    }}
    pub fn str_ref(s: &str) -> Self {{
        Self {{
            kind: AzroNativeValueKind::Str,
            str_ptr: s.as_ptr() as *const c_char,
            str_len: s.len(),
            ..Default::default()
        }}
    }}
    pub fn error_ref(msg: &str) -> Self {{
        Self {{
            kind: AzroNativeValueKind::Error,
            str_ptr: msg.as_ptr() as *const c_char,
            str_len: msg.len(),
            ..Default::default()
        }}
    }}
}}

// Manual Default impl because AzroNativeValueKind doesn't implement Default
impl Default for AzroNativeValue {{
    fn default() -> Self {{
        Self {{
            kind: AzroNativeValueKind::None,
            int_val: 0,
            float_val: 0.0,
            bool_val: 0,
            str_ptr: std::ptr::null(),
            str_len: 0,
            list_ptr: std::ptr::null(),
            list_len: 0,
        }}
    }}
}}

#[repr(C)]
#[derive(Debug, Default)]
pub struct AzroNativeKwarg {{
    pub key_ptr: *const c_char,
    pub key_len: usize,
    pub value: AzroNativeValue,
}}

#[repr(C)]
pub struct AzroNativeFn {{
    pub name: *const c_char,
    // Option<extern "C" fn> is ABI-compatible with a nullable C function pointer.
    pub func: Option<extern "C" fn(
        args_ptr: *const AzroNativeValue,
        args_len: usize,
        kwargs_ptr: *const AzroNativeKwarg,
        kwargs_len: usize,
    ) -> AzroNativeValue>,
    pub doc: *const c_char,
}}

// Safety: AzroNativeFn holds raw pointers (name, doc) that point into
// `.rodata` of this crate — they are valid and immutable for the
// lifetime of the library. The function pointer is also immutable.
// Therefore it is safe to share across threads.
unsafe impl Sync for AzroNativeFn {{}}

#[repr(C)]
pub struct AzroNativeModule {{
    pub name: *const c_char,
    pub fns_ptr: *const AzroNativeFn,
    pub fns_len: usize,
}}

// Safety: AzroNativeModule holds raw pointers to data that lives for
// the lifetime of the library (the module name in .rodata and the
// function table in static memory). Sharing across threads is safe.
unsafe impl Sync for AzroNativeModule {{}}

// ─── Example functions ──────────────────────────────────────────────────

/// add(a, b) -> int -- adds two integers.
extern "C" fn native_add(
    args_ptr: *const AzroNativeValue,
    args_len: usize,
    _kwargs_ptr: *const AzroNativeKwarg,
    _kwargs_len: usize,
) -> AzroNativeValue {{
    if args_len < 2 {{
        return AzroNativeValue::error_ref("add requires 2 arguments");
    }}
    let args = unsafe {{ std::slice::from_raw_parts(args_ptr, args_len) }};
    let a = if args[0].kind == AzroNativeValueKind::Int {{
        args[0].int_val
    }} else {{
        return AzroNativeValue::error_ref("add: first argument must be an int");
    }};
    let b = if args[1].kind == AzroNativeValueKind::Int {{
        args[1].int_val
    }} else {{
        return AzroNativeValue::error_ref("add: second argument must be an int");
    }};
    AzroNativeValue::int(a.wrapping_add(b))
}}

/// fib(n) -> int -- fast iterative Fibonacci.
extern "C" fn native_fib(
    args_ptr: *const AzroNativeValue,
    args_len: usize,
    _kwargs_ptr: *const AzroNativeKwarg,
    _kwargs_len: usize,
) -> AzroNativeValue {{
    if args_len < 1 {{
        return AzroNativeValue::error_ref("fib requires 1 argument");
    }}
    let args = unsafe {{ std::slice::from_raw_parts(args_ptr, args_len) }};
    if args[0].kind != AzroNativeValueKind::Int {{
        return AzroNativeValue::error_ref("fib: argument must be an int");
    }}
    let n = args[0].int_val.max(0) as u64;
    let (mut a, mut b) = (0u128, 1u128);
    for _ in 0..n {{
        let t = a.wrapping_add(b);
        a = b;
        b = t;
    }}
    // Truncate to i64 for the azro side
    AzroNativeValue::int(a as i64)
}}

/// greet(name) -> str -- build a greeting string.
extern "C" fn native_greet(
    args_ptr: *const AzroNativeValue,
    args_len: usize,
    _kwargs_ptr: *const AzroNativeKwarg,
    _kwargs_len: usize,
) -> AzroNativeValue {{
    if args_len < 1 {{
        return AzroNativeValue::error_ref("greet requires 1 argument");
    }}
    let args = unsafe {{ std::slice::from_raw_parts(args_ptr, args_len) }};
    if args[0].kind != AzroNativeValueKind::Str {{
        return AzroNativeValue::error_ref("greet: argument must be a string");
    }}
    let bytes = unsafe {{
        std::slice::from_raw_parts(args[0].str_ptr as *const u8, args[0].str_len)
    }};
    let name = std::str::from_utf8(bytes).unwrap_or("?");
    // The host copies this borrowed result immediately after the callback.
    // Keep the backing buffer in thread-local storage instead of leaking one
    // allocation per call. It remains valid until the next greet() on this
    // same thread.
    GREETING_BUFFER.with(|buffer| {{
        let mut message = buffer.borrow_mut();
        message.clear();
        message.push_str("Hello from Rust, ");
        message.push_str(name);
        message.push('!');
        AzroNativeValue::str_ref(&message)
    }})
}}

thread_local! {{
    static GREETING_BUFFER: std::cell::RefCell<String> =
        std::cell::RefCell::new(String::new());
}}

// ─── Static function table ─────────────────────────────────────────────

// We use null-terminated C strings stored in `.rodata` so they live
// for the lifetime of the library.
const NAME_ADD: &[u8] = b"add\0";
const NAME_FIB: &[u8] = b"fib\0";
const NAME_GREET: &[u8] = b"greet\0";
const NAME_ADD_DOC: &[u8] = b"add(a, b) -> int  -- adds two integers\0";
const NAME_FIB_DOC: &[u8] = b"fib(n) -> int    -- fast iterative Fibonacci\0";
const NAME_GREET_DOC: &[u8] = b"greet(name) -> str  -- Rust-powered greeting\0";

struct NativeFnTable([AzroNativeFn; 3]);

// SAFETY: the table is immutable after initialization. Its pointers refer only
// to static NUL-terminated names/docs and fixed extern-C function symbols.
unsafe impl Sync for NativeFnTable {{}}

static FNS: NativeFnTable = NativeFnTable([
    AzroNativeFn {{
        name: NAME_ADD.as_ptr() as *const c_char,
        func: Some(native_add),
        doc: NAME_ADD_DOC.as_ptr() as *const c_char,
    }},
    AzroNativeFn {{
        name: NAME_FIB.as_ptr() as *const c_char,
        func: Some(native_fib),
        doc: NAME_FIB_DOC.as_ptr() as *const c_char,
    }},
    AzroNativeFn {{
        name: NAME_GREET.as_ptr() as *const c_char,
        func: Some(native_greet),
        doc: NAME_GREET_DOC.as_ptr() as *const c_char,
    }},
]);

const MODULE_NAME: &[u8] = b"{name}\\0";

/// The entry-point symbol azro looks up in this library.
#[no_mangle]
pub extern "C" fn azro_native_register() -> *mut AzroNativeModule {{
    Box::into_raw(Box::new(AzroNativeModule {{
        name: MODULE_NAME.as_ptr() as *const c_char,
        fns_ptr: FNS.0.as_ptr(),
        fns_len: FNS.0.len(),
    }}))
}}

/// Release the descriptor allocated by `azro_native_register`.
/// The function table and all strings remain static inside the library.
#[no_mangle]
pub unsafe extern "C" fn azro_native_release_module(
    module: *mut AzroNativeModule,
) {{
    if !module.is_null() {{
        drop(Box::from_raw(module));
    }}
}}
"#,
                    name = name
                ),
            ),
            (
                "native/.gitignore",
                "/target/\n*.so\n*.dylib\n*.dll\n".to_string(),
            ),
            (".gitignore", "/target/\n*.az.bk\noutput.txt\n".to_string()),
        ],
        _ => vec![
            (
                "package.toml",
                format!(
                    r#"# azro package: {}
# See https://github.com/AbedRafik/azro-lang for documentation

name = "{}"
version = "0.1.0"
description = "An azro library package"
author = ""
license = "Apache-2.0"
repository = ""
entry = "lib.az"

[dependencies]
"#,
                    name, name
                ),
            ),
            (
                "lib.az",
                format!(
                    r#"# {} — azro library
#
# This is the entry point of your package.
# Other azro scripts can import it with:
#   import {}
#
# Use `export name` to mark which bindings are part of the public API.

# Example public function (implicit return — no `return` keyword needed)
fn greet(name)
    $"Hello, $name!"

# Example with default parameter
fn repeat_str(s, n = 3)
    s * n

# Example using pipeline operator
fn process_list(items)
    items |> list.sum

# Mark functions as exported (public API)
export greet
export repeat_str
export process_list

# Test: uncomment to try
# ? greet("World")
# ? repeat_str("az", 4)
"#,
                    name, name
                ),
            ),
            (
                "README.md",
                format!(
                    r#"# {}

An azro library package.

## Installation

```bash
azro add YOUR_USERNAME/{}
```

## Usage

```python
import {}

? {}.greet("World")         # Hello, World!
? {}.repeat_str("ab", 3)    # ababab
```

## API

### `greet(name)` → string
Returns a greeting string.

### `repeat_str(s, n = 3)` → string
Repeats string `s` exactly `n` times.

### `process_list(items)` → number
Returns the sum of a list of numbers using the pipeline operator.

## License

Apache-2.0
"#,
                    name, name, name, name, name
                ),
            ),
            (".gitignore", "/target/\n*.az.bk\noutput.txt\n".to_string()),
        ],
    }
}

// =========================================================================
// Native extensions — build, load, list
// =========================================================================

#[cfg(not(unix))]
fn unique_native_sidecar_path(native_dir: &Path, prefix: &str) -> Result<PathBuf, String> {
    for attempt in 0..1000 {
        let candidate = native_dir.join(format!(
            ".{}-{}-{}.tmp",
            prefix,
            std::process::id(),
            attempt
        ));
        match std::fs::symlink_metadata(&candidate) {
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(candidate),
            Ok(_) => continue,
            Err(error) => {
                return Err(format!(
                    "cannot inspect native build sidecar {}: {}",
                    candidate.display(),
                    error
                ));
            }
        }
    }
    Err("could not allocate a unique native build sidecar path".into())
}

/// Install a freshly built shared library without following symlinks or
/// leaving a stale binary in place after a successful Cargo build.
fn install_built_native_library(
    source: &Path,
    destination: &Path,
    native_dir: &Path,
) -> Result<u64, String> {
    let canonical_native_dir = native_dir
        .canonicalize()
        .map_err(|error| format!("cannot resolve native directory: {}", error))?;
    let destination_parent = destination
        .parent()
        .ok_or_else(|| "native library destination has no parent directory".to_string())?
        .canonicalize()
        .map_err(|error| {
            format!(
                "cannot resolve native library destination directory: {}",
                error
            )
        })?;
    if destination_parent != canonical_native_dir {
        return Err("native library destination must be directly inside native/".into());
    }

    let source_metadata = std::fs::symlink_metadata(source)
        .map_err(|error| format!("Cargo did not produce the native library: {}", error))?;
    if source_metadata.file_type().is_symlink() || !source_metadata.file_type().is_file() {
        return Err("Cargo output must be a regular shared-library file, not a symlink".into());
    }
    let canonical_source = source
        .canonicalize()
        .map_err(|error| format!("cannot resolve Cargo output: {}", error))?;
    if !canonical_source.starts_with(&canonical_native_dir) {
        return Err("Cargo output resolves outside the native package directory".into());
    }

    let _destination_exists = match std::fs::symlink_metadata(destination) {
        Ok(metadata) if metadata.file_type().is_symlink() || !metadata.file_type().is_file() => {
            return Err(format!(
                "refusing to replace a non-regular native library destination: {}",
                destination.display()
            ));
        }
        Ok(_) => true,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => false,
        Err(error) => {
            return Err(format!(
                "cannot inspect existing native library {}: {}",
                destination.display(),
                error
            ));
        }
    };

    // Windows rename does not replace an existing destination file, so keep a
    // rollback path there. Unix rename replaces the file atomically and needs
    // no backup dance.
    #[cfg(not(unix))]
    let destination_backup = if _destination_exists {
        Some(unique_native_sidecar_path(
            &canonical_native_dir,
            "azro-native-backup",
        )?)
    } else {
        None
    };

    let mut source_file = std::fs::File::open(&canonical_source).map_err(|error| {
        format!(
            "cannot open Cargo output {}: {}",
            canonical_source.display(),
            error
        )
    })?;
    let mut stage_path = None;
    let mut stage_file = None;
    for attempt in 0..1000 {
        let candidate = canonical_native_dir.join(format!(
            ".azro-native-stage-{}-{}.tmp",
            std::process::id(),
            attempt
        ));
        match std::fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&candidate)
        {
            Ok(file) => {
                stage_path = Some(candidate);
                stage_file = Some(file);
                break;
            }
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(error) => {
                return Err(format!(
                    "cannot create native library staging file {}: {}",
                    candidate.display(),
                    error
                ));
            }
        }
    }
    let stage_path =
        stage_path.ok_or_else(|| "could not allocate a native library staging file".to_string())?;
    let mut stage_file = stage_file.expect("staging path and file are created together");

    let copy_result = (|| -> std::io::Result<u64> {
        let copied = std::io::copy(&mut source_file, &mut stage_file)?;
        stage_file.set_permissions(source_metadata.permissions())?;
        stage_file.sync_all()?;
        Ok(copied)
    })();
    let copied_bytes = match copy_result {
        Ok(bytes) => bytes,
        Err(error) => {
            drop(stage_file);
            let _ = std::fs::remove_file(&stage_path);
            return Err(format!("failed to stage native library: {}", error));
        }
    };
    drop(stage_file);

    #[cfg(unix)]
    {
        // On Unix, rename within one filesystem atomically replaces an existing
        // regular file. It also replaces a raced-in symlink itself, never its
        // target, so the destination is never temporarily absent.
        if let Err(error) = std::fs::rename(&stage_path, destination) {
            let _ = std::fs::remove_file(&stage_path);
            return Err(format!(
                "could not atomically install native library: {}",
                error
            ));
        }
    }

    #[cfg(not(unix))]
    {
        if let Some(backup) = destination_backup.as_ref() {
            if let Err(error) = std::fs::rename(destination, backup) {
                let _ = std::fs::remove_file(&stage_path);
                return Err(format!(
                    "cannot safely stage existing native library {}: {}",
                    destination.display(),
                    error
                ));
            }
        }

        if let Err(error) = std::fs::rename(&stage_path, destination) {
            if let Some(backup) = destination_backup.as_ref() {
                if let Err(restore_error) = std::fs::rename(backup, destination) {
                    let _ = std::fs::remove_file(&stage_path);
                    return Err(format!(
                        "could not install new native library: {}; restoring the previous library also failed: {} (backup: {})",
                        error,
                        restore_error,
                        backup.display()
                    ));
                }
            }
            let _ = std::fs::remove_file(&stage_path);
            return Err(format!("could not install new native library: {}", error));
        }

        if let Some(backup) = destination_backup {
            if let Err(error) = std::fs::remove_file(&backup) {
                eprintln!(
                    "{} new native library installed, but old backup remains at {}: {}",
                    "!".yellow(),
                    backup.display(),
                    error
                );
            }
        }
    }

    Ok(copied_bytes)
}

fn cmd_native(action: NativeAction) -> Result<(), String> {
    match action {
        NativeAction::Build { debug } => cmd_native_build(debug),
        NativeAction::Load { package } => cmd_native_load(&package),
        NativeAction::List => cmd_native_list(),
    }
}

/// `azro native build` — build the Rust extension under `./native/`.
///
/// Runs `cargo build --release` (or `cargo build` if `--debug`) in the
/// `native/` subdirectory of the current package.
fn is_platform_shared_library(path: &Path) -> bool {
    let Some(extension) = path.extension().and_then(|value| value.to_str()) else {
        return false;
    };
    #[cfg(target_os = "windows")]
    {
        extension.eq_ignore_ascii_case("dll")
    }
    #[cfg(target_os = "macos")]
    {
        extension.eq_ignore_ascii_case("dylib")
    }
    #[cfg(not(any(target_os = "windows", target_os = "macos")))]
    {
        extension.eq_ignore_ascii_case("so")
    }
}

/// Remove previous top-level shared-library artifacts from the selected
/// Cargo profile before building. This prevents a stale file from being
/// mistaken for output produced by the current invocation.
fn clear_stale_native_build_outputs(target_dir: &Path) -> Result<(), String> {
    let directory_metadata = match std::fs::symlink_metadata(target_dir) {
        Ok(metadata) => metadata,
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => return Ok(()),
        Err(error) => {
            return Err(format!(
                "cannot inspect Cargo output directory {}: {}",
                target_dir.display(),
                error
            ));
        }
    };
    if directory_metadata.file_type().is_symlink() || !directory_metadata.file_type().is_dir() {
        return Err(format!(
            "Cargo output path must be a real directory, not a symlink: {}",
            target_dir.display()
        ));
    }

    let entries = std::fs::read_dir(target_dir)
        .map_err(|error| format!("cannot list Cargo output directory: {}", error))?;
    for entry in entries {
        let entry = entry.map_err(|error| format!("cannot read Cargo output entry: {}", error))?;
        let path = entry.path();
        if !is_platform_shared_library(&path) {
            continue;
        }

        let file_type = entry.file_type().map_err(|error| {
            format!("cannot inspect Cargo output {}: {}", path.display(), error)
        })?;
        if file_type.is_symlink() || !file_type.is_file() {
            return Err(format!(
                "refusing non-regular stale Cargo shared-library output: {}",
                path.display()
            ));
        }

        std::fs::remove_file(&path).map_err(|error| {
            format!(
                "cannot remove stale Cargo output {}: {}",
                path.display(),
                error
            )
        })?;
    }
    Ok(())
}

/// Find the artifact Cargo produced. The configured Azro library filename may
/// differ from Cargo's crate/lib name; in that case accept exactly one
/// platform shared-library artifact in the profile directory.
fn find_built_native_library(
    target_dir: &Path,
    expected_filename: &std::ffi::OsStr,
) -> Result<PathBuf, String> {
    let expected = target_dir.join(expected_filename);
    match std::fs::symlink_metadata(&expected) {
        Ok(metadata) if metadata.file_type().is_symlink() => {
            return Err(format!(
                "Cargo output must not be a symlink: {}",
                expected.display()
            ));
        }
        Ok(metadata) if metadata.file_type().is_file() => return Ok(expected),
        Ok(_) => {
            return Err(format!(
                "Cargo output is not a regular file: {}",
                expected.display()
            ));
        }
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
        Err(error) => {
            return Err(format!(
                "cannot inspect expected Cargo output {}: {}",
                expected.display(),
                error
            ));
        }
    }

    let entries = std::fs::read_dir(target_dir)
        .map_err(|error| format!("cannot list Cargo output directory: {}", error))?;
    let mut candidates = Vec::new();
    for entry in entries {
        let entry = entry.map_err(|error| format!("cannot read Cargo output entry: {}", error))?;
        let file_type = entry
            .file_type()
            .map_err(|error| format!("cannot inspect Cargo output entry: {}", error))?;
        if file_type.is_file() && is_platform_shared_library(&entry.path()) {
            candidates.push(entry.path());
        }
    }

    match candidates.len() {
        1 => Ok(candidates.remove(0)),
        0 => Err(format!(
            "Cargo produced no platform shared library in {} (expected {})",
            target_dir.display(),
            expected.display()
        )),
        _ => {
            let names = candidates
                .iter()
                .filter_map(|path| path.file_name().and_then(|name| name.to_str()))
                .collect::<Vec<_>>()
                .join(", ");
            Err(format!(
                "Cargo produced multiple shared libraries in {}; cannot choose safely: {}",
                target_dir.display(),
                names
            ))
        }
    }
}

fn cmd_native_build(debug: bool) -> Result<(), String> {
    let cwd =
        std::env::current_dir().map_err(|e| format!("cannot get current directory: {}", e))?;

    // Verify we're in a native package
    let pkg_toml = cwd.join("package.toml");
    if !pkg_toml.exists() {
        return Err("no package.toml in the current directory".into());
    }
    let meta = azro_pkg::read_package_meta(&cwd)?;
    if meta.kind == azro_pkg::PackageKind::Az {
        return Err(format!(
            "package '{}' is not a native extension (kind = az). \
             Set `kind = \"native\"` and add a [native] section in package.toml.",
            meta.name
        ));
    }

    // Reject invalid output names before prompting or executing Cargo build scripts.
    azro_pkg::validate_native_library_name(&meta)?;

    let package_root = cwd
        .canonicalize()
        .map_err(|error| format!("cannot resolve package directory: {}", error))?;
    let native_dir = cwd.join("native");
    let native_metadata = std::fs::symlink_metadata(&native_dir)
        .map_err(|_| format!("no real `native/` directory found in {}", cwd.display()))?;
    if native_metadata.file_type().is_symlink() || !native_metadata.file_type().is_dir() {
        return Err("native build directory must be a real directory, not a symlink".into());
    }
    let canonical_native_dir = native_dir
        .canonicalize()
        .map_err(|error| format!("cannot resolve native build directory: {}", error))?;
    if canonical_native_dir.parent() != Some(package_root.as_path()) {
        return Err(
            "native build directory must be a direct child of the package directory".into(),
        );
    }

    let cargo_toml = canonical_native_dir.join("Cargo.toml");
    let cargo_metadata = std::fs::symlink_metadata(&cargo_toml)
        .map_err(|_| "no `native/Cargo.toml` found — native/ must be a Cargo crate with `crate-type = [\"cdylib\"]`".to_string())?;
    if cargo_metadata.file_type().is_symlink() || !cargo_metadata.file_type().is_file() {
        return Err("native/Cargo.toml must be a regular file, not a symlink".into());
    }

    native_consent::confirm_native_build(
        &meta.name,
        &cwd,
        (!meta.repository.trim().is_empty()).then_some(meta.repository.as_str()),
        NATIVE_LOAD_ASSUME_YES.load(Ordering::Relaxed),
    )?;

    let target_root = canonical_native_dir.join("target");
    let target_profile_dir = target_root.join(if debug { "debug" } else { "release" });
    for directory in [&target_root, &target_profile_dir] {
        match std::fs::symlink_metadata(directory) {
            Ok(metadata) if metadata.file_type().is_symlink() || !metadata.file_type().is_dir() => {
                return Err(format!(
                    "Cargo target path must be a real directory, not a symlink: {}",
                    directory.display()
                ));
            }
            Ok(_) => {}
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
            Err(error) => {
                return Err(format!(
                    "cannot inspect Cargo target path {}: {}",
                    directory.display(),
                    error
                ));
            }
        }
    }

    println!(
        "{} building native extension '{}' (mode: {})...",
        "→".cyan(),
        meta.name.bold(),
        if debug { "debug" } else { "release" }
    );
    println!("  cwd:    {}", canonical_native_dir.display());
    println!("  crate:  {}", cargo_toml.display());

    // A prior .so/.dylib/.dll in target/ is not evidence that this build
    // produced it. Remove stale profile outputs before launching Cargo.
    clear_stale_native_build_outputs(&target_profile_dir)?;

    let mut cmd = std::process::Command::new("cargo");
    cmd.arg("build").arg("--target-dir").arg(&target_root);
    if !debug {
        cmd.arg("--release");
    }
    cmd.current_dir(&canonical_native_dir);

    let status = cmd
        .status()
        .map_err(|e| format!("failed to run `cargo build`: {}", e))?;

    if !status.success() {
        return Err(format!(
            "cargo build failed with exit code {}",
            status.code().unwrap_or(-1)
        ));
    }

    // Always install the artifact produced by this Cargo invocation. Never
    // treat an older library already present in native/ as the new build output.
    let target_dir = target_profile_dir;
    let metadata = std::fs::symlink_metadata(&target_dir).map_err(|error| {
        format!(
            "expected Cargo build directory {}: {}",
            target_dir.display(),
            error
        )
    })?;
    if metadata.file_type().is_symlink() || !metadata.file_type().is_dir() {
        return Err(format!(
            "Cargo build directory must be a real directory, not a symlink: {}",
            target_dir.display()
        ));
    }

    let lib_path = azro_pkg::resolve_native_library_path(&package_root, &meta);
    let lib_filename = lib_path
        .file_name()
        .ok_or_else(|| "native library path has no filename".to_string())?;
    let lib_in_target = find_built_native_library(&target_dir, lib_filename)?;
    let built_bytes =
        install_built_native_library(&lib_in_target, &lib_path, &canonical_native_dir)?;

    println!(
        "  {} built {} ({} bytes)",
        "✓".green().bold(),
        lib_path.display(),
        built_bytes
    );
    println!();
    println!("Next steps:");
    println!("  azro verify              # verify the package + library");
    println!("  azro run main.az        # use the native module from azro");

    Ok(())
}

/// `azro native load <package>` — manually load (register) an installed
/// native module without running a script. Useful for debugging.
fn cmd_native_load(package: &str) -> Result<(), String> {
    install_native_loader_hook();
    let package_dir = azro_pkg::installed_package_dir(package)?;
    let meta = azro_pkg::read_package_meta(&package_dir)?;
    if meta.name != package {
        return Err(format!(
            "installed package name mismatch: requested '{}', manifest declares '{}'",
            package, meta.name
        ));
    }
    if meta.kind == azro_pkg::PackageKind::Az {
        return Err(format!("package '{}' is not a native module", package));
    }
    let library_path = azro_pkg::checked_native_library_path(&package_dir, &meta)?;
    native_consent::confirm_native_module_load(
        package,
        &library_path,
        NATIVE_LOAD_ASSUME_YES.load(Ordering::Relaxed),
    )?;
    // SAFETY: the user approved loading this native library (or supplied -y).
    // This is consent UX only; the library still has host-process privileges.
    let msg = unsafe { azro_pkg::load_native_module(&package_dir, &meta) }?;
    println!("{} {}", "✓".green().bold(), msg);
    Ok(())
}

/// `azro native list` — list installed packages that have a `[native]` section.
fn cmd_native_list() -> Result<(), String> {
    let pkgs_dir = azro_pkg::packages_dir();
    if !pkgs_dir.exists() {
        println!("No packages installed.");
        return Ok(());
    }

    let mut native_pkgs = Vec::new();
    for entry in std::fs::read_dir(&pkgs_dir).map_err(|e| format!("read_dir failed: {}", e))? {
        let entry = entry.map_err(|e| format!("dir entry failed: {}", e))?;
        let entry_type = entry
            .file_type()
            .map_err(|error| format!("cannot inspect package entry: {}", error))?;
        let installed_name = entry.file_name();
        if entry_type.is_symlink()
            || !entry_type.is_dir()
            || azro_pkg::validate_pkg_name(&installed_name.to_string_lossy()).is_err()
        {
            continue;
        }
        let path = entry.path();
        match azro_pkg::read_package_meta(&path) {
            Ok(meta) => {
                if meta.kind != azro_pkg::PackageKind::Az {
                    native_pkgs.push((
                        entry.file_name().to_string_lossy().to_string(),
                        azro_pkg::sanitize_terminal_text(&meta.version, 64),
                        meta.kind,
                    ));
                }
            }
            Err(_) => continue,
        }
    }

    if native_pkgs.is_empty() {
        println!("No native packages installed.");
        println!();
        println!("To create a native package:");
        println!("  {} my_lib --template native", "azro new".cyan());
        return Ok(());
    }

    println!("Installed native packages ({}):", native_pkgs.len());
    for (name, version, kind) in native_pkgs {
        println!(
            "  {} {} [{}]",
            azro_pkg::sanitize_terminal_text(&name, 128).bold(),
            format!("v{}", azro_pkg::sanitize_terminal_text(&version, 64)).dimmed(),
            kind.as_str()
        );
    }
    Ok(())
}

// =========================================================================
// Syntax profile management
// =========================================================================

fn cmd_syntax(action: SyntaxAction) -> Result<(), String> {
    match action {
        SyntaxAction::Init { template, output } => cmd_syntax_init(&template, output),
        SyntaxAction::Apply { target } => cmd_syntax_apply(&target),
        SyntaxAction::Validate => cmd_syntax_validate(),
        SyntaxAction::Info => cmd_syntax_info(),
    }
}

fn cmd_syntax_init(template: &str, output: Option<String>) -> Result<(), String> {
    let filename = output.unwrap_or_else(|| "syntax.toml".into());
    let path = PathBuf::from(&filename);

    if path.exists() {
        return Err(format!(
            "'{}' already exists in the current directory",
            filename
        ));
    }

    let content = match template {
        "hindi" => azro_syntax::HINDI_PROFILE_TEMPLATE,
        "python" => azro_syntax::PYTHON_PROFILE_TEMPLATE,
        "blank" | "custom" | "" => azro_syntax::BLANK_PROFILE_TEMPLATE,
        other => {
            return Err(format!(
                "unknown template '{}': use hindi, python, or blank",
                other
            ))
        }
    };

    fs::write(&path, content).map_err(|e| format!("cannot write '{}': {}", filename, e))?;

    println!(
        "{} created {} (template: {})",
        "✓".green().bold(),
        filename.bold(),
        template
    );
    println!();
    println!("Edit the file to customize your syntax, then run:");
    println!(
        "  {} — verify the profile is valid",
        "azro syntax validate".cyan()
    );
    println!(
        "  {} — rewrite source files in the profile's preferred form",
        "azro syntax apply main.az".cyan()
    );
    println!(
        "  {} — run a program (the profile is auto-discovered)",
        "azro run main.az".cyan()
    );

    Ok(())
}

static SYNTAX_REWRITE_TEMP_COUNTER: std::sync::atomic::AtomicU64 =
    std::sync::atomic::AtomicU64::new(0);

/// Replace a regular source file without writing through a symlink or hard link.
fn atomic_rewrite_source(path: &Path, content: &str) -> Result<(), String> {
    use std::sync::atomic::Ordering;

    let metadata = fs::symlink_metadata(path)
        .map_err(|error| format!("cannot inspect {}: {}", path.display(), error))?;
    if !metadata.file_type().is_file() {
        return Err(format!(
            "refusing to rewrite non-regular or symlink path: {}",
            path.display()
        ));
    }

    let parent = path
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let file_name = path
        .file_name()
        .ok_or_else(|| format!("source path has no file name: {}", path.display()))?;
    let (temporary_path, mut temporary_file) = loop {
        let id = SYNTAX_REWRITE_TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let mut name = std::ffi::OsString::from(".");
        name.push(file_name);
        name.push(format!(".azro-rewrite-{}-{}.tmp", std::process::id(), id));
        let candidate = parent.join(name);
        match fs::OpenOptions::new()
            .write(true)
            .create_new(true)
            .open(&candidate)
        {
            Ok(file) => break (candidate, file),
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(error) => return Err(format!("cannot create rewrite staging file: {}", error)),
        }
    };

    let write_result = temporary_file
        .write_all(content.as_bytes())
        .and_then(|_| temporary_file.sync_all())
        .and_then(|_| temporary_file.set_permissions(metadata.permissions()));
    drop(temporary_file);
    if let Err(error) = write_result {
        let _ = fs::remove_file(&temporary_path);
        return Err(format!("cannot stage rewritten source: {}", error));
    }

    #[cfg(windows)]
    match fs::remove_file(path) {
        Ok(()) => {}
        Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
        Err(error) => {
            let _ = fs::remove_file(&temporary_path);
            return Err(format!("cannot replace source file: {}", error));
        }
    }

    if let Err(error) = fs::rename(&temporary_path, path) {
        let _ = fs::remove_file(&temporary_path);
        return Err(format!("cannot atomically replace source file: {}", error));
    }
    Ok(())
}

fn cmd_syntax_apply(target: &str) -> Result<(), String> {
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let table = match azro_syntax::discover(&cwd)? {
        None => return Err("no syntax.toml found in the current directory".into()),
        Some(path) => {
            let profile = azro_syntax::load_profile(&path)?;
            if !profile.enabled {
                return Err(format!(
                    "syntax profile '{}' is disabled (enabled = false)",
                    path.display()
                ));
            }
            if let Err(errs) = azro_syntax::validate_profile(&profile) {
                let msgs: Vec<String> = errs.iter().map(|e| e.message.clone()).collect();
                return Err(format!("invalid syntax profile: {}", msgs.join("; ")));
            }
            azro_syntax::SyntaxTable::from_profile(&profile)
        }
    };

    if table.is_canonical {
        return Err("syntax profile is canonical — nothing to apply".into());
    }

    let files: Vec<PathBuf> = if target == "*" {
        let mut collected = Vec::new();
        let entries = fs::read_dir(&cwd)
            .map_err(|e| format!("cannot read directory '{}': {}", cwd.display(), e))?;
        for entry in entries.flatten() {
            let path = entry.path();
            if let Some(ext) = path.extension() {
                if ext == "az" {
                    collected.push(path);
                }
            }
        }
        collected.sort();
        collected
    } else {
        vec![PathBuf::from(target)]
    };

    if files.is_empty() {
        println!("No .az files to apply.");
        return Ok(());
    }

    println!(
        "{} applying syntax profile '{}' to {} file(s)",
        "→".cyan(),
        table.profile_name,
        files.len()
    );
    println!();

    let mut total_conversions = 0usize;
    for file in &files {
        match fs::symlink_metadata(file) {
            Ok(metadata) if metadata.file_type().is_file() => {}
            Ok(_) => {
                eprintln!(
                    "  {} refusing non-regular or symlink source {}",
                    "✗".red(),
                    file.display()
                );
                continue;
            }
            Err(error) => {
                eprintln!(
                    "  {} cannot inspect {}: {}",
                    "✗".red(),
                    file.display(),
                    error
                );
                continue;
            }
        }
        let raw = match azro_pkg::read_source_file_bounded(file) {
            Ok(s) => s,
            Err(e) => {
                eprintln!("  {} cannot read {}: {}", "✗".red(), file.display(), e);
                continue;
            }
        };
        let rewritten = table.to_profile(&raw);
        if raw == rewritten {
            println!("  {} {} (no changes)", "•".dimmed(), file.display());
            continue;
        }
        let conversions = count_token_changes(&raw, &rewritten);
        total_conversions += conversions;
        match atomic_rewrite_source(file, &rewritten) {
            Ok(_) => println!(
                "  {} {} ({} conversions)",
                "✓".green(),
                file.display(),
                conversions
            ),
            Err(e) => eprintln!(
                "  {} cannot safely rewrite {}: {}",
                "✗".red(),
                file.display(),
                e
            ),
        }
    }

    println!();
    println!(
        "{} {} total conversion(s) across {} file(s)",
        "✓".green().bold(),
        total_conversions,
        files.len()
    );
    Ok(())
}

fn count_token_changes(original: &str, rewritten: &str) -> usize {
    let orig_tokens: Vec<&str> = original.split_whitespace().collect();
    let new_tokens: Vec<&str> = rewritten.split_whitespace().collect();
    let mut changes = 0;
    let n = orig_tokens.len().max(new_tokens.len());
    for i in 0..n {
        let a = orig_tokens.get(i).copied().unwrap_or("");
        let b = new_tokens.get(i).copied().unwrap_or("");
        if a != b {
            changes += 1;
        }
    }
    changes
}

fn cmd_syntax_validate() -> Result<(), String> {
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let path = match azro_syntax::discover(&cwd)? {
        None => return Err("no syntax.toml found in the current directory".into()),
        Some(p) => p,
    };

    println!("{} validating {}", "→".cyan(), path.display());
    let profile = azro_syntax::load_profile(&path)?;

    println!("  name:        {}", profile.name);
    println!("  description: {}", profile.description);
    println!("  author:      {}", profile.author);
    println!("  version:     {}", profile.version);
    println!("  enabled:     {}", profile.enabled);
    println!("  canonical:   {}", profile.canonical);
    println!("  keywords:    {} entries", profile.keywords.len());
    println!("  operators:   {} entries", profile.operators.len());
    println!("  stdlib:      {} entries", profile.stdlib.len());
    println!("  language:    {} entries", profile.language.len());
    println!();

    match azro_syntax::validate_profile(&profile) {
        Ok(()) => {
            println!("{} syntax profile is valid", "✓".green().bold());
            Ok(())
        }
        Err(errs) => {
            eprintln!("{} syntax profile is invalid:", "✗".red().bold());
            for e in &errs {
                eprintln!("  {} {}", "•".red(), e.message);
            }
            Err(format!("{} validation error(s)", errs.len()))
        }
    }
}

fn cmd_syntax_info() -> Result<(), String> {
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let table = azro_syntax::load_for_dir(&cwd)?;

    println!("{}", "Azro Syntax Profile".cyan().bold());
    println!("────────────────────────────────");
    println!("  name:        {}", table.profile_name);
    println!("  description: {}", table.profile_description);
    println!("  author:      {}", table.profile_author);
    println!("  canonical:   {}", table.is_canonical);
    println!("  aliases:     {}", table.alias_count());
    println!("────────────────────────────────");

    if table.is_canonical {
        println!("Using canonical Azro syntax — no profile loaded.");
        println!();
        println!(
            "To create a profile, run: {}",
            "azro syntax init --template arabic".cyan()
        );
        return Ok(());
    }

    let kw = table.keyword_entries();
    if !kw.is_empty() {
        println!("Keyword aliases ({}):", kw.len());
        for (canonical, preferred) in &kw {
            println!("  {} → {}", canonical.dimmed(), preferred.bold());
        }
    }

    let std = table.stdlib_entries();
    if !std.is_empty() {
        println!("Stdlib aliases ({}):", std.len());
        for (canonical, preferred) in &std {
            println!("  {} → {}", canonical.dimmed(), preferred.bold());
        }
    }

    Ok(())
}

// =========================================================================
// Run — execute an Azro source file with syntax profile discovery
// =========================================================================

fn cmd_run(path: &Path) -> Result<(), String> {
    let raw = azro_pkg::read_source_file_bounded(path)?;

    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let table = azro_syntax::load_for_dir(&cwd)?;
    let src = if table.is_canonical {
        raw
    } else {
        eprintln!(
            "{} applying syntax profile '{}'",
            "→".cyan(),
            table.profile_name
        );
        table.to_canonical(&raw)
    };

    if let Ok(module) = azro_parser::parse(&src) {
        if azro_ast::uses_async_await(&module) {
            eprintln!(
                "{} async/await is currently sequential — no concurrency.",
                "warning:".yellow().bold()
            );
        }
    }

    let script_dir = path
        .canonicalize()
        .ok()
        .and_then(|resolved| resolved.parent().map(|parent| parent.to_path_buf()))
        .or_else(|| path.parent().map(|parent| parent.to_path_buf()));
    let src2 = src.clone();
    let handle = std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || -> Result<(), azro_interpreter::RuntimeError> {
            azro_std::register_all();
            let module = azro_parser::parse(&src2).map_err(|error| {
                azro_interpreter::RuntimeError::TypeError {
                    msg: error.to_string(),
                }
            })?;
            let mut interp = Interpreter::new();
            interp.script_dir = script_dir.clone();
            if let Some(directory) = script_dir {
                interp.globals.define(
                    "__script_dir__",
                    Value::Str(directory.to_string_lossy().into_owned()),
                );
            }
            interp.exec_module(&module)
        })
        .map_err(|e| format!("spawn: {e}"))?;

    match handle
        .join()
        .map_err(|_| "execution thread panicked".to_string())?
    {
        Ok(()) => Ok(()),
        Err(azro_interpreter::RuntimeError::ProcessExit { code }) => std::process::exit(code),
        Err(error) => Err(error.to_string()),
    }
}

#[cfg(test)]
mod native_build_artifact_tests {
    use super::{
        clear_stale_native_build_outputs, find_built_native_library, install_built_native_library,
    };
    use std::fs;
    use std::path::PathBuf;

    fn build_root(label: &str) -> PathBuf {
        let root = std::env::temp_dir().join(format!(
            "azro-native-build-{}-{}",
            std::process::id(),
            label
        ));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(root.join("native/target/release")).expect("create build tree");
        root
    }

    fn platform_library_filename(stem: &str) -> String {
        #[cfg(target_os = "windows")]
        {
            format!("{stem}.dll")
        }
        #[cfg(target_os = "macos")]
        {
            format!("lib{stem}.dylib")
        }
        #[cfg(not(any(target_os = "windows", target_os = "macos")))]
        {
            format!("lib{stem}.so")
        }
    }

    #[test]
    fn removes_stale_shared_libraries_before_a_new_build() {
        let root = build_root("clear-stale");
        let target = root.join("native/target/release");
        let stale = target.join(platform_library_filename("stale"));
        fs::write(&stale, b"stale").expect("write stale library");

        clear_stale_native_build_outputs(&target).expect("stale library should be removed");
        assert!(!stale.exists());

        let expected = platform_library_filename("expected");
        assert!(find_built_native_library(&target, std::ffi::OsStr::new(&expected)).is_err());

        fs::remove_dir_all(root).expect("cleanup");
    }

    #[cfg(unix)]
    #[test]
    fn refuses_symlinked_stale_shared_library_outputs() {
        use std::os::unix::fs::symlink;

        let root = build_root("clear-stale-symlink");
        let target = root.join("native/target/release");
        let outside = root.join("outside-library");
        let stale = target.join(platform_library_filename("stale"));
        fs::write(&outside, b"outside").expect("write outside file");
        symlink(&outside, &stale).expect("create stale output symlink");

        assert!(clear_stale_native_build_outputs(&target).is_err());
        assert_eq!(fs::read(&outside).expect("read outside file"), b"outside");

        fs::remove_dir_all(root).expect("cleanup");
    }

    #[test]
    fn finds_a_single_cargo_artifact_when_azro_filename_is_customized() {
        let root = build_root("custom-library-name");
        let target = root.join("native/target/release");
        let cargo_output = target.join(platform_library_filename("cargo_crate"));
        fs::write(&cargo_output, b"cargo output").expect("write Cargo output");

        let expected_filename = platform_library_filename("azro_custom_name");
        let expected = std::ffi::OsStr::new(&expected_filename);
        let found = super::find_built_native_library(&target, expected)
            .expect("one shared library should be selected");
        assert_eq!(found, cargo_output);

        fs::remove_dir_all(root).expect("cleanup");
    }

    #[test]
    fn rejects_ambiguous_cargo_shared_library_outputs() {
        let root = build_root("ambiguous-library");
        let target = root.join("native/target/release");
        fs::write(target.join(platform_library_filename("one")), b"one")
            .expect("write first library");
        fs::write(target.join(platform_library_filename("two")), b"two")
            .expect("write second library");

        let expected_filename = platform_library_filename("custom");
        let expected = std::ffi::OsStr::new(&expected_filename);
        assert!(super::find_built_native_library(&target, expected).is_err());

        fs::remove_dir_all(root).expect("cleanup");
    }

    #[test]
    fn replaces_an_existing_native_library_with_the_new_cargo_artifact() {
        let root = build_root("replace-old");
        let native_dir = root.join("native");
        let source = native_dir.join("target/release/libdemo.so");
        let destination = native_dir.join("libdemo.so");
        fs::write(&source, b"fresh build output").expect("write Cargo artifact");
        fs::write(&destination, b"stale installed library").expect("write old library");

        let copied = install_built_native_library(&source, &destination, &native_dir)
            .expect("new artifact should replace old library");

        assert_eq!(copied, b"fresh build output".len() as u64);
        assert_eq!(
            fs::read(&destination).expect("read installed library"),
            b"fresh build output"
        );
        fs::remove_dir_all(root).expect("cleanup");
    }

    #[cfg(unix)]
    #[test]
    fn refuses_to_write_through_a_symlinked_library_destination() {
        use std::os::unix::fs::symlink;

        let root = build_root("symlink-destination");
        let native_dir = root.join("native");
        let source = native_dir.join("target/release/libdemo.so");
        let destination = native_dir.join("libdemo.so");
        let outside = root.join("outside-library");
        fs::write(&source, b"fresh build output").expect("write Cargo artifact");
        fs::write(&outside, b"do not modify").expect("write outside target");
        symlink(&outside, &destination).expect("create destination symlink");

        assert!(install_built_native_library(&source, &destination, &native_dir).is_err());
        assert_eq!(
            fs::read(&outside).expect("read outside target"),
            b"do not modify"
        );
        fs::remove_dir_all(root).expect("cleanup");
    }
}

#[cfg(test)]
mod syntax_apply_file_security_tests {
    use super::atomic_rewrite_source;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static NEXT_ID: AtomicUsize = AtomicUsize::new(0);

    fn test_dir() -> PathBuf {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("azro-syntax-rewrite-{}-{}", std::process::id(), id));
        std::fs::create_dir(&path).expect("create test directory");
        path
    }

    #[test]
    fn atomically_rewrites_regular_files() {
        let root = test_dir();
        let file = root.join("main.az");
        std::fs::write(&file, "old").unwrap();
        atomic_rewrite_source(&file, "new").unwrap();
        assert_eq!(std::fs::read_to_string(&file).unwrap(), "new");
        std::fs::remove_dir_all(root).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn replaces_symlink_entry_without_modifying_its_target() {
        use std::os::unix::fs::symlink;
        let root = test_dir();
        let target = root.join("outside.txt");
        let link = root.join("linked.az");
        std::fs::write(&target, "sensitive original").unwrap();
        symlink(&target, &link).unwrap();

        assert!(atomic_rewrite_source(&link, "rewritten").is_err());
        assert_eq!(
            std::fs::read_to_string(&target).unwrap(),
            "sensitive original"
        );
        std::fs::remove_dir_all(root).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn replacement_does_not_modify_other_hard_links() {
        let root = test_dir();
        let file = root.join("main.az");
        let other_link = root.join("other.txt");
        std::fs::write(&file, "original").unwrap();
        std::fs::hard_link(&file, &other_link).unwrap();
        atomic_rewrite_source(&file, "updated").unwrap();
        assert_eq!(std::fs::read_to_string(&file).unwrap(), "updated");
        assert_eq!(std::fs::read_to_string(&other_link).unwrap(), "original");
        std::fs::remove_dir_all(root).unwrap();
    }
}
