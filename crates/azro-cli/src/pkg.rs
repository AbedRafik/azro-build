// azro — package manager + syntax profile manager + runner for azro lang
//
// The results go to the output stream; the notes, the warnings and the
// failures go to the error stream. Both speak through the roles of `term`
// and the reports of `report`, shared with `azroc` by the library, so the
// two programs have one wording and one decision of color per stream.
mod native_consent;

use azro_cli::report::{self, EXIT_FAILURE, EXIT_USAGE, Failure, FileRefusal};
use azro_cli::term::{self, ColorChoice, Role, Styles};
use azro_pkg::IntegrityError;
use clap::{CommandFactory, FromArgMatches, Parser, Subcommand};
use std::fs;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};

use azro_interpreter::{Interpreter, Value};
use std::sync::atomic::{AtomicBool, Ordering};

/// The name of the program as the user types it, whatever the name of its
/// file (`azro.exe` on Windows).
const PROGRAM: &str = "azro";

static NATIVE_LOAD_ASSUME_YES: AtomicBool = AtomicBool::new(false);

/// The two streams of the program, each with its own decision of color: the
/// output stream carries the results, the error stream the diagnostics and
/// the notices. Their decisions are taken once, in `main`.
#[derive(Clone, Copy)]
struct Streams {
    results: Styles,
    diagnostics: Styles,
}

impl Streams {
    fn new(choice: ColorChoice) -> Self {
        Self {
            results: Styles::stdout(choice),
            diagnostics: Styles::stderr(choice),
        }
    }

    /// A notice on the error stream: what the program is doing, or a remark
    /// that is not a result.
    fn note(&self, text: &str) {
        eprintln!("{} {text}", self.diagnostics.accent("note:"));
    }

    /// A warning on the error stream: what deserves attention without
    /// failing.
    fn warn(&self, text: &str) {
        eprintln!("{} {text}", self.diagnostics.warning("warning:"));
    }

    /// One line of a list of results: a marker and its text, indented.
    fn item(&self, marker: &str, role: Role, text: &str) {
        println!("  {} {text}", self.results.paint(role, marker));
    }

    fn ok(&self, text: &str) {
        self.item("✓", Role::Success, text);
    }

    fn bad(&self, text: &str) {
        self.item("✗", Role::Error, text);
    }

    fn attention(&self, text: &str) {
        self.item("!", Role::Warning, text);
    }

    fn muted(&self, text: &str) {
        self.item("•", Role::Secondary, text);
    }
}

/// Why a command stops: the report written on the error stream and the code
/// of the exit of the program (1 for a failure, 2 for a usage error).
struct CommandFailure {
    report: Box<Failure>,
    code: i32,
}

impl From<Failure> for CommandFailure {
    fn from(report: Failure) -> Self {
        Self {
            report: Box::new(report),
            code: EXIT_FAILURE,
        }
    }
}

impl CommandFailure {
    /// A usage error: the exit code is 2, as for every usage error of
    /// `azroc`.
    fn usage(report: Failure) -> Self {
        Self {
            report: Box::new(report),
            code: EXIT_USAGE,
        }
    }
}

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
    /// Color the output: auto (on a terminal only), always or never
    #[arg(
        long = "color",
        value_name = "WHEN",
        global = true,
        default_value = "auto"
    )]
    color: ColorChoice,
    #[command(subcommand)]
    command: Command,
}

#[derive(Subcommand)]
enum Command {
    // ─────────────────── Package management ───────────────────
    /// Install a package: `azro add User/Lib` (GitHub shorthand) or `azro add name` (registry)
    #[command(
        long_about = "Install a package from GitHub, from the official registry or from a Git repository.",
        after_long_help = "Sources:\n  User/Lib           GitHub shorthand: https://github.com/User/Lib\n  name               a package of the official registry\n  git:https://…      a Git repository over HTTPS\n  github:User/Lib    the GitHub shorthand, spelled out\n\nExamples:\n  azro add User/Lib\n  azro add name\n  azro add git:https://github.com/User/Lib"
    )]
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
    #[command(
        long_about = "Create a new syntax profile (syntax.toml) in the current directory, from a template.",
        after_long_help = "Templates:\n  hindi     the Hindi profile (Devanagari)\n  python    the Python-style profile\n  blank     a profile without aliases, to write your own\n\nExamples:\n  azro syntax init --template hindi\n  azro syntax init --template python\n  azro syntax init"
    )]
    Init {
        /// Profile template to use: hindi, python, or blank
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
    let cli = parse_cli();
    NATIVE_LOAD_ASSUME_YES.store(cli.yes, Ordering::Relaxed);
    let streams = Streams::new(cli.color);
    let result = match cli.command {
        Command::Add { package, name } => cmd_add(&package, name, &streams),
        Command::Remove { package } => cmd_remove(&package, &streams),
        Command::Update => cmd_update(&streams),
        Command::Upgrade => cmd_upgrade(&streams),
        Command::Search { query } => cmd_search(&query, &streams),
        Command::List => cmd_list(&streams),
        Command::Registry => cmd_registry(&streams),
        Command::Info { package } => cmd_info(&package, &streams),
        Command::New {
            name,
            template,
            git,
        } => cmd_new(&name, &template, git, &streams),
        Command::Init { name, template } => cmd_init(name, &template, &streams),
        Command::Verify => cmd_verify(&streams),
        Command::Publish => cmd_publish(&streams),
        Command::Native { action } => cmd_native(action, &streams),
        Command::Syntax { action } => cmd_syntax(action, &streams),
        Command::Run { file } => cmd_run(&file, &streams),
    };
    if let Err(failure) = result {
        eprintln!("{}", failure.report.render(&streams.diagnostics));
        std::process::exit(failure.code);
    }
}

/// The command line, parsed by clap. What clap answers itself (`--help`,
/// `--version`, a usage error) goes through the roles of `term`, on the
/// stream of clap and with its exit code: 0 for the help and the version,
/// 2 for a usage error.
fn parse_cli() -> Cli {
    // The answer of clap follows `--color`, read here before the argument
    // is parsed: one decision of color for the whole output.
    let color = term::requested_color(std::env::args_os());
    let mut command = Cli::command();
    let mut matches = match command.try_get_matches_from_mut(std::env::args_os()) {
        Ok(matches) => matches,
        Err(error) => clap_failure(error, color),
    };
    match Cli::from_arg_matches_mut(&mut matches) {
        Ok(cli) => cli,
        Err(error) => clap_failure(error, color),
    }
}

/// The answer of clap on its stream, written as clap would write it: a
/// closed pipe is not an error of the program.
fn clap_failure(error: clap::Error, color: ColorChoice) -> ! {
    let text = error.render().to_string();
    let written = if error.use_stderr() {
        write(
            &report::clap_error_as(PROGRAM, &text, &Styles::stderr(color)),
            &mut std::io::stderr(),
        )
    } else {
        write(
            &report::clap_help(&text, &Styles::stdout(color)),
            &mut std::io::stdout(),
        )
    };
    // A closed pipe is not an error of the program: the code is that of the
    // answer of clap. The help and the version succeed, a usage error does
    // not.
    let _ = written;
    std::process::exit(if error.use_stderr() {
        EXIT_USAGE
    } else {
        report::EXIT_SUCCESS
    })
}

/// Write one rendered text on one stream, then flush the stream.
fn write(text: &str, stream: &mut dyn Write) -> std::io::Result<()> {
    stream.write_all(text.as_bytes())?;
    stream.flush()
}

/// `text` without the characters the terminal must not receive, cut to
/// `max_chars` characters.
fn safe(text: &str, max_chars: usize) -> String {
    azro_pkg::sanitize_terminal_text(text, max_chars)
}

/// The directory the command runs in, as the user sees it.
fn current_directory() -> String {
    std::env::current_dir()
        .map(|directory| directory.display().to_string())
        .unwrap_or_else(|_| ".".to_owned())
}

/// The directory of the installed packages, as a report names it.
fn packages_place() -> String {
    azro_pkg::packages_dir().display().to_string()
}

/// The result of a function of `azro-pkg`, whose message says what failed:
/// the report adds where, the likely cause and the next step.
fn package<T>(result: Result<T, String>) -> Result<T, CommandFailure> {
    result.map_err(|message| package_failure(&message).into())
}

/// The failure of a function of `azro-pkg`, by the kind of its message.
fn package_failure(message: &str) -> Failure {
    let what = message.to_owned();
    if message.contains("is not installed") {
        Failure::new(what)
            .at(packages_place())
            .with_cause("no package of that name is installed there")
            .with_next_step("run `azro list` to see the installed packages, or install the package first: `azro add User/Lib` takes a GitHub repository, `azro add name` a package of the official registry")
    } else if message.starts_with("package name") || message.starts_with("invalid native") {
        invalid_name(message)
    } else if message.contains("already installed") {
        Failure::new(what)
            .at(packages_place())
            .with_next_step("run `azro remove <name>` first, or install it under another name with `azro add <source> --name <new-name>`")
    } else if message.starts_with("repository URL") {
        Failure::new(what)
            .at("the source given to `azro add`")
            .with_next_step("give a GitHub shorthand (`User/Lib`) or an HTTPS address (`git:https://github.com/User/Lib`), without query string nor fragment")
    } else if message.starts_with("failed to run git") {
        Failure::new(what)
            .with_cause("git is not installed or cannot be started")
            .with_next_step("install git, then rerun the command")
    } else if message.starts_with("git clone failed") {
        Failure::new(what)
            .with_cause("the repository could not be cloned: it may not exist, this user may not read it, or the network may be unreachable")
            .with_next_step("check the address of the repository and the access to the network, then rerun the command")
    } else if message.contains("package.toml")
        || message.starts_with("only a native-only package")
        || message.starts_with("package entry path")
    {
        Failure::new(what).with_next_step("correct package.toml, then rerun the command")
    } else {
        library_system_failure(message)
    }
}

/// A name the package system refuses.
fn invalid_name(message: &str) -> Failure {
    Failure::new(message.to_owned())
        .with_cause("a package name is not empty, is at most 128 bytes, and holds only characters portable across the supported filesystems")
        .with_next_step("give another name (letters, digits, '-' and '_' are safe), or override the derived name with `--name`")
}

/// A name that is neither a GitHub shorthand nor a package of the official
/// registry.
fn unknown_package(name: &str) -> Failure {
    Failure::new(format!(
        "package '{}' is not in the official registry",
        safe(name, 128)
    ))
    .at("the official registry (registry/official.toml)")
    .with_cause("a name without a slash is looked up in the official registry, which has no entry of that name")
    .with_next_step("run `azro registry` to read the names of the registry, or give a GitHub shorthand: `azro add User/Lib`")
}

/// A failure the system answered, when the caller holds its error: the cause
/// and the next step follow the kind of the error ([`FileRefusal`]), never
/// the wording of the system, which differs on Windows. `None` when the kind
/// says nothing about a path (the failure has its own cause).
fn system_failure(refusal: Option<FileRefusal>, message: &str) -> Failure {
    let failure = Failure::new(message.to_owned());
    match refusal {
        Some(FileRefusal::Missing) => failure
            .with_cause("the path does not exist")
            .with_next_step("check the name of the file or the directory and the current directory, then rerun the command"),
        Some(FileRefusal::Directory) => failure
            .with_cause("the path names a directory where a file is expected")
            .with_next_step("give the path of a file, then rerun the command"),
        Some(FileRefusal::Unreadable) => failure
            .with_cause("this user is not allowed to do that there")
            .with_next_step("check the rights of this user on the path, then rerun the command"),
        None => failure.with_next_step("read the message above, correct its cause, then rerun the command"),
    }
}

/// The same failure for a message of the library `azro-pkg`, which hands
/// over the text of the error of the system and not the error: the caller
/// holds no error to classify, so the wording of Linux is read as a last
/// resort.
fn library_system_failure(message: &str) -> Failure {
    let refusal = if message.contains("No such file or directory") {
        Some(FileRefusal::Missing)
    } else if message.contains("Is a directory") {
        Some(FileRefusal::Directory)
    } else if message.contains("Permission denied") {
        Some(FileRefusal::Unreadable)
    } else {
        None
    };
    system_failure(refusal, message)
}

/// A failure about the native library of a package or about its build: the
/// message says what, the next step follows its kind.
fn native_failure(message: &str, package_dir: &Path) -> Failure {
    let place = package_dir.display().to_string();
    if message.starts_with("native library not found") {
        Failure::new(message.to_owned())
            .at(place)
            .with_cause("the library was not built, or the package was installed without it")
            .with_next_step("run `azro native build` in the directory of the package, or install the package again with `azro add`")
    } else if message.starts_with("Cargo produced") {
        Failure::new(message.to_owned())
            .at(place)
            .with_cause("Cargo did not produce the one shared library the package declares")
            .with_next_step("check `crate-type = [\"cdylib\"]` in native/Cargo.toml and the name of the library in package.toml, then rerun `azro native build`")
    } else if message.contains("symlink")
        || message.starts_with("refusing")
        || message.contains("must be")
    {
        Failure::new(message.to_owned())
            .at(place)
            .with_next_step("replace the path by a regular file or a real directory inside the package, then rerun the command")
    } else {
        library_system_failure(message).at(place)
    }
}

/// A native module was not loaded, or not built, because the approval was
/// not given.
fn consent_failure(message: &str, action: &str) -> Failure {
    Failure::new(message.to_owned())
        .with_cause("a native module runs with the rights of this user: it is loaded only after a visible approval")
        .with_next_step(format!(
            "review the package, then rerun the command with `--yes` to {action} it"
        ))
}

/// A failure about the syntax profile: the message says what, the profile
/// is where.
fn profile_failure(message: &str, path: Option<&Path>) -> Failure {
    let failure = report::profile_error(message);
    match path {
        Some(path) => failure.at(path.display().to_string()),
        None => failure,
    }
}

/// No syntax profile was found for the current directory.
fn no_profile(cwd: &Path) -> Failure {
    Failure::new("no syntax.toml found for the current directory")
        .at(cwd.display().to_string())
        .with_cause("a syntax profile is looked up in the current directory and in the directories above it")
        .with_next_step("run `azro syntax init --template hindi` to create one, or run the command in the directory of the profile")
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

/// Run the recovery of the library at the start of a command which reads or
/// changes an installed package, and say on the error stream, for each update
/// which was interrupted, what was found and what was done. A state the
/// library does not resolve by itself is a warning: the previous version
/// stays in its backup until the user acts.
fn recover_and_note(streams: &Streams) {
    for recovery in azro_pkg::recover_installed() {
        let package = if recovery.package.is_empty() {
            "a package".to_owned()
        } else {
            format!("package '{}'", safe(&recovery.package, 128))
        };
        let detail = safe(&recovery.detail, 400);
        if recovery.action == azro_pkg::RecoveryAction::LeftAlone {
            streams.warn(&format!(
                "an update of {package} was interrupted and was left as it is: {detail}"
            ));
            streams.note(&format!(
                "look at what the message above says was kept, under {}, then rerun the command",
                packages_place()
            ));
        } else {
            streams.note(&format!(
                "recovered the update of {package} which was interrupted: {detail}"
            ));
        }
    }
}

fn cmd_add(
    package_source: &str,
    name_override: Option<String>,
    streams: &Streams,
) -> Result<(), CommandFailure> {
    // Determine the package name and source.
    // Supported formats:
    //   1. `User/Lib`       — GitHub shorthand → https://github.com/User/Lib
    //   2. `name`           — official registry lookup
    //   3. `git:<url>`      — raw Git URL
    //   4. `github:User/Lib`— explicit GitHub (legacy, still works)
    let (pkg_name, source) = if let Some(rest) = package_source.strip_prefix("github:") {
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
    } else if let Some(url) = package_source.strip_prefix("git:") {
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
    } else if package_source.contains('/') {
        // User/Lib shorthand → GitHub.
        let name = name_override.unwrap_or_else(|| {
            package_source
                .trim_end_matches('/')
                .split('/')
                .next_back()
                .unwrap_or(package_source)
                .trim_end_matches(".git")
                .to_string()
        });
        let url = format!("https://github.com/{}", package_source);
        (name, url)
    } else {
        // Official registry lookup
        let entry = azro_pkg::read_registry_entry(package_source)
            .ok_or_else(|| unknown_package(package_source))?;
        let name = name_override.unwrap_or_else(|| entry.name.clone());
        (name, entry.repository)
    };

    // Validate before writing package-controlled text to the terminal.
    package(azro_pkg::validate_pkg_name(&pkg_name))?;
    // An update which was interrupted is recovered before this installation
    // takes its place.
    recover_and_note(streams);
    streams.note(&format!(
        "installing '{}' from {}",
        safe(&pkg_name, 128),
        safe(&azro_pkg::sanitize_package_source_url(&source), 512)
    ));

    let message = package(azro_pkg::install_from_git(&source, &pkg_name))?;
    println!("{} {message}", streams.results.success("✓"));
    Ok(())
}

fn cmd_remove(package_name: &str, streams: &Streams) -> Result<(), CommandFailure> {
    package(azro_pkg::validate_pkg_name(package_name))?;
    // The whole of the package is removed, never a part of it kept in a
    // backup by an interrupted update.
    recover_and_note(streams);
    streams.note(&format!("removing '{}'...", safe(package_name, 128)));
    let message = package(azro_pkg::remove_package(package_name))?;
    println!("{} {message}", streams.results.success("✓"));
    Ok(())
}

/// Where the previous version of a package is after its update failed.
enum Previous {
    /// The update did not start: the package was not moved.
    Untouched,
    /// The previous version is in place again.
    Restored,
    /// The previous version is still in its backup.
    Kept(PathBuf),
}

/// The failure of the update of one package: the message of the library says
/// what, the place is the directory of the packages, the likely cause follows
/// the kind of the message, and the one next step says first where the
/// previous version is.
fn update_failure(name: &str, source: &str, message: &str, previous: Previous) -> Failure {
    let (cause, action): (String, String) = if message.starts_with("repository URL")
        || message.starts_with("local repository")
    {
        (
            format!(
                "the source recorded for the package (`{}`) is neither an address over HTTPS nor a local repository which can be read ({})",
                safe(source, 512),
                safe(message, 240)
            ),
            format!(
                "reinstall the package from an address over HTTPS: `azro remove {name}`, then `azro add git:https://github.com/User/Lib`"
            ),
        )
    } else if message.starts_with("git clone failed") {
        (
            "the repository could not be cloned: it may not exist, this user may not read it, or the network may be unreachable"
                .to_owned(),
            "check the address of the repository and the access to the network, then rerun `azro update`"
                .to_owned(),
        )
    } else if message.starts_with("failed to run git") {
        (
            "git is not installed or cannot be started".to_owned(),
            "install git, then rerun `azro update`".to_owned(),
        )
    } else if message.contains("package.toml") || message.starts_with("package manifest name") {
        (
            "the new version was cloned, but its package.toml is invalid or names another package"
                .to_owned(),
            format!(
                "reinstall the package once its manifest is corrected: `azro remove {name}`, then `azro add <its source>`"
            ),
        )
    } else {
        (
            "the installation of the new version did not complete".to_owned(),
            format!("reinstall the package: `azro remove {name}`, then `azro add <its source>`"),
        )
    };
    let next_step = match previous {
        Previous::Untouched => action,
        Previous::Restored => format!("the previous version of '{name}' is in place; {action}"),
        Previous::Kept(backup) => format!(
            "the previous version of '{name}' is kept in {}; move it back by hand, then {action}",
            safe(&backup.display().to_string(), 240)
        ),
    };
    Failure::new(format!(
        "the update of package '{}' failed: {}",
        safe(name, 128),
        safe(message, 240)
    ))
    .at(packages_place())
    .with_cause(cause)
    .with_next_step(next_step)
}

/// Update one package as a transaction of the library which the command line
/// owns from its beginning to its end: the journal is written and the previous
/// version moved to its backup before the installation starts; the
/// installation leaves the journal alone; the transaction is finished when it
/// succeeded and aborted, which puts the previous version back, when it
/// failed. The line of the result is printed on the output stream; the
/// failure, when there is one, is returned for the report.
fn update_package(name: &str, source: &str, streams: &Streams) -> Result<(), Failure> {
    let backup = azro_pkg::begin_update(name)
        .map_err(|message| update_failure(name, source, &message, Previous::Untouched))?;
    match azro_pkg::install_update(source, name) {
        Ok(message) => match azro_pkg::finish_update(name) {
            Ok(()) => {
                println!("{}", streams.results.success("updated"));
                Ok(())
            }
            Err(error) => {
                // The new version is installed and recorded; only the backup
                // of the previous one could not be removed. The next command
                // removes it, and says so if it still cannot.
                println!(
                    "{} updated, but the previous version remains in its backup, which the next command removes: {} ({})",
                    streams.results.warning("!"),
                    safe(&error, 240),
                    safe(&message, 240)
                );
                Ok(())
            }
        },
        Err(error) => {
            // The installation failed: the previous version is put back here
            // and now; when it cannot be, it stays in its backup.
            let restored = azro_pkg::abort_update(name).is_ok();
            if restored {
                println!(
                    "{} update failed; the previous package is restored: {}",
                    streams.results.error("failed"),
                    safe(&error, 240)
                );
                Err(update_failure(name, source, &error, Previous::Restored))
            } else {
                println!(
                    "{} update failed: {}; the previous version was not put back and is kept at {}",
                    streams.results.error("failed"),
                    safe(&error, 240),
                    safe(&backup.display().to_string(), 240)
                );
                Err(update_failure(name, source, &error, Previous::Kept(backup)))
            }
        }
    }
}

fn cmd_update(streams: &Streams) -> Result<(), CommandFailure> {
    recover_and_note(streams);
    let installed = azro_pkg::list_installed();
    if installed.is_empty() {
        println!("No packages installed.");
        println!(
            "Use `{}` to install a package.",
            streams.results.accent("azro add User/Lib")
        );
        return Ok(());
    }

    streams.note(&format!("updating {} package(s)...", installed.len()));
    let mut updated = 0;
    let mut failures: Vec<Failure> = Vec::new();
    for pkg_info in &installed {
        // Package names cannot contain whitespace, so the first token is stable.
        let name = pkg_info.split_whitespace().next().unwrap_or("");
        if name.is_empty() {
            continue;
        }
        print!(
            "  {} {}... ",
            streams.results.secondary("•"),
            streams.results.heading(name)
        );

        // Read and validate everything before the transaction starts.
        if let Err(error) = azro_pkg::installed_package_dir(name) {
            println!("{} {}", streams.results.error("failed"), safe(&error, 240));
            failures.push(package_failure(&error));
            continue;
        }
        let source = azro_pkg::installed_package_source(name)
            .ok()
            .flatten()
            .or_else(|| azro_pkg::read_registry_entry(name).map(|entry| entry.repository));
        let Some(source) = source else {
            println!(
                "{}",
                streams
                    .results
                    .warning("no source found; existing package kept")
            );
            failures.push(
                Failure::new(format!(
                    "the update of package '{}' failed: no source is recorded for it and the official registry has no entry of it",
                    safe(name, 128)
                ))
                .at(packages_place())
                .with_cause("neither the record of the installation nor package.toml names a repository")
                .with_next_step(format!(
                    "reinstall the package from its repository: `azro remove {name}`, then `azro add User/Lib`"
                )),
            );
            continue;
        };
        match update_package(name, &source, streams) {
            Ok(()) => updated += 1,
            Err(failure) => failures.push(failure),
        }
    }
    println!();
    let failed = failures.len();
    if failed == 0 {
        println!(
            "{} {updated} updated, {failed} failed",
            streams.results.success("✓")
        );
        Ok(())
    } else {
        println!(
            "{} {updated} updated, {failed} failed",
            streams.results.error("✗")
        );
        // The report on the error stream is that of the first failure; every
        // failure has its line on the output stream.
        Err(failures.swap_remove(0).into())
    }
}

fn cmd_upgrade(streams: &Streams) -> Result<(), CommandFailure> {
    println!(
        "{}",
        streams.results.heading("Upgrade of the azro language")
    );
    // The latest release is read on the repository; azro downloads nothing itself.
    println!("  Repository: https://github.com/AbedRafik/azro-lang");
    println!();
    println!("To upgrade azro manually:");
    println!(
        "  1. Pull the latest changes:  {}",
        streams.results.accent("git pull origin main")
    );
    println!(
        "  2. Rebuild:                  {}",
        streams.results.accent("cargo build --release")
    );
    println!(
        "  3. Reinstall:                {}",
        streams.results.accent("./install.sh")
    );
    println!();
    println!("Or re-clone from scratch:");
    println!(
        "  {}",
        streams
            .results
            .accent("git clone https://github.com/AbedRafik/azro-lang.git")
    );
    Ok(())
}

fn cmd_search(query: &str, streams: &Streams) -> Result<(), CommandFailure> {
    let results = azro_pkg::search_registry(query);
    if results.is_empty() {
        println!("No packages found matching '{}'.", safe(query, 200));
        println!("Run `azro registry` to read every package of the official registry.");
        return Ok(());
    }
    println!("Found {} package(s):", results.len());
    for entry in results {
        println!(
            "  {} {} — {}",
            streams.results.heading(&safe(&entry.name, 128)),
            streams
                .results
                .secondary(&format!("v{}", safe(&entry.version, 64))),
            safe(&entry.description, 200)
        );
    }
    Ok(())
}

fn cmd_list(streams: &Streams) -> Result<(), CommandFailure> {
    recover_and_note(streams);
    let installed = azro_pkg::list_installed();
    if installed.is_empty() {
        println!("No packages installed.");
        println!(
            "Use `{}` to install a package.",
            streams.results.accent("azro add User/Lib")
        );
        return Ok(());
    }
    println!("Installed packages ({}):", installed.len());
    for pkg in &installed {
        streams.ok(&safe(pkg, 400));
    }
    Ok(())
}

fn cmd_registry(streams: &Streams) -> Result<(), CommandFailure> {
    let entries = azro_pkg::list_registry();
    if entries.is_empty() {
        println!("Registry is empty.");
        return Ok(());
    }
    println!("Official registry packages ({}):", entries.len());
    for entry in entries {
        let installed = if azro_pkg::is_installed(&entry.name) {
            format!(" {}", streams.results.success("[installed]"))
        } else {
            String::new()
        };
        println!(
            "  {} {} — {}{}",
            streams.results.heading(&safe(&entry.name, 128)),
            streams
                .results
                .secondary(&format!("v{}", safe(&entry.version, 64))),
            safe(&entry.description, 200),
            installed
        );
    }
    Ok(())
}

fn cmd_info(package_name: &str, streams: &Streams) -> Result<(), CommandFailure> {
    recover_and_note(streams);
    if azro_pkg::is_installed(package_name) {
        let path = azro_pkg::install_path(package_name);
        match azro_pkg::read_package_meta(&path) {
            Ok(meta) => {
                println!(
                    "  {} {} {}",
                    streams.results.heading(&safe(package_name, 128)),
                    streams
                        .results
                        .accent(&format!("v{}", safe(&meta.version, 64))),
                    streams.results.success("[installed]")
                );
                print_details(
                    &meta.description,
                    &meta.author,
                    &meta.license,
                    &meta.repository,
                    Some(meta.entry.as_str()),
                    &meta.dependencies,
                );
            }
            Err(error) => {
                streams.warn(&format!(
                    "package '{}' is installed, but its package.toml cannot be read: {}",
                    safe(package_name, 128),
                    safe(&error, 240)
                ));
                println!(
                    "  {} {}",
                    streams.results.heading(&safe(package_name, 128)),
                    streams.results.success("[installed]")
                );
                streams.note("run `azro verify` in that directory to read the cause");
            }
        }
        return print_integrity(package_name, streams);
    }

    if let Some(entry) = azro_pkg::read_registry_entry(package_name) {
        println!(
            "  {} {} {}",
            streams.results.heading(&safe(&entry.name, 128)),
            streams
                .results
                .accent(&format!("v{}", safe(&entry.version, 64))),
            streams.results.secondary("[registry]")
        );
        print_details(
            &entry.description,
            &entry.author,
            &entry.license,
            &entry.repository,
            None,
            &[],
        );
        return Ok(());
    }

    Err(Failure::new(format!(
        "package '{}' is neither installed nor in the official registry",
        safe(package_name, 128)
    ))
    .at(packages_place())
    .with_cause("the name is not a directory of the packages directory, and the registry has no entry of it")
    .with_next_step("run `azro list` for the installed packages and `azro registry` for the official ones, or install it: `azro add User/Lib`")
    .into())
}

/// Print the fields of a package, as `azro info` shows them. The entry and
/// the dependencies are those of an installed package only.
fn print_details(
    description: &str,
    author: &str,
    license: &str,
    repository: &str,
    entry: Option<&str>,
    dependencies: &[String],
) {
    println!("  description: {}", safe(description, 200));
    println!("  author:      {}", safe(author, 100));
    println!("  license:     {}", safe(license, 80));
    println!(
        "  repository:  {}",
        safe(&azro_pkg::sanitize_package_source_url(repository), 512)
    );
    if let Some(entry) = entry.filter(|entry| !entry.is_empty()) {
        println!("  entry:       {}", safe(entry, 160));
    }
    if !dependencies.is_empty() {
        println!("  dependencies:");
        for dep in dependencies {
            println!("    - {}", safe(dep, 160));
        }
    }
}

/// The source and the commit of the record of the package in `package_dir`,
/// when the record can still be read: the error of a mismatch names the two
/// digests only.
fn recorded_origin(package_dir: &Path) -> Option<(String, Option<String>)> {
    let mut text = String::new();
    fs::File::open(package_dir.join(azro_pkg::INSTALL_RECORD_FILE))
        .ok()?
        .take(azro_pkg::MAX_INSTALL_RECORD_BYTES + 1)
        .read_to_string(&mut text)
        .ok()?;
    let record = azro_pkg::InstallRecord::parse(&text).ok()?;
    Some((record.source, record.commit))
}

/// Print what the record of the installation says and whether the content of
/// the package is still the one it recorded: `verified`; a `mismatch`, with
/// the digest recorded and the digest found, which fails; a record which
/// cannot be read, which fails like a mismatch; or the absence of a record,
/// said plainly.
fn print_integrity(package_name: &str, streams: &Streams) -> Result<(), CommandFailure> {
    let shown = safe(package_name, 128);
    let reinstall = format!(
        "install the package again to record its content: `azro remove {shown}`, then `azro add <its source>`"
    );
    match azro_pkg::verify_installed(package_name) {
        Ok(verified) => {
            println!("  source:      {}", safe(&verified.source, 512));
            println!(
                "  commit:      {}",
                verified.commit.as_deref().unwrap_or("(not recorded)")
            );
            println!("  digest:      sha256:{}", verified.digest);
            println!("  integrity:   {}", streams.results.success("verified"));
            Ok(())
        }
        Err(IntegrityError::DigestMismatch {
            path,
            expected,
            found,
            ..
        }) => {
            if let Some((source, commit)) = recorded_origin(&path) {
                println!("  source:      {}", safe(&source, 512));
                println!(
                    "  commit:      {}",
                    commit.as_deref().unwrap_or("(not recorded)")
                );
            }
            println!("  digest:      sha256:{expected} (recorded)");
            println!("  digest:      sha256:{found} (found)");
            println!("  integrity:   {}", streams.results.error("mismatch"));
            Err(Failure::new(format!(
                "the content of package '{shown}' differs from its record: expected digest sha256:{expected}, found digest sha256:{found}"
            ))
            .at(path.display().to_string())
            .with_cause(
                "at least one file of the package was changed, added or removed after its installation",
            )
            .with_next_step(format!(
                "if the change is not wanted, {reinstall}; if it is, the record is written again by that installation"
            ))
            .into())
        }
        Err(IntegrityError::MissingRecord { path, .. }) => {
            println!("  integrity:   no record of the installation");
            streams.note(&format!(
                "package '{shown}' was installed before its content was recorded, or from the official registry: {} is missing, so the content cannot be verified; {reinstall}",
                safe(&path.display().to_string(), 240)
            ));
            Ok(())
        }
        Err(IntegrityError::UnreadableRecord { path, reason, .. }) => {
            println!(
                "  integrity:   {}",
                streams.results.error("no record which can be read")
            );
            // A record which cannot be read verifies nothing: like a
            // mismatch, it is a failure of the verification.
            Err(Failure::new(format!(
                "the record of the installation of package '{shown}' cannot be read at {}: {reason}",
                safe(&path.display().to_string(), 240)
            ))
            .at(path.display().to_string())
            .with_cause(
                "the record was written by an older version of azro, or it was damaged, so the content of the package cannot be verified",
            )
            .with_next_step(reinstall)
            .into())
        }
        Err(IntegrityError::UnreadableContent { path, reason, .. }) => {
            println!("  integrity:   cannot be verified");
            Err(Failure::new(format!(
                "the content of package '{shown}' cannot be read: {}",
                safe(&reason, 240)
            ))
            .at(path.display().to_string())
            .with_cause("a file of the package cannot be read, so its digest cannot be recomputed and compared to the record")
            .with_next_step(format!(
                "check the rights on the files of the package and rerun `azro info {shown}`, or {reinstall}"
            ))
            .into())
        }
        Err(IntegrityError::NotInstalled { reason, .. }) => {
            Err(package_failure(&format!("package '{shown}' is not installed: {reason}")).into())
        }
    }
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
fn cmd_new(
    name: &str,
    template: &str,
    init_git: bool,
    streams: &Streams,
) -> Result<(), CommandFailure> {
    // Validate the package name
    package(azro_pkg::validate_pkg_name(name))?;

    // Check the target directory doesn't already exist
    let target_dir = PathBuf::from(name);
    if target_dir.exists() {
        return Err(
            Failure::new(format!("directory '{}' already exists", safe(name, 128)))
                .at(current_directory())
                .with_cause(
                    "`azro new` creates a new directory and writes nothing inside an existing one",
                )
                .with_next_step(format!(
                    "choose another name, or run `azro init` inside '{}' to make it a package",
                    safe(name, 128)
                ))
                .into(),
        );
    }

    streams.note(&format!(
        "creating the new package '{}' (template: {})...",
        safe(name, 128),
        safe(template, 64)
    ));

    // Create the directory structure
    fs::create_dir_all(&target_dir).map_err(|error| cannot_write(name, error))?;

    let template_files = generate_template(name, template);

    for (path, content) in &template_files {
        let full_path = target_dir.join(path);
        if let Some(parent) = full_path.parent() {
            fs::create_dir_all(parent)
                .map_err(|error| cannot_write(&parent.display().to_string(), error))?;
        }
        fs::write(&full_path, content)
            .map_err(|error| cannot_write(&full_path.display().to_string(), error))?;
        streams.ok(path);
    }

    // Optionally initialize a git repository
    if init_git {
        let status = std::process::Command::new("git")
            .args(["init", name])
            .status();
        match status {
            Ok(status) if status.success() => streams.ok("git repository initialized"),
            Ok(status) => streams.warn(&format!(
                "git init did not succeed ({}): the package is created without a git repository",
                status
                    .code()
                    .map_or("no exit code".to_owned(), |code| format!(
                        "exit code {code}"
                    ))
            )),
            Err(error) => streams.warn(&format!(
                "cannot run git init: {}: the package is created without a git repository",
                safe(&error.to_string(), 240)
            )),
        }
    }

    println!(
        "\n{} package '{}' created successfully!",
        streams.results.success("✓"),
        streams.results.heading(&safe(name, 128))
    );
    println!("\nNext steps:");
    println!("  cd {}", safe(name, 128));
    println!(
        "  {}          # test your package",
        streams.results.accent("azro run lib.az")
    );
    println!(
        "  {}              # verify package structure",
        streams.results.accent("azro verify")
    );
    println!(
        "  {}             # guide for publishing to GitHub",
        streams.results.accent("azro publish")
    );
    println!("\nEdit lib.az to start writing your package.");

    Ok(())
}

/// A file or a directory that cannot be written.
fn cannot_write(place: &str, error: std::io::Error) -> CommandFailure {
    system_failure(
        FileRefusal::of_error(&error),
        &format!("cannot write '{place}': {error}"),
    )
    .at(place.to_owned())
    .into()
}

/// `azro init` — initialize a package in the current directory.
///
/// Creates `package.toml` and `lib.az` in the current directory.
/// The package name defaults to the current directory name.
fn cmd_init(name: Option<String>, template: &str, streams: &Streams) -> Result<(), CommandFailure> {
    let pkg_name = match name {
        Some(n) => {
            package(azro_pkg::validate_pkg_name(&n))?;
            n
        }
        None => {
            let cwd = std::env::current_dir().map_err(|error| {
                system_failure(
                    FileRefusal::of_error(&error),
                    &format!("cannot get the current directory: {error}"),
                )
            })?;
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
                return Err(Failure::new(
                    "cannot derive a package name from the name of the current directory",
                )
                .at(cwd.display().to_string())
                .with_next_step("rerun the command with `--name <name>`")
                .into());
            }
            sanitized
        }
    };

    let package_toml_path = PathBuf::from("package.toml");
    if package_toml_path.exists() {
        return Err(
            Failure::new("package.toml already exists in the current directory")
                .at("./package.toml")
                .with_cause("`azro init` does not overwrite a package")
                .with_next_step(
                    "run `azro verify` to check the package, or choose another directory",
                )
                .into(),
        );
    }

    streams.note(&format!(
        "initializing the package '{}' in the current directory...",
        safe(&pkg_name, 128)
    ));

    let template_files = generate_template(&pkg_name, template);

    for (path, content) in &template_files {
        // Skip creating lib.az if it already exists
        let full_path = PathBuf::from(path);
        if full_path.exists() {
            streams.muted(&format!("{path} (already exists, skipped)"));
            continue;
        }
        if let Some(parent) = full_path.parent() {
            fs::create_dir_all(parent)
                .map_err(|error| cannot_write(&parent.display().to_string(), error))?;
        }
        fs::write(&full_path, content).map_err(|error| cannot_write(path, error))?;
        streams.ok(path);
    }

    println!(
        "\n{} package '{}' initialized!",
        streams.results.success("✓"),
        streams.results.heading(&safe(&pkg_name, 128))
    );
    println!("\nNext steps:");
    println!(
        "  {}          # test your package",
        streams.results.accent("azro run lib.az")
    );
    println!(
        "  {}              # verify package structure",
        streams.results.accent("azro verify")
    );

    Ok(())
}

/// `azro verify` — verify the package structure in the current directory.
///
/// Checks:
///   1. `package.toml` exists and is valid
///   2. Entry file (lib.az or main.az) exists
///   3. Entry file parses without errors
///   4. All declared dependencies are installed
fn cmd_verify(streams: &Streams) -> Result<(), CommandFailure> {
    let cwd = std::env::current_dir().map_err(|error| {
        system_failure(
            FileRefusal::of_error(&error),
            &format!("cannot get the current directory: {error}"),
        )
    })?;

    streams.note(&format!(
        "verifying the package in {}",
        safe(&cwd.display().to_string(), 240)
    ));
    println!();

    let mut errors = 0;
    let mut warnings = 0;

    // 1. Check package.toml
    let pkg_toml = cwd.join("package.toml");
    let mut manifest_missing = false;
    if !pkg_toml.exists() {
        streams.bad("package.toml — MISSING");
        errors += 1;
        manifest_missing = true;
    } else {
        match azro_pkg::read_package_meta(&cwd) {
            Ok(meta) => {
                streams.ok("package.toml — valid");
                println!("    name:        {}", safe(&meta.name, 128));
                println!("    version:     {}", safe(&meta.version, 64));
                println!("    description: {}", safe(&meta.description, 200));
                println!("    entry:       {}", safe(&meta.entry, 160));
                if meta.author.is_empty() {
                    streams.attention("author field is empty");
                    warnings += 1;
                }
                if meta.license.is_empty() {
                    streams.attention("license field is empty");
                    warnings += 1;
                }
                if meta.repository.is_empty() {
                    streams.attention("repository field is empty (needed for publishing)");
                    warnings += 1;
                }

                // 2. Native-only packages may intentionally have no Azro wrapper.
                if meta.kind == azro_pkg::PackageKind::Native && meta.entry.is_empty() {
                    streams.muted("native-only package — no Azro source wrapper declared");
                } else {
                    // Resolve a regular package entry without following symlinks.
                    match azro_pkg::checked_package_entry_path(&cwd, &meta.entry) {
                        Ok(entry_path) => {
                            streams
                                .ok(&format!("entry file '{}' — exists", safe(&meta.entry, 160)));

                            // 3. Check entry file parses.
                            let src = package(azro_pkg::read_source_file_bounded(&entry_path))?;
                            match azro_parser::parse(&src) {
                                Ok(_) => streams.ok("entry file parses — OK"),
                                Err(error) => {
                                    streams.bad(&format!(
                                        "entry file parse error: {}",
                                        safe(&error.to_string(), 240)
                                    ));
                                    errors += 1;
                                }
                            }
                        }
                        Err(error) => {
                            streams.bad(&format!(
                                "entry file '{}' — invalid or unavailable: {}",
                                safe(&meta.entry, 160),
                                safe(&error, 240)
                            ));
                            errors += 1;
                        }
                    }
                }

                // 4. Check dependencies
                if meta.dependencies.is_empty() {
                    streams.muted("no dependencies");
                } else {
                    for dep in &meta.dependencies {
                        let dep_name = dep.split_whitespace().next().unwrap_or(dep);
                        if azro_pkg::is_installed(dep_name) {
                            streams
                                .ok(&format!("dependency '{}' — installed", safe(dep_name, 128)));
                        } else {
                            streams.bad(&format!(
                                "dependency '{}' — NOT installed",
                                safe(dep_name, 128)
                            ));
                            errors += 1;
                        }
                    }
                }

                // 5. Check native library (if kind != az)
                if meta.kind != azro_pkg::PackageKind::Az {
                    println!();
                    streams.muted(&format!(
                        "native extension package (kind = {})",
                        safe(meta.kind.as_str(), 32)
                    ));
                    println!("    entry symbol: {}", safe(&meta.native.entry_symbol, 255));

                    match azro_pkg::checked_native_library_path(&cwd, &meta) {
                        Ok(lib_path) => {
                            let size = std::fs::metadata(&lib_path)
                                .map(|metadata| metadata.len())
                                .unwrap_or(0);
                            streams.ok(&format!("native library — valid ({size} bytes)"));
                            println!("    path: {}", safe(&lib_path.display().to_string(), 240));
                        }
                        Err(error) => {
                            streams.bad(&format!(
                                "native library — invalid or missing: {}",
                                safe(&error, 240)
                            ));
                            println!();
                            println!(
                                "    {} run {} to build the extension after reviewing its source",
                                streams.results.secondary("hint:"),
                                streams.results.accent("azro native build")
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
                        streams.ok("native/Cargo.toml — valid");
                    } else {
                        streams.attention(
                            "native/Cargo.toml — missing or not a regular file (required for `azro native build`)",
                        );
                        warnings += 1;
                    }
                }
            }
            Err(e) => {
                streams.bad(&format!("package.toml — INVALID: {}", safe(&e, 240)));
                errors += 1;
            }
        }
    }

    // Check for README.md
    let readme = cwd.join("README.md");
    if !readme.exists() {
        streams.attention("README.md — missing (recommended)");
        warnings += 1;
    } else {
        streams.ok("README.md — exists");
    }

    println!();
    if errors > 0 {
        let next_step = if manifest_missing {
            "run `azro init` in this directory to create package.toml, then rerun `azro verify`"
        } else {
            "correct what the lines marked ✗ report, then rerun `azro verify`"
        };
        return Err(Failure::new(format!(
            "package verification failed with {errors} error(s) and {warnings} warning(s)"
        ))
        .at(cwd.display().to_string())
        .with_next_step(next_step)
        .into());
    }
    if warnings > 0 {
        streams.attention(&format!("0 errors, {warnings} warning(s)"));
    } else {
        println!(
            "{} package is valid, 0 warnings",
            streams.results.success("✓")
        );
    }
    Ok(())
}

/// `azro publish` — guide for publishing a package to GitHub (decentralized registry).
fn cmd_publish(streams: &Streams) -> Result<(), CommandFailure> {
    let cwd = std::env::current_dir().map_err(|error| {
        system_failure(
            FileRefusal::of_error(&error),
            &format!("cannot get the current directory: {error}"),
        )
    })?;

    println!("{}", streams.results.heading("azro publish guide"));
    println!();

    // Check if this is a valid package
    let pkg_toml = cwd.join("package.toml");
    if !pkg_toml.exists() {
        return Err(Failure::new(
            "cannot publish: package.toml is missing in the current directory",
        )
        .at(cwd.display().to_string())
        .with_cause("the guide needs the name and the version of the package")
        .with_next_step(
            "run `azro init` in this directory to create package.toml, then rerun `azro publish`",
        )
        .into());
    }

    let meta = package(azro_pkg::read_package_meta(&cwd))?;
    println!(
        "Package: {} {}",
        safe(&meta.name, 128),
        streams
            .results
            .secondary(&format!("v{}", safe(&meta.version, 64)))
    );
    println!();

    println!("{}", streams.results.heading("Step 1: Verify your package"));
    println!("  Run: {}", streams.results.accent("azro verify"));
    println!("  Fix any errors before publishing.");
    println!();

    println!(
        "{}",
        streams
            .results
            .heading("Step 2: Create a GitHub repository")
    );
    println!("  1. Go to https://github.com/new");
    println!(
        "  2. Repository name: {} (or any name you prefer)",
        safe(&meta.name, 128)
    );
    println!("  3. Set to Public");
    println!("  4. Do NOT initialize with README (you have one already)");
    println!();

    println!(
        "{}",
        streams.results.heading("Step 3: Push your code to GitHub")
    );
    println!("  git init");
    println!("  git add .");
    println!(
        "  git commit -m \"feat: initial release of {}\"",
        safe(&meta.name, 128)
    );
    println!("  git branch -M main");
    println!("  git remote add origin https://github.com/YOUR_USERNAME/YOUR_REPO.git");
    println!("  git push -u origin main");
    println!();

    println!("{}", streams.results.heading("Step 4: Test installation"));
    println!("  Others can now install your package with:");
    println!(
        "  {}",
        streams.results.accent("azro add YOUR_USERNAME/YOUR_REPO")
    );
    println!();
    println!("  Or, if the repo name matches your package name:");
    println!(
        "  {}",
        streams
            .results
            .accent(&format!("azro add YOUR_USERNAME/{}", safe(&meta.name, 128)))
    );
    println!();

    println!(
        "{}",
        streams
            .results
            .heading("Step 5: (Optional) Add to the official registry")
    );
    println!("  To be listed in the official registry, open a PR adding a");
    println!("  [[package]] block to registry/official.toml in the azro-lang repo.");
    println!();

    println!("{}", streams.results.heading("Publishing tips"));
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
    diagnostics: &Styles,
) -> Result<u64, String> {
    // Only Windows reads the stream: it keeps the previous library until the
    // new one is in place, and says so when that backup remains.
    let _ = diagnostics;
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
                    diagnostics.warning("warning:"),
                    backup.display(),
                    error
                );
            }
        }
    }

    Ok(copied_bytes)
}

fn cmd_native(action: NativeAction, streams: &Streams) -> Result<(), CommandFailure> {
    match action {
        NativeAction::Build { debug } => cmd_native_build(debug, streams),
        NativeAction::Load { package } => cmd_native_load(&package, streams),
        NativeAction::List => cmd_native_list(streams),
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

fn cmd_native_build(debug: bool, streams: &Streams) -> Result<(), CommandFailure> {
    let cwd = std::env::current_dir().map_err(|error| {
        system_failure(
            FileRefusal::of_error(&error),
            &format!("cannot get the current directory: {error}"),
        )
    })?;
    let native_dir = cwd.join("native");
    let native_place = native_dir.display().to_string();

    // Verify we're in a native package
    let pkg_toml = cwd.join("package.toml");
    if !pkg_toml.exists() {
        return Err(no_manifest(
            &cwd,
            "run `azro init` in this directory to create package.toml (then set `kind = \"native\"`), or run the command inside the native package",
        )
        .into());
    }
    let meta = package(azro_pkg::read_package_meta(&cwd))?;
    if meta.kind == azro_pkg::PackageKind::Az {
        return Err(Failure::new(format!(
            "package '{}' is not a native extension (kind = az)",
            safe(&meta.name, 128)
        ))
        .at(pkg_toml.display().to_string())
        .with_next_step(
            "set `kind = \"native\"` and add a [native] section in package.toml, then rerun `azro native build`",
        )
        .into());
    }

    // Reject invalid output names before prompting or executing Cargo build scripts.
    package(azro_pkg::validate_native_library_name(&meta))?;

    let package_root = cwd.canonicalize().map_err(|error| {
        system_failure(
            FileRefusal::of_error(&error),
            &format!("cannot resolve the package directory: {error}"),
        )
    })?;
    let native_metadata = std::fs::symlink_metadata(&native_dir).map_err(|_| {
        Failure::new("no real `native/` directory found in the package")
            .at(native_place.clone())
            .with_next_step("create `native/` as a Cargo crate with `crate-type = [\"cdylib\"]`, then rerun `azro native build`")
    })?;
    if native_metadata.file_type().is_symlink() || !native_metadata.file_type().is_dir() {
        return Err(Failure::new("the native build directory must be a real directory, not a symlink")
            .at(native_place)
            .with_next_step("replace the link by a real directory inside the package, then rerun `azro native build`")
            .into());
    }
    let canonical_native_dir = native_dir.canonicalize().map_err(|error| {
        system_failure(
            FileRefusal::of_error(&error),
            &format!("cannot resolve the native build directory: {error}"),
        )
    })?;
    if canonical_native_dir.parent() != Some(package_root.as_path()) {
        return Err(Failure::new(
            "the native build directory must be a direct child of the package directory",
        )
        .at(canonical_native_dir.display().to_string())
        .with_next_step(
            "move `native/` inside the package directory, then rerun `azro native build`",
        )
        .into());
    }

    let cargo_toml = canonical_native_dir.join("Cargo.toml");
    let cargo_metadata = std::fs::symlink_metadata(&cargo_toml).map_err(|_| {
        Failure::new("no `native/Cargo.toml` found")
            .at(cargo_toml.display().to_string())
            .with_cause("`native/` must be a Cargo crate with `crate-type = [\"cdylib\"]`")
            .with_next_step("create `native/Cargo.toml`, then rerun `azro native build`")
    })?;
    if cargo_metadata.file_type().is_symlink() || !cargo_metadata.file_type().is_file() {
        return Err(Failure::new("native/Cargo.toml must be a regular file, not a symlink")
            .at(cargo_toml.display().to_string())
            .with_next_step("replace the link by a regular file inside the package, then rerun `azro native build`")
            .into());
    }

    native_consent::confirm_native_build(
        &meta.name,
        &cwd,
        (!meta.repository.trim().is_empty()).then_some(meta.repository.as_str()),
        NATIVE_LOAD_ASSUME_YES.load(Ordering::Relaxed),
    )
    .map_err(|message| consent_failure(&message, "build"))?;

    let target_root = canonical_native_dir.join("target");
    let target_profile_dir = target_root.join(if debug { "debug" } else { "release" });
    for directory in [&target_root, &target_profile_dir] {
        match std::fs::symlink_metadata(directory) {
            Ok(metadata) if metadata.file_type().is_symlink() || !metadata.file_type().is_dir() => {
                return Err(Failure::new(format!(
                    "the Cargo target path must be a real directory, not a symlink: {}",
                    safe(&directory.display().to_string(), 240)
                ))
                .at(native_place)
                .with_next_step("remove the link and let Cargo create the directory, then rerun `azro native build`")
                .into());
            }
            Ok(_) => {}
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
            Err(error) => {
                return Err(system_failure(
                    FileRefusal::of_error(&error),
                    &format!(
                        "cannot inspect the Cargo target path {}: {error}",
                        directory.display()
                    ),
                )
                .at(directory.display().to_string())
                .into());
            }
        }
    }

    streams.note(&format!(
        "building the native extension '{}' (mode: {}) in {}",
        safe(&meta.name, 128),
        if debug { "debug" } else { "release" },
        safe(&canonical_native_dir.display().to_string(), 240)
    ));

    // A prior .so/.dylib/.dll in target/ is not evidence that this build
    // produced it. Remove stale profile outputs before launching Cargo.
    package(clear_stale_native_build_outputs(&target_profile_dir))?;

    let mut cmd = std::process::Command::new("cargo");
    cmd.arg("build").arg("--target-dir").arg(&target_root);
    if !debug {
        cmd.arg("--release");
    }
    cmd.current_dir(&canonical_native_dir);

    let status = cmd.status().map_err(|error| {
        Failure::new(format!("cannot start `cargo build`: {error}"))
            .at(&native_place)
            .with_cause("Cargo is not installed or cannot be started")
            .with_next_step("install Cargo, then rerun `azro native build`")
    })?;

    if !status.success() {
        return Err(Failure::new(format!(
            "cargo build failed with exit code {}",
            status
                .code()
                .map_or("-1".to_owned(), |code| code.to_string())
        ))
        .at(canonical_native_dir.display().to_string())
        .with_cause("Cargo reports the cause above, on this stream")
        .with_next_step("correct what Cargo reports, then rerun `azro native build`")
        .into());
    }

    // Always install the artifact produced by this Cargo invocation. Never
    // treat an older library already present in native/ as the new build output.
    let target_dir = target_profile_dir;
    let metadata = std::fs::symlink_metadata(&target_dir).map_err(|error| {
        system_failure(
            FileRefusal::of_error(&error),
            &format!(
                "expected the Cargo build directory {}: {error}",
                target_dir.display()
            ),
        )
    })?;
    if metadata.file_type().is_symlink() || !metadata.file_type().is_dir() {
        return Err(Failure::new(format!(
            "the Cargo build directory must be a real directory, not a symlink: {}",
            safe(&target_dir.display().to_string(), 240)
        ))
        .at(native_place)
        .with_next_step(
            "remove the link and let Cargo create the directory, then rerun `azro native build`",
        )
        .into());
    }

    let lib_path = azro_pkg::resolve_native_library_path(&package_root, &meta);
    let lib_filename = lib_path.file_name().ok_or_else(|| {
        Failure::new("the native library path has no file name")
            .at(cargo_toml.display().to_string())
    })?;
    let lib_in_target = find_built_native_library(&target_dir, lib_filename)
        .map_err(|message| native_failure(&message, &package_root))?;
    let built_bytes = install_built_native_library(
        &lib_in_target,
        &lib_path,
        &canonical_native_dir,
        &streams.diagnostics,
    )
    .map_err(|message| native_failure(&message, &package_root))?;

    println!(
        "{} built {} ({} bytes)",
        streams.results.success("✓"),
        safe(&lib_path.display().to_string(), 240),
        built_bytes
    );
    println!();
    println!("Next steps:");
    println!(
        "  {}              # verify the package + library",
        streams.results.accent("azro verify")
    );
    println!(
        "  {}        # use the native module from azro",
        streams.results.accent("azro run main.az")
    );

    Ok(())
}

/// The current directory is not a package: it has no package.toml.
fn no_manifest(cwd: &Path, next_step: &str) -> Failure {
    Failure::new("no package.toml in the current directory")
        .at(cwd.join("package.toml").display().to_string())
        .with_cause("the command works inside a package")
        .with_next_step(next_step)
}

/// The same failure, at `place`.
fn at(mut failure: CommandFailure, place: String) -> CommandFailure {
    failure.report = Box::new(failure.report.at(place));
    failure
}

/// `azro native load <package>` — manually load (register) an installed
/// native module without running a script. Useful for debugging.
fn cmd_native_load(package_name: &str, streams: &Streams) -> Result<(), CommandFailure> {
    install_native_loader_hook();
    let package_dir = package(azro_pkg::installed_package_dir(package_name))?;
    let manifest = package_dir.join("package.toml");
    let meta = package(azro_pkg::read_package_meta(&package_dir))
        .map_err(|failure| at(failure, manifest.display().to_string()))?;
    if meta.name != package_name {
        return Err(Failure::new(format!(
            "installed package name mismatch: requested '{}', manifest declares '{}'",
            safe(package_name, 128),
            safe(&meta.name, 128)
        ))
        .at(manifest.display().to_string())
        .with_next_step("correct `name` in package.toml, or install the package again")
        .into());
    }
    if meta.kind == azro_pkg::PackageKind::Az {
        return Err(Failure::new(format!(
            "package '{}' is not a native module",
            safe(package_name, 128)
        ))
        .at(manifest.display().to_string())
        .with_next_step("run `azro native list` to see the installed native packages")
        .into());
    }
    let library_path = azro_pkg::checked_native_library_path(&package_dir, &meta)
        .map_err(|message| native_failure(&message, &package_dir))?;
    native_consent::confirm_native_module_load(
        package_name,
        &library_path,
        NATIVE_LOAD_ASSUME_YES.load(Ordering::Relaxed),
    )
    .map_err(|message| consent_failure(&message, "load"))?;
    // SAFETY: the user approved loading this native library (or supplied -y).
    // This is consent UX only; the library still has host-process privileges.
    let message = unsafe { azro_pkg::load_native_module(&package_dir, &meta) }.map_err(|message| {
        Failure::new(message)
            .at(library_path.display().to_string())
            .with_next_step("run `azro verify` in the directory of the package to check the library, or install the package again with `azro add`")
    })?;
    println!("{} {message}", streams.results.success("✓"));
    Ok(())
}

/// `azro native list` — list installed packages that have a `[native]` section.
fn cmd_native_list(streams: &Streams) -> Result<(), CommandFailure> {
    let pkgs_dir = azro_pkg::packages_dir();
    if !pkgs_dir.exists() {
        println!("No packages installed.");
        return Ok(());
    }

    let mut native_pkgs = Vec::new();
    let entries = std::fs::read_dir(&pkgs_dir).map_err(|error| {
        at(
            system_failure(
                FileRefusal::of_error(&error),
                &format!("cannot read the packages directory: {error}"),
            )
            .into(),
            packages_place(),
        )
    })?;
    for entry in entries {
        let entry = entry.map_err(|error| {
            system_failure(
                FileRefusal::of_error(&error),
                &format!("cannot read an entry of the packages directory: {error}"),
            )
        })?;
        let entry_type = entry.file_type().map_err(|error| {
            system_failure(
                FileRefusal::of_error(&error),
                &format!("cannot inspect a package entry: {error}"),
            )
        })?;
        let installed_name = entry.file_name();
        if entry_type.is_symlink()
            || !entry_type.is_dir()
            || azro_pkg::validate_pkg_name(&installed_name.to_string_lossy()).is_err()
        {
            continue;
        }
        let path = entry.path();
        if let Ok(meta) = azro_pkg::read_package_meta(&path)
            && meta.kind != azro_pkg::PackageKind::Az
        {
            native_pkgs.push((
                installed_name.to_string_lossy().to_string(),
                meta.version,
                meta.kind,
            ));
        }
    }

    if native_pkgs.is_empty() {
        println!("No native packages installed.");
        println!();
        println!("To create a native package:");
        println!(
            "  {}",
            streams.results.accent("azro new my_lib --template native")
        );
        return Ok(());
    }

    println!("Installed native packages ({}):", native_pkgs.len());
    for (name, version, kind) in native_pkgs {
        println!(
            "  {} {} [{}]",
            streams.results.heading(&safe(&name, 128)),
            streams
                .results
                .secondary(&format!("v{}", safe(&version, 64))),
            safe(kind.as_str(), 32)
        );
    }
    Ok(())
}

// =========================================================================
// Syntax profile management
// =========================================================================

fn cmd_syntax(action: SyntaxAction, streams: &Streams) -> Result<(), CommandFailure> {
    match action {
        SyntaxAction::Init { template, output } => cmd_syntax_init(&template, output, streams),
        SyntaxAction::Apply { target } => cmd_syntax_apply(&target, streams),
        SyntaxAction::Validate => cmd_syntax_validate(streams),
        SyntaxAction::Info => cmd_syntax_info(streams),
    }
}

fn cmd_syntax_init(
    template: &str,
    output: Option<String>,
    streams: &Streams,
) -> Result<(), CommandFailure> {
    let filename = output.unwrap_or_else(|| "syntax.toml".into());
    let path = PathBuf::from(&filename);

    if path.exists() {
        return Err(Failure::new(format!(
            "syntax profile '{}' already exists",
            safe(&filename, 240)
        ))
        .at(path.display().to_string())
        .with_cause("`azro syntax init` does not overwrite a profile")
        .with_next_step("edit that file, or choose another name with `--output`")
        .into());
    }

    let content = match template {
        "hindi" => azro_syntax::HINDI_PROFILE_TEMPLATE,
        "python" => azro_syntax::PYTHON_PROFILE_TEMPLATE,
        "blank" | "custom" | "" => azro_syntax::BLANK_PROFILE_TEMPLATE,
        other => {
            // A template that does not exist is a usage error: the templates
            // are read in the help of the command.
            return Err(CommandFailure::usage(
                Failure::new(format!("unknown template '{}'", safe(other, 64)))
                    .with_cause("the templates are hindi, python and blank")
                    .with_next_step("run `azro syntax init --help` to read the usage"),
            ));
        }
    };

    fs::write(&path, content).map_err(|error| cannot_write(&filename, error))?;

    println!(
        "{} created {} (template: {})",
        streams.results.success("✓"),
        streams.results.heading(&safe(&filename, 240)),
        safe(template, 64)
    );
    println!();
    println!("Edit the file to customize your syntax, then run:");
    println!(
        "  {} — verify the profile is valid",
        streams.results.accent("azro syntax validate")
    );
    println!(
        "  {} — rewrite source files in the profile's preferred form",
        streams.results.accent("azro syntax apply main.az")
    );
    println!(
        "  {} — run a program (the profile is auto-discovered)",
        streams.results.accent("azro run main.az")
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

/// The syntax profile that applies to `cwd`: where it is and what it
/// rewrites. `None` when no profile is found.
fn load_table(cwd: &Path) -> Result<Option<(PathBuf, azro_syntax::SyntaxTable)>, CommandFailure> {
    let Some(path) =
        azro_syntax::discover(cwd).map_err(|message| profile_failure(&message, None))?
    else {
        return Ok(None);
    };
    let profile = azro_syntax::load_profile(&path)
        .map_err(|message| profile_failure(&message, Some(&path)))?;
    if !profile.enabled {
        return Err(Failure::new(format!(
            "syntax profile '{}' is disabled (enabled = false)",
            safe(&path.display().to_string(), 240)
        ))
        .at(path.display().to_string())
        .with_next_step("set `enabled = true` in the profile, then rerun the command")
        .into());
    }
    if let Err(errors) = azro_syntax::validate_profile(&profile) {
        return Err(invalid_profile(
            &path,
            errors.iter().map(|error| error.message.as_str()),
        ));
    }
    Ok(Some((
        path,
        azro_syntax::SyntaxTable::from_profile(&profile),
    )))
}

/// A profile that fails its validation: its errors are the cause.
fn invalid_profile<'a>(path: &Path, messages: impl IntoIterator<Item = &'a str>) -> CommandFailure {
    let messages: Vec<&str> = messages.into_iter().collect();
    let shown: Vec<String> = messages
        .iter()
        .take(3)
        .map(|message| safe(message, 200))
        .collect();
    let mut cause = shown.join("; ");
    if messages.len() > shown.len() {
        cause.push_str(&format!("; and {} more", messages.len() - shown.len()));
    }
    Failure::new(format!(
        "syntax profile is invalid: {} validation error(s)",
        messages.len()
    ))
    .at(path.display().to_string())
    .with_cause(cause)
    .with_next_step("correct the profile, then rerun `azro syntax validate`")
    .into()
}

/// One file the profile could not rewrite: its report goes to the error
/// stream and the other files are still processed.
fn refused_file(file: &Path, what: &str, error: &str, next_step: &str, streams: &Streams) {
    eprintln!(
        "{}",
        Failure::new(format!("{what}: {error}"))
            .at(file.display().to_string())
            .with_next_step(next_step)
            .render(&streams.diagnostics)
    );
}

fn cmd_syntax_apply(target: &str, streams: &Streams) -> Result<(), CommandFailure> {
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let Some((profile_path, table)) = load_table(&cwd)? else {
        return Err(no_profile(&cwd).into());
    };

    if table.is_canonical {
        return Err(Failure::new("the syntax profile is canonical: there is nothing to apply")
            .at(profile_path.display().to_string())
            .with_next_step("run `azro syntax init --template hindi` to create a profile that rewrites the keywords")
            .into());
    }

    let files: Vec<PathBuf> = if target == "*" {
        let mut collected = Vec::new();
        let entries = fs::read_dir(&cwd).map_err(|error| {
            system_failure(
                FileRefusal::of_error(&error),
                &format!("cannot read the directory '{}': {error}", cwd.display()),
            )
        })?;
        for entry in entries.flatten() {
            let path = entry.path();
            if let Some(ext) = path.extension()
                && ext == "az"
            {
                collected.push(path);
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

    streams.note(&format!(
        "applying the syntax profile '{}' to {} file(s)",
        safe(&table.profile_name, 240),
        files.len()
    ));
    println!();

    let mut total_conversions = 0usize;
    let regular = "give a regular file of Azro source, not a symbolic link or a directory";
    let readable = "check that the file is a regular file of UTF-8 text this user can read";
    let writable = "check that this user can write in the directory of the file, and that the file is a regular file";
    for file in &files {
        match fs::symlink_metadata(file) {
            Ok(metadata) if metadata.file_type().is_file() => {}
            Ok(_) => {
                refused_file(
                    file,
                    "refusing to rewrite the source",
                    "it is not a regular file",
                    regular,
                    streams,
                );
                continue;
            }
            Err(error) => {
                refused_file(
                    file,
                    "cannot inspect the source",
                    &error.to_string(),
                    readable,
                    streams,
                );
                continue;
            }
        }
        let raw = match azro_pkg::read_source_file_bounded(file) {
            Ok(source) => source,
            Err(error) => {
                refused_file(file, "cannot read the source", &error, readable, streams);
                continue;
            }
        };
        let rewritten = table.to_profile(&raw);
        if raw == rewritten {
            streams.muted(&format!(
                "{} (no changes)",
                safe(&file.display().to_string(), 240)
            ));
            continue;
        }
        let conversions = count_token_changes(&raw, &rewritten);
        total_conversions += conversions;
        match atomic_rewrite_source(file, &rewritten) {
            Ok(()) => streams.ok(&format!(
                "{} ({conversions} conversions)",
                safe(&file.display().to_string(), 240)
            )),
            Err(error) => refused_file(
                file,
                "cannot safely rewrite the source",
                &error,
                writable,
                streams,
            ),
        }
    }

    println!();
    println!(
        "{} {total_conversions} total conversion(s) across {} file(s)",
        streams.results.success("✓"),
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

fn cmd_syntax_validate(streams: &Streams) -> Result<(), CommandFailure> {
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let Some(path) =
        azro_syntax::discover(&cwd).map_err(|message| profile_failure(&message, None))?
    else {
        return Err(no_profile(&cwd).into());
    };
    let profile = azro_syntax::load_profile(&path)
        .map_err(|message| profile_failure(&message, Some(&path)))?;

    println!(
        "{}",
        streams.results.heading(&format!(
            "Syntax profile {}",
            safe(&path.display().to_string(), 240)
        ))
    );
    println!("  name:        {}", safe(&profile.name, 240));
    println!("  description: {}", safe(&profile.description, 400));
    println!("  author:      {}", safe(&profile.author, 240));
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
            println!("{} syntax profile is valid", streams.results.success("✓"));
            Ok(())
        }
        Err(errors) => {
            for error in &errors {
                eprintln!(
                    "  {} {}",
                    streams.diagnostics.error("✗"),
                    safe(&error.message, 400)
                );
            }
            Err(invalid_profile(
                &path,
                errors.iter().map(|error| error.message.as_str()),
            ))
        }
    }
}

fn cmd_syntax_info(streams: &Streams) -> Result<(), CommandFailure> {
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let table =
        azro_syntax::load_for_dir(&cwd).map_err(|message| profile_failure(&message, None))?;

    println!("{}", streams.results.heading("Azro syntax profile"));
    println!("  name:        {}", safe(&table.profile_name, 240));
    println!("  description: {}", safe(&table.profile_description, 400));
    println!("  author:      {}", safe(&table.profile_author, 240));
    println!("  canonical:   {}", table.is_canonical);
    println!("  aliases:     {}", table.alias_count());

    if table.is_canonical {
        println!();
        println!("Using canonical Azro syntax: no profile is loaded.");
        println!(
            "To create a profile, run: {}",
            streams.results.accent("azro syntax init --template hindi")
        );
        return Ok(());
    }

    let keywords = table.keyword_entries();
    if !keywords.is_empty() {
        println!();
        println!("Keyword aliases ({}):", keywords.len());
        for (canonical, preferred) in &keywords {
            println!(
                "  {} = {}",
                streams.results.secondary(&safe(canonical, 128)),
                streams.results.heading(&safe(preferred, 128))
            );
        }
    }

    let stdlib = table.stdlib_entries();
    if !stdlib.is_empty() {
        println!("Stdlib aliases ({}):", stdlib.len());
        for (canonical, preferred) in &stdlib {
            println!(
                "  {} = {}",
                streams.results.secondary(&safe(canonical, 128)),
                streams.results.heading(&safe(preferred, 128))
            );
        }
    }

    Ok(())
}

// =========================================================================
// Run — execute an Azro source file with syntax profile discovery
// =========================================================================

fn cmd_run(path: &Path, streams: &Streams) -> Result<(), CommandFailure> {
    let raw = azro_pkg::read_source_file_bounded(path)
        .map_err(|message| report::unreadable_file(report::FileRefusal::of_path(path), &message))?;

    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let table =
        azro_syntax::load_for_dir(&cwd).map_err(|message| profile_failure(&message, None))?;
    let src = if table.is_canonical {
        raw
    } else {
        streams.note(&format!(
            "applying the syntax profile '{}'",
            safe(&table.profile_name, 240)
        ));
        table.to_canonical(&raw)
    };

    // The program is parsed once, here. The error of the lexer or of the parser keeps its own
    // kind (`lex error` or `parse error`): it is not a run-time error.
    let module = azro_parser::parse(&src)
        .map_err(|error| report::syntax_error_as(PROGRAM, path, &src, &error, "run"))?;
    if azro_ast::uses_async_await(&module) {
        streams.warn("async/await is currently sequential: no concurrency runs");
    }

    let script_dir = path
        .canonicalize()
        .ok()
        .and_then(|resolved| resolved.parent().map(|parent| parent.to_path_buf()))
        .or_else(|| path.parent().map(|parent| parent.to_path_buf()));
    let handle = std::thread::Builder::new()
        .stack_size(64 * 1024 * 1024)
        .spawn(move || -> Result<(), azro_interpreter::RuntimeError> {
            azro_std::register_all();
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
        .map_err(report::cannot_spawn)?;

    match handle.join() {
        Ok(Ok(())) => Ok(()),
        Ok(Err(azro_interpreter::RuntimeError::ProcessExit { code })) => std::process::exit(code),
        Ok(Err(error)) => Err(report::runtime_error(path, &error).into()),
        Err(_) => Err(report::thread_panicked("execution thread").into()),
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

        let copied = install_built_native_library(
            &source,
            &destination,
            &native_dir,
            &azro_cli::term::Styles::stderr(azro_cli::term::ColorChoice::Never),
        )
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

        let never = azro_cli::term::Styles::stderr(azro_cli::term::ColorChoice::Never);
        assert!(install_built_native_library(&source, &destination, &native_dir, &never).is_err());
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
