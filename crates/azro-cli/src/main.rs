// azro lang CLI
mod native_consent;

use clap::{Parser, Subcommand};
use colored::Colorize;
use std::path::{Path, PathBuf};

use azro_interpreter::{Interpreter, Value};
use std::sync::atomic::{AtomicBool, Ordering};

static NATIVE_LOAD_ASSUME_YES: AtomicBool = AtomicBool::new(false);

#[derive(Parser)]
#[command(
    name = "azroc",
    version = env!("AZRO_BUILD_VERSION"),
    author = "Abed Rafik",
    about = "azro language toolchain"
)]
struct Cli {
    /// Skip native-module confirmation prompts; security warnings remain visible.
    #[arg(short = 'y', long = "yes", global = true)]
    yes: bool,
    #[command(subcommand)]
    command: Option<Command>,
}

#[derive(Subcommand)]
enum Command {
    Run { file: PathBuf },
    Repl,
    Check { file: PathBuf },
    Lex { file: PathBuf },
    Ast { file: PathBuf },
    Info,
}

fn main() {
    register_std();
    install_native_loader_hook();
    let cli = Cli::parse();
    NATIVE_LOAD_ASSUME_YES.store(cli.yes, Ordering::Relaxed);
    let result = match cli.command {
        None | Some(Command::Repl) => cmd_repl(),
        Some(Command::Run { file }) => cmd_run(&file),
        Some(Command::Check { file }) => cmd_check(&file),
        Some(Command::Lex { file }) => cmd_lex(&file),
        Some(Command::Ast { file }) => cmd_ast(&file),
        Some(Command::Info) => cmd_info(),
    };
    if let Err(error) = result {
        let safe_error = azro_pkg::sanitize_terminal_text(&error, 4096);
        eprintln!("{} {}", "error:".red().bold(), safe_error);
        std::process::exit(1);
    }
}

fn register_std() {
    azro_std::register_all();
}

/// Install the native-module loader hook so `import <native_pkg>` works
/// for packages installed under `~/.azro/packages/<name>/` with a
/// `[native]` section.
///
/// The interpreter cannot depend on `azro-pkg` directly (cyclic dep), so
/// we register a function pointer here that bridges the two crates.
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
        // SAFETY: the user approved loading this native library (or supplied -y).
        // This is consent UX only; the library still has host-process privileges.
        unsafe { azro_pkg::load_native_module(&pkg_dir, &meta) }
    }
    azro_interpreter::set_native_loader_hook(hook);
}

/// Read a source file and apply syntax profile translation (if any profile
/// is discovered in the current working directory).
fn read_source_with_profile(path: &Path) -> Result<String, String> {
    let raw = azro_pkg::read_source_file_bounded(path)?;
    // Discover syntax profile in the current working directory.
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    match azro_syntax::load_for_dir(&cwd) {
        Ok(table) => {
            if table.is_canonical {
                Ok(raw)
            } else {
                eprintln!(
                    "{} applying syntax profile '{}'",
                    "→".cyan(),
                    table.profile_name
                );
                Ok(table.to_canonical(&raw))
            }
        }
        Err(e) => Err(format!("syntax profile error: {e}")),
    }
}

fn cmd_run(path: &Path) -> Result<(), String> {
    let src = read_source_with_profile(path)?;
    if let Ok(module) = azro_parser::parse(&src) {
        if azro_ast::uses_async_await(&module) {
            eprintln!(
                "{} async/await is currently sequential — no concurrency.",
                "warning:".yellow().bold()
            );
        }
    }
    // Get the script's directory for local import resolution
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

fn cmd_check(path: &Path) -> Result<(), String> {
    let src = read_source_with_profile(path)?;
    match azro_parser::parse(&src) {
        Ok(_) => {
            println!("{} {}", "OK".green().bold(), path.display());
            Ok(())
        }
        Err(e) => Err(format!("{e}")),
    }
}

fn cmd_lex(path: &Path) -> Result<(), String> {
    let src = read_source_with_profile(path)?;
    for tok in azro_lexer::lex(&src).map_err(|e| format!("{e}"))? {
        println!("{:>5}..{:<5}  {:?}", tok.span.start, tok.span.end, tok.kind);
    }
    Ok(())
}

fn cmd_ast(path: &Path) -> Result<(), String> {
    let src = read_source_with_profile(path)?;
    match azro_parser::parse(&src) {
        Ok(m) => {
            println!("{:#?}", m);
            Ok(())
        }
        Err(e) => Err(format!("{e}")),
    }
}

fn cmd_info() -> Result<(), String> {
    println!(
        "{}",
        format!("azro lang v{}", env!("AZRO_BUILD_VERSION"))
            .cyan()
            .bold()
    );
    println!("────────────────────────────────");
    println!("License:    Apache-2.0 / CC BY 4.0");
    println!("Author:     Abed Rafik");
    println!("Repository: https://github.com/AbedRafik/azro-lang");
    println!("────────────────────────────────");
    println!("Standard library (21 modules):");
    println!("  math, string, list, dict, io, time");
    println!("  random, json, os, api, keyboard, mouse, crypto, fs, regex, terminal, process, env, set, base64, uuid");
    println!("────────────────────────────────");
    println!("Toolchain:");
    println!("  azroc run/check/lex/ast/repl/info");
    println!("  azro  add/remove/update/upgrade/list/search/info/syntax/run");
    println!("────────────────────────────────");
    println!("Package install (decentralized):");
    println!("  azro add User/Lib    install from GitHub (User/Lib shorthand)");
    println!("  azro add name        install from official registry");
    println!("  azro add git:<url>   install from a raw Git URL");
    println!("────────────────────────────────");
    println!("Package development:");
    println!("  azro new <name>      create a new package from template");
    println!("  azro init            initialize a package in the current directory");
    println!("  azro verify          verify package structure");
    println!("  azro publish         guide for publishing to GitHub");
    println!("────────────────────────────────");
    println!("Syntax profiles:");
    println!(
        "  azro syntax init    create a syntax.toml (templates: arabic, hindi, python, blank)"
    );
    println!("  azro syntax apply   rewrite source files in the profile's preferred form");
    println!("  azro syntax validate  validate the current syntax.toml");
    println!("  azro syntax info    display loaded syntax information");
    Ok(())
}

fn cmd_repl() -> Result<(), String> {
    println!(
        "{}",
        format!("azro {} — REPL", env!("AZRO_BUILD_VERSION"))
            .cyan()
            .bold()
    );
    println!("{}", "Type 'exit' or Ctrl-D to quit.".dimmed());
    println!();
    let mut rl = rustyline::DefaultEditor::new().map_err(|e| e.to_string())?;
    let mut interp = Interpreter::new();
    let mut buf = String::new();
    loop {
        let prompt = if buf.is_empty() {
            ">>> ".green().bold().to_string()
        } else {
            "... ".yellow().bold().to_string()
        };
        let line = match rl.readline(&prompt) {
            Ok(l) => l,
            Err(rustyline::error::ReadlineError::Eof) => {
                println!();
                break;
            }
            Err(rustyline::error::ReadlineError::Interrupted) => {
                buf.clear();
                continue;
            }
            Err(e) => return Err(e.to_string()),
        };
        if line.trim() == "exit" || line.trim() == "quit" {
            break;
        }
        let _ = rl.add_history_entry(&line);
        buf.push_str(&line);
        buf.push('\n');
        if line.trim_end().ends_with(':') {
            continue;
        }
        let src = buf.clone();
        buf.clear();
        match azro_parser::parse(&src) {
            Err(e) => eprintln!("{} {e}", "parse error:".red().bold()),
            Ok(m) => match interp.exec_module(&m) {
                Ok(()) => {
                    if let Some(s) = m.stmts.last() {
                        if let azro_ast::StmtKind::Expr(e) = &s.node {
                            match interp.eval_expr(e, &interp.globals.clone()) {
                                Ok(v) if !matches!(v, azro_interpreter::Value::None) => {
                                    println!("{}", format!("{v}").blue())
                                }
                                _ => {}
                            }
                        }
                    }
                }
                Err(azro_interpreter::RuntimeError::ProcessExit { code }) => {
                    std::process::exit(code)
                }
                Err(e) => eprintln!("{} {e}", "runtime error:".red().bold()),
            },
        }
    }
    println!("{}", "Goodbye!".dimmed());
    Ok(())
}
