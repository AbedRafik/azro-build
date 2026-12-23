// azro lang CLI
mod native_consent;

use clap::{Parser, Subcommand};
use colored::Colorize;
use std::io::IsTerminal;
use std::path::{Path, PathBuf};

use azro_interpreter::{Interpreter, Value};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, Receiver, Sender};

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
    Verify { file: PathBuf },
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
        Some(Command::Verify { file }) => cmd_verify(&file),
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

/// Parses a file for `run`, `check` and `verify`, and reports the error
/// E-VFY-DIRECTIVE (decision D0023): a `requires` or `ensures` clause of a
/// file that carries no `@verify` directive. The directive is what applies
/// the verification to the entire file, so the clause requires it. `lex` and
/// `ast` do not come here: they show such a file.
fn parse_for_verification(src: &str, path: &Path) -> Result<azro_ast::Module, String> {
    let module = azro_parser::parse(src).map_err(|error| error.to_string())?;
    let Some(azro_ast::VerificationCause::Contract {
        fn_name,
        clause,
        clause_span,
        ..
    }) = module.clause_without_directive()
    else {
        return Ok(module);
    };
    let (article, clause) = match clause {
        azro_ast::ContractKind::Requires => ("a", "requires"),
        azro_ast::ContractKind::Ensures => ("an", "ensures"),
        // The query reports a `requires` or an `ensures` clause only.
        azro_ast::ContractKind::UnsafeContract => ("an", "unsafe contract"),
    };
    Err(format!(
        "{}:{}: E-VFY-DIRECTIVE: the function `{}` carries {} `{}` clause and the file carries no `@verify` directive: a contract clause requires the directive `@verify`, written as the first node of the file",
        path.display(),
        position(src, clause_span.start),
        fn_name,
        article,
        clause
    ))
}

/// The position of the byte `offset` of a source text, as the diagnostics of
/// the verification print it: `line:column`, both numbered from 1, the column
/// counted in characters.
fn position(src: &str, offset: usize) -> String {
    let offset = offset.min(src.len());
    let before = &src[..offset];
    let line = before.matches('\n').count() + 1;
    let column = before.chars().rev().take_while(|c| *c != '\n').count() + 1;
    format!("{line}:{column}")
}

/// Whether the verification refuses a verified file (decisions D0022 and
/// D0026): a required obligation is not PROVEN, or the translation reports a
/// construct outside the verified fragment. A translation diagnostic refuses
/// the file by itself, even when every translated obligation is PROVEN.
/// `run`, `check` and `verify` agree on this answer.
fn refused(report: &azro_verify_pipeline::FileReport) -> bool {
    report.is_verified() && (!report.artifact_permitted || !report.diagnostics.is_empty())
}

/// The error of `run` and `check` on a verified file that the verification
/// refuses. `consequence` ends the message: what the command refuses. The
/// report of the pipeline is printed before it.
fn refusal(path: &Path, report: &azro_verify_pipeline::FileReport, consequence: &str) -> String {
    let reason = if report.diagnostics.is_empty() {
        "a required obligation is not proved"
    } else {
        "a required obligation is not proved or the translation reports a construct outside the verified fragment"
    };
    format!(
        "{}: a verified file that the verification refuses ({}); {}",
        path.display(),
        reason,
        consequence
    )
}

fn cmd_run(path: &Path) -> Result<(), String> {
    let src = read_source_with_profile(path)?;
    // The program is parsed once, here. The error of the lexer or of the parser keeps its own
    // kind (`lex error` or `parse error`), as with `azroc check`: it is not a run-time error.
    let module = parse_for_verification(&src, path)?;
    // A verified file is verified before it runs (decision D0022): `run` and
    // `check` agree on it. An ordinary file receives no obligation and runs as
    // before. The report goes to the error stream: the output stream is the
    // program's.
    let report = verify_parsed(&module, &src);
    if refused(&report) {
        for line in report.describe() {
            eprintln!("{line}");
        }
        return Err(refusal(path, &report, "the file is not executed"));
    }
    if azro_ast::uses_async_await(&module) {
        eprintln!(
            "{} async/await is currently sequential — no concurrency.",
            "warning:".yellow().bold()
        );
    }
    // Get the script's directory for local import resolution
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

/// The verification pipeline on one parsed file, under the single Full edition. The
/// source is the text the module was parsed from: the spans of the AST are
/// byte offsets in it.
fn verify_parsed(module: &azro_ast::Module, src: &str) -> azro_verify_pipeline::FileReport {
    let edition = azro_analysis::Edition::open_default();
    azro_verify_pipeline::verify_module(module, &edition, src)
}

fn cmd_check(path: &Path) -> Result<(), String> {
    let src = read_source_with_profile(path)?;
    let module = parse_for_verification(&src, path)?;
    // An ordinary file is untouched. A verified file must permit an artifact:
    // an obligation that fails or stays unknown, or a translation diagnostic
    // (decision D0026), fails its check, as it refuses its execution by `run`.
    let report = verify_parsed(&module, &src);
    if refused(&report) {
        for line in report.describe() {
            println!("{line}");
        }
        return Err(refusal(path, &report, "no artifact is permitted"));
    }
    println!("{} {}", "OK".green().bold(), path.display());
    Ok(())
}

/// `azroc verify <file>`: the verdict of a file. An ordinary file carries no
/// obligation (exit 0). A verified file prints one line per translation
/// diagnostic and per finding, then `PASS` (exit 0) or `FAIL` (exit 1). A file
/// that carries a contract clause without the directive is the error
/// E-VFY-DIRECTIVE (exit 1).
fn cmd_verify(path: &Path) -> Result<(), String> {
    let src = read_source_with_profile(path)?;
    let module = parse_for_verification(&src, path)?;
    let report = verify_parsed(&module, &src);
    if !report.is_verified() {
        println!(
            "{} {} carries no verification obligation",
            "OK".green().bold(),
            path.display()
        );
        return Ok(());
    }
    for line in report.describe() {
        println!("{line}");
    }
    if !refused(&report) {
        println!("{}", "PASS".green().bold());
        return Ok(());
    }
    println!("{}", "FAIL".red().bold());
    std::process::exit(1);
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
    println!(
        "  random, json, os, api, keyboard, mouse, crypto, fs, regex, terminal, process, env, set, base64, uuid"
    );
    println!("────────────────────────────────");
    println!("Toolchain:");
    println!("  azroc run/check/verify/lex/ast/repl/info");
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

/// Stack of the thread that evaluates REPL input, in bytes. The interpreter
/// allows 1000 nested calls and needs far more stack than the main thread
/// has; with less, deep recursion aborts the process instead of reporting the
/// language's recursion error.
const REPL_STACK_SIZE: usize = 256 * 1024 * 1024;

/// What the interpreter thread reports for one REPL input.
enum ReplReply {
    /// The input ran. `Some` holds the value of a trailing expression, ready
    /// to print; `None` means there is nothing to print.
    Evaluated(Option<String>),
    /// The input does not parse.
    ParseError(String),
    /// The input failed at run time.
    RuntimeError(String),
    /// The program asked to exit the process with this code.
    Exit(i32),
}

/// Own the interpreter and evaluate every input received on `requests`,
/// reporting each outcome on `replies`. The interpreter is created here and
/// never leaves: its scopes use `Rc`, which cannot move between threads, and
/// this thread's stack is large enough for the interpreter's recursion limit.
fn repl_interpreter_thread(requests: Receiver<String>, replies: Sender<ReplReply>) {
    azro_std::register_all();
    let mut interp = Interpreter::new();
    while let Ok(src) = requests.recv() {
        let reply = match azro_parser::parse(&src) {
            Err(e) => ReplReply::ParseError(e.to_string()),
            Ok(mut module) => match eval_repl_input(&mut interp, &mut module) {
                Ok(value) => ReplReply::Evaluated(value),
                Err(azro_interpreter::RuntimeError::ProcessExit { code }) => ReplReply::Exit(code),
                Err(e) => ReplReply::RuntimeError(e.to_string()),
            },
        };
        if replies.send(reply).is_err() {
            break;
        }
    }
}

/// Run one parsed REPL input exactly once. Every statement but a trailing
/// expression goes through the module executor. A trailing expression is
/// taken out of the module and evaluated by the expression evaluator, which
/// returns its value, so it is not run once as a statement and a second time
/// for its value.
fn eval_repl_input(
    interp: &mut Interpreter,
    module: &mut azro_ast::Module,
) -> Result<Option<String>, azro_interpreter::RuntimeError> {
    let trailing = match module.stmts.pop() {
        Some(azro_ast::Stmt {
            node: azro_ast::StmtKind::Expr(expr),
            ..
        }) => Some(expr),
        Some(stmt) => {
            module.stmts.push(stmt);
            None
        }
        None => None,
    };
    interp.exec_module(module)?;
    let value = match trailing {
        Some(expr) => interp.eval_expr(&expr, &interp.globals.clone())?,
        None => return Ok(None),
    };
    Ok(match value {
        Value::None => None,
        value => Some(value.to_string()),
    })
}

/// The prompt of a session: empty when the input is not a terminal. A REPL
/// that reads a pipe prints neither a prompt nor the echo of its input: its
/// output is the values of its inputs and nothing else. Without this rule the
/// output of a piped session depended on `TERM` (rustyline prints the prompt
/// when the terminal is `dumb` and nothing when it is unset), and a test of
/// the output could pass or fail on the environment of the run.
fn repl_prompt(buf: &str, interactive: bool) -> String {
    if !interactive {
        return String::new();
    }
    if buf.is_empty() {
        ">>> ".green().bold().to_string()
    } else {
        "... ".yellow().bold().to_string()
    }
}

/// One line of input: from the line editor of a terminal, or from the input
/// stream of a pipe. `Ok(None)` is the end of the input.
fn repl_read_line(
    rl: &mut rustyline::DefaultEditor,
    prompt: &str,
    interactive: bool,
) -> Result<Option<String>, String> {
    if !interactive {
        let mut line = String::new();
        let read = std::io::stdin()
            .read_line(&mut line)
            .map_err(|error| format!("read the input: {error}"))?;
        if read == 0 {
            return Ok(None);
        }
        return Ok(Some(line.trim_end_matches(['\n', '\r']).to_owned()));
    }
    match rl.readline(prompt) {
        Ok(line) => Ok(Some(line)),
        Err(rustyline::error::ReadlineError::Eof) => {
            println!();
            Ok(None)
        }
        Err(rustyline::error::ReadlineError::Interrupted) => Ok(Some(String::new())),
        Err(error) => Err(error.to_string()),
    }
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
    let interactive = std::io::stdin().is_terminal();
    let mut rl = rustyline::DefaultEditor::new().map_err(|e| e.to_string())?;
    // This thread keeps the line editor. The interpreter lives on a thread
    // with a large stack and receives each input over a channel.
    let (request_tx, request_rx) = mpsc::channel::<String>();
    let (reply_tx, reply_rx) = mpsc::channel::<ReplReply>();
    std::thread::Builder::new()
        .stack_size(REPL_STACK_SIZE)
        .spawn(move || repl_interpreter_thread(request_rx, reply_tx))
        .map_err(|e| format!("spawn: {e}"))?;
    let mut buf = String::new();
    loop {
        let prompt = repl_prompt(&buf, interactive);
        let line = match repl_read_line(&mut rl, &prompt, interactive)? {
            Some(line) => line,
            None => break,
        };
        if line.trim() == "exit" || line.trim() == "quit" {
            break;
        }
        if line.trim_end().ends_with(':') {
            if interactive {
                let _ = rl.add_history_entry(&line);
            }
            buf.push_str(&line);
            buf.push('\n');
            continue;
        }
        if interactive {
            let _ = rl.add_history_entry(&line);
        }
        buf.push_str(&line);
        buf.push('\n');
        let src = buf.clone();
        buf.clear();
        request_tx
            .send(src)
            .map_err(|_| "REPL interpreter thread panicked".to_string())?;
        match reply_rx.recv() {
            Ok(ReplReply::Evaluated(Some(value))) => println!("{}", value.blue()),
            Ok(ReplReply::Evaluated(None)) => {}
            Ok(ReplReply::ParseError(e)) => eprintln!("{} {e}", "error:".red().bold()),
            Ok(ReplReply::RuntimeError(e)) => eprintln!("{} {e}", "runtime error:".red().bold()),
            Ok(ReplReply::Exit(code)) => std::process::exit(code),
            Err(_) => return Err("REPL interpreter thread panicked".to_string()),
        }
    }
    println!("{}", "Goodbye!".dimmed());
    Ok(())
}
