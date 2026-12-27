// azro lang CLI
mod native_consent;

use azro_cli::{report, term};
use clap::{CommandFactory, FromArgMatches, Parser, Subcommand};
use std::io::{IsTerminal, Write};
use std::path::{Path, PathBuf};

use azro_interpreter::{Interpreter, Value};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, Receiver, Sender};

use azro_diagnostics::AzroError;
use report::Failure;
use term::ColorChoice;

static NATIVE_LOAD_ASSUME_YES: AtomicBool = AtomicBool::new(false);

/// The two streams of the program, each with its own decision of color: the
/// output stream carries the results, the error stream the diagnostics and
/// the notices. Their decisions are taken once, here.
#[derive(Clone, Copy)]
struct Streams {
    results: term::Styles,
    diagnostics: term::Styles,
}

impl Streams {
    fn new(choice: ColorChoice) -> Self {
        Self {
            results: term::Styles::stdout(choice),
            diagnostics: term::Styles::stderr(choice),
        }
    }
}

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
    /// Color the output: auto (on a terminal only), always or never
    #[arg(
        long = "color",
        value_name = "WHEN",
        global = true,
        default_value = "auto"
    )]
    color: ColorChoice,
    #[command(subcommand)]
    command: Option<Command>,
}

#[derive(Subcommand)]
enum Command {
    /// Run a script file; a verified file is verified before it runs
    Run { file: PathBuf },
    /// Compile a script file to a native executable (LLVM 23.1)
    Build {
        file: PathBuf,
        /// Where to write the executable; by default next to the source
        #[arg(short, long)]
        output: Option<PathBuf>,
    },
    /// Read a program line by line, from a pipe when the input is not a terminal
    Repl,
    /// Parse and verify a script file without running it
    Check { file: PathBuf },
    /// Print the verdict of the verification of a file
    Verify { file: PathBuf },
    /// Print the tokens of a script file
    Lex { file: PathBuf },
    /// Print the syntax tree of a script file
    Ast { file: PathBuf },
    /// Print the version, the license and the standard library
    Info,
}

fn main() {
    register_std();
    install_native_loader_hook();
    let cli = parse_cli();
    NATIVE_LOAD_ASSUME_YES.store(cli.yes, Ordering::Relaxed);
    let streams = Streams::new(cli.color);
    let result = match cli.command {
        None | Some(Command::Repl) => cmd_repl(&streams),
        Some(Command::Run { file }) => cmd_run(&file, &streams),
        Some(Command::Build { file, output }) => cmd_build(&file, output.as_deref(), &streams),
        Some(Command::Check { file }) => cmd_check(&file, &streams),
        Some(Command::Verify { file }) => cmd_verify(&file, &streams),
        Some(Command::Lex { file }) => cmd_lex(&file, &streams),
        Some(Command::Ast { file }) => cmd_ast(&file, &streams),
        Some(Command::Info) => {
            cmd_info(&streams);
            Ok(())
        }
    };
    if let Err(failure) = result {
        eprintln!("{}", failure.render(&streams.diagnostics));
        std::process::exit(report::EXIT_FAILURE);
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
            &report::clap_error(&text, &term::Styles::stderr(color)),
            &mut std::io::stderr(),
        )
    } else {
        write(
            &report::clap_help(&text, &term::Styles::stdout(color)),
            &mut std::io::stdout(),
        )
    };
    // A closed pipe is not an error of the program: the code is that of the
    // answer of clap. The help and the version succeed, a usage error does
    // not.
    let _ = written;
    std::process::exit(if error.use_stderr() {
        report::EXIT_USAGE
    } else {
        report::EXIT_SUCCESS
    })
}

/// Write one rendered text on one stream, then flush the stream.
fn write(text: &str, stream: &mut dyn Write) -> std::io::Result<()> {
    stream.write_all(text.as_bytes())?;
    stream.flush()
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
fn read_source_with_profile(path: &Path, streams: &Streams) -> Result<String, Failure> {
    let raw = azro_pkg::read_source_file_bounded(path)
        .map_err(|message| report::unreadable_file(report::FileRefusal::of_path(path), &message))?;
    // Discover syntax profile in the current working directory.
    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    match azro_syntax::load_for_dir(&cwd) {
        Ok(table) => {
            if table.is_canonical {
                Ok(raw)
            } else {
                eprintln!(
                    "{} applying syntax profile '{}'",
                    streams.diagnostics.accent("note:"),
                    azro_pkg::sanitize_terminal_text(&table.profile_name, 240)
                );
                Ok(table.to_canonical(&raw))
            }
        }
        Err(message) => Err(report::profile_error(&message)),
    }
}

/// Parses a file for `run`, `check` and `verify`, and reports the error
/// E-VFY-DIRECTIVE (decision D0023): a `requires` or `ensures` clause of a
/// file that carries no `@verify` directive. The directive is what applies
/// the verification to the entire file, so the clause requires it. `lex` and
/// `ast` do not come here: they show such a file.
fn parse_for_verification(
    src: &str,
    path: &Path,
    command: &str,
) -> Result<azro_ast::Module, Failure> {
    let module = azro_parser::parse(src)
        .map_err(|error| report::syntax_error(path, src, &error, command))?;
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
    Err(report::clause_without_directive(
        path,
        src,
        azro_diagnostics::offset_to_location(src, clause_span.start),
        clause.chars().count(),
        article,
        clause,
        &fn_name,
    ))
}

/// Why the verification refuses a verified file: a required obligation is
/// not PROVEN, or the translation reports a construct outside the verified
/// fragment. A translation diagnostic refuses the file by itself, even
/// when every translated obligation is PROVEN.
fn reason(report: &azro_verify_pipeline::FileReport) -> &'static str {
    if report.diagnostics.is_empty() {
        "a required obligation is not proved"
    } else {
        "a required obligation is not proved or the translation reports a construct outside the verified fragment"
    }
}

/// Whether the verification refuses a verified file (decisions D0022 and
/// D0026). `run`, `check` and `verify` agree on this answer.
fn refused(report: &azro_verify_pipeline::FileReport) -> bool {
    report.is_verified() && (!report.artifact_permitted || !report.diagnostics.is_empty())
}

/// The error of `run` and `check` on a verified file that the verification
/// refuses. `consequence` ends the message: what the command refuses. The
/// report of the pipeline is printed before it.
fn refusal(path: &Path, report: &azro_verify_pipeline::FileReport, consequence: &str) -> Failure {
    report::verification_refused(path, reason(report), consequence)
}

/// The lines of the report of the verification, on the output stream
/// (`check`, `verify`) or on the error stream (`run`): the output stream is
/// the program's.
fn print_report(report: &azro_verify_pipeline::FileReport, on_stdout: bool) {
    for line in report.describe() {
        let line = azro_pkg::sanitize_terminal_text(&line, 4096);
        if on_stdout {
            println!("{line}");
        } else {
            eprintln!("{line}");
        }
    }
}

fn cmd_run(path: &Path, streams: &Streams) -> Result<(), Failure> {
    let src = read_source_with_profile(path, streams)?;
    // The program is parsed once, here. The error of the lexer or of the parser keeps its own
    // kind (`lex error` or `parse error`), as with `azroc check`: it is not a run-time error.
    let module = parse_for_verification(&src, path, "run")?;
    // A verified file is verified before it runs (decision D0022): `run` and
    // `check` agree on it. An ordinary file receives no obligation and runs as
    // before. The report goes to the error stream: the output stream is the
    // program's.
    let report = verify_parsed(&module, &src);
    if refused(&report) {
        print_report(&report, false);
        return Err(refusal(path, &report, "the file is not executed"));
    }
    // The native entry (card AZ-0137), when `azroc` is built with LLVM: an
    // ordinary file is compiled and runs natively. A file outside the subset
    // is refused with its construct; the interpreter is never the fallback.
    #[cfg(feature = "llvm23-1")]
    if !report.is_verified() {
        return match azro_cli::native::run(path, &src, &module) {
            Ok(code) => std::process::exit(code),
            Err(failure) => Err(failure),
        };
    }
    if azro_ast::uses_async_await(&module) {
        eprintln!(
            "{} async/await is currently sequential — no concurrency.",
            streams.diagnostics.warning("warning:")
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
        .map_err(report::cannot_spawn)?;

    match handle.join() {
        Ok(Ok(())) => Ok(()),
        Ok(Err(azro_interpreter::RuntimeError::ProcessExit { code })) => std::process::exit(code),
        Ok(Err(error)) => Err(report::runtime_error(path, &error)),
        Err(_) => Err(report::thread_panicked("execution thread")),
    }
}

fn cmd_build(path: &Path, output: Option<&Path>, streams: &Streams) -> Result<(), Failure> {
    let src = read_source_with_profile(path, streams)?;
    let output = azro_cli::native::build(path, &src, output)?;
    println!("{} {}", streams.results.success("built"), output.display());
    Ok(())
}

/// The verification pipeline on one parsed file, under the single Full edition. The
/// source is the text the module was parsed from: the spans of the AST are
/// byte offsets in it.
fn verify_parsed(module: &azro_ast::Module, src: &str) -> azro_verify_pipeline::FileReport {
    let edition = azro_analysis::Edition::open_default();
    azro_verify_pipeline::verify_module(module, &edition, src)
}

fn cmd_check(path: &Path, streams: &Streams) -> Result<(), Failure> {
    let src = read_source_with_profile(path, streams)?;
    let module = parse_for_verification(&src, path, "check")?;
    // An ordinary file is untouched. A verified file must permit an artifact:
    // an obligation that fails or stays unknown, or a translation diagnostic
    // (decision D0026), fails its check, as it refuses its execution by `run`.
    let report = verify_parsed(&module, &src);
    if refused(&report) {
        print_report(&report, true);
        return Err(refusal(path, &report, "no artifact is permitted"));
    }
    println!("{} {}", streams.results.success("OK"), path.display());
    Ok(())
}

/// `azroc verify <file>`: the verdict of a file. An ordinary file carries no
/// obligation (exit 0). A verified file prints one line per translation
/// diagnostic and per finding, then `PASS` (exit 0) or `FAIL` (exit 1). A file
/// that carries a contract clause without the directive is the error
/// E-VFY-DIRECTIVE (exit 1).
fn cmd_verify(path: &Path, streams: &Streams) -> Result<(), Failure> {
    let src = read_source_with_profile(path, streams)?;
    let module = parse_for_verification(&src, path, "verify")?;
    let report = verify_parsed(&module, &src);
    if !report.is_verified() {
        println!(
            "{} {} carries no verification obligation",
            streams.results.success("OK"),
            path.display()
        );
        return Ok(());
    }
    print_report(&report, true);
    if !refused(&report) {
        println!("{}", streams.results.success("PASS"));
        return Ok(());
    }
    println!("{}", streams.results.error("FAIL"));
    std::process::exit(report::EXIT_FAILURE);
}

fn cmd_lex(path: &Path, streams: &Streams) -> Result<(), Failure> {
    let src = read_source_with_profile(path, streams)?;
    let tokens = azro_lexer::lex(&src)
        .map_err(|error| report::syntax_error(path, &src, &AzroError::Lex(error), "lex"))?;
    for tok in tokens {
        println!("{:>5}..{:<5}  {:?}", tok.span.start, tok.span.end, tok.kind);
    }
    Ok(())
}

fn cmd_ast(path: &Path, streams: &Streams) -> Result<(), Failure> {
    let src = read_source_with_profile(path, streams)?;
    let module = azro_parser::parse(&src)
        .map_err(|error| report::syntax_error(path, &src, &error, "ast"))?;
    println!("{module:#?}");
    Ok(())
}

/// `azroc info`: what the commands of clap do not say. The commands are
/// those of clap: `azroc --help` lists them, `azro --help` those of the
/// package manager; they are not listed again here, where the list would go
/// stale. The modules of the standard library are listed nowhere else.
fn cmd_info(streams: &Streams) {
    println!(
        "{}",
        streams
            .results
            .heading(&format!("azro lang v{}", env!("AZRO_BUILD_VERSION")))
    );
    println!();
    println!("License      Apache-2.0 / CC BY 4.0");
    println!("Author       Abed Rafik");
    println!("Repository   https://github.com/AbedRafik/azro-lang");
    println!();
    println!("{}", streams.results.heading("Standard library"));
    println!(
        "21 modules: math, string, list, dict, io, time, random, json, os, api, keyboard, mouse, crypto, fs, regex, terminal, process, env, set, base64, uuid"
    );
    println!();
    println!("{}", streams.results.heading("Commands"));
    println!(
        "Run `azroc --help` for the commands of the toolchain and `azro --help` for those of the package manager."
    );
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
    ParseError(AzroError),
    /// The input failed at run time.
    RuntimeError(azro_interpreter::RuntimeError),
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
            Err(e) => ReplReply::ParseError(e),
            Ok(mut module) => match eval_repl_input(&mut interp, &mut module) {
                Ok(value) => ReplReply::Evaluated(value),
                Err(azro_interpreter::RuntimeError::ProcessExit { code }) => ReplReply::Exit(code),
                Err(e) => ReplReply::RuntimeError(e),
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
/// when the terminal is `dumb` and nothing when it is unset), and a test of the
/// output could pass or fail on the environment of the run.
///
/// The line editor writes the prompt on the output stream, and nothing can
/// tell it otherwise: the prompt takes the decision of color of that stream.
fn repl_prompt(buffer: &str, interactive: bool, results: &term::Styles) -> String {
    if !interactive {
        return String::new();
    }
    if buffer.is_empty() {
        results.heading(">>> ")
    } else {
        results.secondary("... ")
    }
}

/// One line of input: from the line editor of a terminal, or from the input
/// stream of a pipe. `Ok(None)` is the end of the input.
fn repl_read_line(
    rl: &mut rustyline::DefaultEditor,
    prompt: &str,
    interactive: bool,
) -> Result<Option<String>, Failure> {
    if !interactive {
        let mut line = String::new();
        let read = std::io::stdin()
            .read_line(&mut line)
            .map_err(|error| report::other(format!("read the input: {error}")))?;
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
        Err(error) => Err(report::other(error.to_string())),
    }
}

fn cmd_repl(streams: &Streams) -> Result<(), Failure> {
    println!(
        "{}",
        streams
            .results
            .heading(&format!("azro {} — REPL", env!("AZRO_BUILD_VERSION")))
    );
    println!(
        "{}",
        streams.results.secondary("Type 'exit' or Ctrl-D to quit.")
    );
    println!();
    let interactive = std::io::stdin().is_terminal();
    let mut rl =
        rustyline::DefaultEditor::new().map_err(|error| report::other(error.to_string()))?;
    // This thread keeps the line editor. The interpreter lives on a thread
    // with a large stack and receives each input over a channel.
    let (request_tx, request_rx) = mpsc::channel::<String>();
    let (reply_tx, reply_rx) = mpsc::channel::<ReplReply>();
    std::thread::Builder::new()
        .stack_size(REPL_STACK_SIZE)
        .spawn(move || repl_interpreter_thread(request_rx, reply_tx))
        .map_err(report::cannot_spawn)?;
    let mut buf = String::new();
    loop {
        let prompt = repl_prompt(&buf, interactive, &streams.results);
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
            .send(src.clone())
            .map_err(|_| report::thread_panicked("REPL interpreter thread"))?;
        match reply_rx.recv() {
            Ok(ReplReply::Evaluated(Some(value))) => {
                println!("{}", streams.results.accent(&value))
            }
            Ok(ReplReply::Evaluated(None)) => {}
            Ok(ReplReply::ParseError(error)) => eprintln!(
                "{}",
                report::repl_syntax_error(&src, &error).render(&streams.diagnostics)
            ),
            Ok(ReplReply::RuntimeError(error)) => eprintln!(
                "{}",
                report::repl_runtime_error(&error).render(&streams.diagnostics)
            ),
            Ok(ReplReply::Exit(code)) => std::process::exit(code),
            Err(_) => return Err(report::thread_panicked("REPL interpreter thread")),
        }
    }
    println!("{}", streams.results.secondary("Goodbye!"));
    Ok(())
}
