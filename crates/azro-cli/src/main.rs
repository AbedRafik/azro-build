// azro lang CLI

use azro_cli::{report, term};
use clap::{CommandFactory, FromArgMatches, Parser, Subcommand};
use std::io::Write;
use std::path::{Path, PathBuf};

use azro_cli::native::{
    NO_ARTIFACT_PERMITTED, parse_for_verification, print_report, read_source, refusal, refused,
    run_file, static_answer, translate, under_root, verify_parsed,
};
use azro_diagnostics::AzroError;
use report::Failure;
use term::ColorChoice;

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
    about = "azro language toolchain",
    // Without a subcommand there is nothing to do: clap prints its help
    // and exits with its code of a command line without arguments.
    arg_required_else_help = true,
    subcommand_required = true
)]
struct Cli {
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
    /// Run a file through the native entry; a verified file is verified before it runs
    Run { file: PathBuf },
    /// Compile an Azro source file to a native executable; a verified file is verified before it is built (LLVM 23.1)
    Build {
        file: PathBuf,
        /// Where to write the executable; by default next to the source
        #[arg(short, long)]
        output: Option<PathBuf>,
        /// The units of the program are lowered by at most N threads at a time; 0 means as many as processors
        #[arg(short, long, value_name = "N", default_value_t = 1)]
        jobs: usize,
    },
    /// Parse and verify an Azro source file without running it
    Check { file: PathBuf },
    /// Print the verdict of the verification of a file
    Verify { file: PathBuf },
    /// Print the tokens of an Azro source file
    Lex { file: PathBuf },
    /// Print the syntax tree of an Azro source file
    Ast { file: PathBuf },
    /// Print the version, the license and the repository
    Info,
}

fn main() {
    let cli = parse_cli();
    let streams = Streams::new(cli.color);
    let result = match cli.command {
        Command::Run { file } => cmd_run(&file),
        Command::Build { file, output, jobs } => {
            cmd_build(&file, output.as_deref(), jobs, &streams)
        }
        Command::Check { file } => cmd_check(&file, &streams),
        Command::Verify { file } => cmd_verify(&file, &streams),
        Command::Lex { file } => cmd_lex(&file),
        Command::Ast { file } => cmd_ast(&file),
        Command::Info => {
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

/// `azroc run`: the route of the native entry, shared with `azro run`
/// through the library (the verification gate, then the native run, or a
/// refusal and nothing executed). The exit code of a program that runs
/// natively is its own.
fn cmd_run(path: &Path) -> Result<(), Failure> {
    let code = run_file(path, "azroc")?;
    std::process::exit(code);
}

/// `azroc build`: the file goes through the verification gate of the library
/// (a verified file the gate refuses builds nothing, and the report of its
/// findings is printed), then through the native entry; `jobs` is the number
/// of threads at most that lower the units of the program (`-j`). The exit
/// code is 0 when the executable is written.
fn cmd_build(
    path: &Path,
    output: Option<&Path>,
    jobs: usize,
    streams: &Streams,
) -> Result<(), Failure> {
    let src = read_source(path)?;
    let output = azro_cli::native::build_with_jobs(path, &src, output, jobs)?;
    println!("{} {}", streams.results.success("built"), output.display());
    Ok(())
}

fn cmd_check(path: &Path, streams: &Streams) -> Result<(), Failure> {
    let src = read_source(path)?;
    let module = parse_for_verification(&src, path, "azroc", "check")?;
    // A verified file must permit an artifact: an obligation that fails or
    // stays unknown, or a translation diagnostic (decision D0026), fails its
    // check, as it refuses its execution by `run`.
    let report = verify_parsed(&module, &src);
    if refused(&report) {
        print_report(&under_root(path), &report, true);
        return Err(refusal(&under_root(path), &report, NO_ARTIFACT_PERMITTED));
    }
    // The static answer of `run`, short of codegen and execution (the decision
    // (536)), for every file the gate admits: the translation of the native
    // entry, then the verifier of the Typed IR. A file they refuse permits no
    // artifact, and `check` refuses it as `run` does.
    match static_answer(path, translate(path, &module, &src, Some(&report))) {
        Ok(_) => println!("{} {}", streams.results.success("OK"), path.display()),
        Err(refusal) => {
            refusal.print_lines();
            return Err(refusal.failure);
        }
    }
    Ok(())
}

/// `azroc verify <file>`: the verdict of a file. A verified file prints one
/// line per translation diagnostic and per finding, then `PASS` (exit 0) or
/// `FAIL` (exit 1); an ordinary file carries no obligation (exit 0). Every
/// file the gate admits gets the static answer of `run` short of codegen and
/// execution (the decision (536)): a file the translation or the verifier of
/// the Typed IR refuses prints the lines of its refusal, then `FAIL` (exit 1).
/// A file that carries a contract clause without the directive is the error
/// E-VFY-DIRECTIVE (exit 1).
fn cmd_verify(path: &Path, streams: &Streams) -> Result<(), Failure> {
    let src = read_source(path)?;
    let module = parse_for_verification(&src, path, "azroc", "verify")?;
    let report = verify_parsed(&module, &src);
    let verified = report.is_verified();
    if verified {
        print_report(&under_root(path), &report, true);
        // A verified file the gate refuses fails closed, before any
        // translation.
        if refused(&report) {
            println!("{}", streams.results.error("FAIL"));
            std::process::exit(report::EXIT_FAILURE);
        }
    }
    // The static answer of `run`, short of codegen and execution (the decision
    // (536)): the translation of the native entry, then the verifier of the
    // Typed IR. A refusal prints its lines, then FAIL.
    match static_answer(path, translate(path, &module, &src, Some(&report))) {
        Ok(_) if verified => println!("{}", streams.results.success("PASS")),
        Ok(_) => println!(
            "{} {} carries no verification obligation",
            streams.results.success("OK"),
            path.display()
        ),
        Err(refusal) => {
            refusal.print_lines();
            println!("{}", streams.results.error("FAIL"));
            std::process::exit(report::EXIT_FAILURE);
        }
    }
    Ok(())
}

fn cmd_lex(path: &Path) -> Result<(), Failure> {
    let src = read_source(path)?;
    let tokens = azro_lexer::lex(&src)
        .map_err(|error| report::syntax_error(path, &src, &AzroError::Lex(error), "lex"))?;
    for tok in tokens {
        println!("{:>5}..{:<5}  {:?}", tok.span.start, tok.span.end, tok.kind);
    }
    Ok(())
}

fn cmd_ast(path: &Path) -> Result<(), Failure> {
    let src = read_source(path)?;
    let module = azro_parser::parse(&src)
        .map_err(|error| report::syntax_error(path, &src, &error, "ast"))?;
    println!("{module:#?}");
    Ok(())
}

/// `azroc info`: what the commands of clap do not say. The commands are
/// those of clap: `azroc --help` lists them, `azro --help` those of the
/// package manager; they are not listed again here, where the list would go
/// stale.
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
    println!("{}", streams.results.heading("Commands"));
    println!(
        "Run `azroc --help` for the commands of the toolchain and `azro --help` for those of the package manager."
    );
}
