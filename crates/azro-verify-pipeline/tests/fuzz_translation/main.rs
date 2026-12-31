//! The fuzz target of the front end: the lexer, the parser and the
//! translation (card AZ-0163).
//!
//! # What the target establishes
//!
//! For every input [`generate::input`] draws from a seeded stream (arbitrary
//! text, soup of the spellings of the language, generated programs, a soup of
//! tokens):
//!
//! * the lexer, the parser, the translation ([`translate_module`]) and the
//!   gate ([`verify_module`]) return a value or a diagnostic and never panic;
//! * every diagnostic carries a position: a lexer or parser error renders
//!   with a line and a column of at least 1, a diagnostic of the translation
//!   has a line and a column of at least 1 and, for a source text, a span
//!   inside the text;
//! * a module the translation accepts passes the verifier of the Typed IR
//!   ([`azro_ir::verify::verify_module`]), which the lowering runs before it
//!   lowers anything.
//!
//! What it does not establish: that the translation accepts every valid
//! program, that a translated program runs correctly, and anything beyond
//! the inputs the generator draws and the cases a run executed.
//!
//! # Running
//!
//! ```text
//! cargo test -p azro-verify-pipeline --test fuzz_translation
//! ```
//!
//! runs the small run: 2,000 inputs of seed 1, in debug and in release, on
//! every push. The run of the record is ignored by default and reads its
//! count from the environment:
//!
//! ```text
//! AZRO_FUZZ_SEED=1 AZRO_FUZZ_CASES=100000 cargo test --release -p azro-verify-pipeline --test fuzz_translation -- --ignored --nocapture
//! ```
//!
//! `AZRO_FUZZ_SEED` is the seed of the stream (1 by default), `AZRO_FUZZ_CASES`
//! the number of inputs (the default of the test), and `AZRO_FUZZ_CASE` the
//! index of the one input to replay. A failure prints the seed, the case, the
//! input and the recipe of its replay.

mod generate;
mod rng;

use std::cell::Cell;
use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind};

use azro_analysis::Edition;
use azro_ast::Module as Ast;
use azro_ir::Module as Ir;
use azro_lexer::Token;
use azro_parser::Parser;
use azro_verify_pipeline::TranslationDiagnostic;
use azro_verify_pipeline::{translate_module, verify_module as gate};
use generate::Input;
use rng::Rng;

/// The cases of the small run.
const SMALL_RUN: u64 = 2_000;
/// The cases of the run of the record.
const RECORD_RUN: u64 = 100_000;

/// One run: the seed of the stream, the cases drawn, and the first one
/// checked (the cases before it are drawn and skipped).
struct Config {
    seed: u64,
    cases: u64,
    first: u64,
}

impl Config {
    /// The configuration of the environment: `AZRO_FUZZ_SEED`, `AZRO_FUZZ_CASES`
    /// (else `default_cases`) and `AZRO_FUZZ_CASE`.
    fn from_env(default_cases: u64) -> Self {
        let seed = environment("AZRO_FUZZ_SEED", 1);
        let first = environment("AZRO_FUZZ_CASE", 0);
        let cases = environment("AZRO_FUZZ_CASES", default_cases).max(first + 1);
        Self { seed, cases, first }
    }
}

fn environment(name: &str, default: u64) -> u64 {
    std::env::var(name)
        .ok()
        .and_then(|value| value.trim().parse().ok())
        .unwrap_or(default)
}

thread_local! {
    /// The case being checked, for the panic hook.
    static CASE: Cell<(u64, u64)> = const { Cell::new((0, 0)) };
}

/// The input in a form a message can hold.
fn text_of(input: &Input) -> String {
    match input {
        Input::Text(text) => format!("{text:?}"),
        Input::Tokens(tokens, src) => format!("tokens {tokens:#?} over {src:?}"),
    }
}

/// The message of a panic payload.
fn payload_text(payload: &(dyn std::any::Any + Send)) -> String {
    payload.downcast_ref::<&str>().map_or_else(
        || {
            payload
                .downcast_ref::<String>()
                .cloned()
                .unwrap_or_else(|| "a payload of another type".to_owned())
        },
        |message| (*message).to_owned(),
    )
}

/// Whether `AZRO_FUZZ_TRACE` is set to `2`, which names each stage before
/// it runs: the last stage named is the one a crash stops in.
fn trace_stages() -> bool {
    std::env::var("AZRO_FUZZ_TRACE").is_ok_and(|value| value.trim() == "2")
}

/// Runs `work` and turns a panic into an error that names it.
fn guarded<T>(what: &str, work: impl FnOnce() -> T) -> Result<T, String> {
    if trace_stages() {
        eprintln!("fuzz_translation: stage {what}");
    }
    let outcome = catch_unwind(AssertUnwindSafe(work));
    if trace_stages() {
        eprintln!("fuzz_translation: stage {what} done");
    }
    outcome.map_err(|payload| format!("{what} panics: {}", payload_text(payload.as_ref())))
}

/// Whether a rendered lexer or parser error starts with a 1-based position.
fn positioned<T: std::fmt::Display>(error: &T) -> Result<(), String> {
    let text = error.to_string();
    let mut parts = text.splitn(3, ':');
    let line = parts
        .next()
        .and_then(|part| part.trim().parse::<u64>().ok());
    let column = parts
        .next()
        .and_then(|part| part.trim().parse::<u64>().ok());
    match (line, column) {
        (Some(line), Some(column)) if line >= 1 && column >= 1 => Ok(()),
        _ => Err(format!("the diagnostic carries no position: {text:?}")),
    }
}

/// Whether a diagnostic of the translation carries a position, and a span
/// inside the text when the input is a source text (`source`).
fn diagnostic_positioned(
    diagnostic: &TranslationDiagnostic,
    source: Option<&str>,
) -> Result<(), String> {
    if diagnostic.line == 0 || diagnostic.column == 0 {
        return Err(format!("a diagnostic carries no position: {diagnostic:?}"));
    }
    if let Some(source) = source
        && (diagnostic.span.start > diagnostic.span.end || diagnostic.span.end > source.len())
    {
        return Err(format!(
            "a diagnostic names a span outside the text: {diagnostic:?} over {} bytes",
            source.len()
        ));
    }
    Ok(())
}

/// What one case reached.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Evidence {
    /// The lexer refused the text.
    LexError,
    /// The parser refused the tokens.
    ParseError,
    /// The translation refused the program: the count of its diagnostics.
    Refused(usize),
    /// The translation accepted the program and the verifier of the Typed IR
    /// accepted its module.
    Translated,
}

/// Parses `tokens` over `source`, then translates and verifies the program:
/// the path of a file the lexer accepted.
fn parse_and_translate(
    tokens: Vec<Token>,
    source: &str,
    is_text: bool,
) -> Result<Evidence, String> {
    let parsed = guarded("the parser", || Parser::new(tokens, source).parse_module())?;
    let ast: Ast = match parsed {
        Ok(ast) => ast,
        Err(error) => {
            positioned(&error).map_err(|position| {
                format!("the parser refuses with a diagnostic that {position}")
            })?;
            return Ok(Evidence::ParseError);
        }
    };
    // The gate of the verification, on every parsed file.
    guarded("the gate", || gate(&ast, &Edition::default(), source))?;
    match guarded("the translation", || translate_module(&ast, "fuzz", source))? {
        Err(diagnostics) => {
            for diagnostic in &diagnostics {
                // A span is inside the text when the tokens come from the
                // lexer of that text; a token soup names spans of its own.
                let text = if is_text { source } else { "" };
                diagnostic_positioned(diagnostic, if is_text { Some(text) } else { None })
                    .map_err(|position| format!("the translation refuses with {position}"))?;
            }
            Ok(Evidence::Refused(diagnostics.len()))
        }
        Ok(module) => verify_translated(&module),
    }
}

/// Whether the module the translation accepted passes the verifier of the
/// Typed IR, which the lowering runs before it lowers.
fn verify_translated(module: &Ir) -> Result<Evidence, String> {
    guarded("the verifier of the Typed IR", || {
        azro_ir::verify::verify_module(module)
    })?
    .map_err(|error| {
        format!("the translation accepts a program whose module the verifier refuses: {error}")
    })
    .map(|()| Evidence::Translated)
}

/// Checks one input and tells what it reached.
fn check(input: &Input) -> Result<Evidence, String> {
    match input {
        Input::Text(source) => match guarded("the lexer", || azro_lexer::lex(source))? {
            Err(error) => positioned(&error)
                .map_err(|position| format!("the lexer refuses with {position}"))
                .map(|()| Evidence::LexError),
            Ok(tokens) => parse_and_translate(tokens, source, true),
        },
        Input::Tokens(tokens, source) => parse_and_translate(tokens.clone(), source, false),
    }
}

/// Runs the stream of `config` and panics on the first case that fails.
fn run(config: Config) {
    // A panic the target catches is reported by the target itself; the hook
    // names the case of one that escapes (a panic in the generator).
    std::panic::set_hook(Box::new(|info| {
        let (seed, case) = CASE.get();
        eprintln!("fuzz_translation: a panic escapes at seed {seed}, case {case}: {info}");
    }));
    // The stack of the compiler's main thread, where the front end runs;
    // `AZRO_FUZZ_STACK_MB` changes it for a diagnosis.
    let stack = (1024 * 1024 * environment("AZRO_FUZZ_STACK_MB", 8)) as usize;
    let worker = std::thread::Builder::new()
        .stack_size(stack)
        .spawn(move || {
            let mut rng = Rng::new(config.seed);
            let mut reached: BTreeMap<&'static str, u64> = BTreeMap::new();
            for case in 0..config.cases {
                if trace_stages() {
                    eprintln!("fuzz_translation: generating case {case}");
                }
                let (input, _) = generate::input(&mut rng);
                if case < config.first {
                    continue;
                }
                CASE.with(|cell| cell.set((config.seed, case)));
                // `AZRO_FUZZ_TRACE` names each input before it is checked:
                // the last name is the one a crash stops on.
                if std::env::var_os("AZRO_FUZZ_TRACE").is_some() {
                    eprintln!("fuzz_translation: case {case}: {}", text_of(&input));
                }
                // `AZRO_FUZZ_DUMP=<path>` writes the text of the one case
                // replayed, for a reduction outside the target.
                if let Some(path) = std::env::var_os("AZRO_FUZZ_DUMP")
                    && case == config.first
                    && let Input::Text(text) = &input
                    && let Err(error) = std::fs::write(&path, text)
                {
                    eprintln!("fuzz_translation: cannot write {}: {error}", path.to_string_lossy());
                }
                match check(&input) {
                    Ok(evidence) => *reached.entry(name_of(evidence)).or_default() += 1,
                    Err(message) => panic!(
                        "seed {}, case {}: {message}\n{}\nreplay: AZRO_FUZZ_SEED={} AZRO_FUZZ_CASE={case} \
                         cargo test -p azro-verify-pipeline --test fuzz_translation",
                        config.seed,
                        case,
                        text_of(&input),
                        config.seed
                    ),
                }
            }
            let counts: Vec<String> = reached
                .iter()
                .map(|(what, count)| format!("{what} {count}"))
                .collect();
            eprintln!(
                "fuzz_translation: seed {}, cases {}, reached: {}",
                config.seed,
                config.cases - config.first,
                counts.join(", ")
            );
        })
        .expect("the thread of the fuzz target starts");
    if let Err(payload) = worker.join() {
        std::panic::resume_unwind(payload);
    }
}

fn name_of(evidence: Evidence) -> &'static str {
    match evidence {
        Evidence::LexError => "lexer error",
        Evidence::ParseError => "parser error",
        Evidence::Refused(_) => "translation refusal",
        Evidence::Translated => "translated",
    }
}

/// The small run, on every push: 2,000 inputs of seed 1.
#[test]
fn small_run() {
    run(Config::from_env(SMALL_RUN));
}

/// The run of the record, ignored by default: 100,000 inputs, or the count
/// of `AZRO_FUZZ_CASES`.
#[test]
#[ignore = "the run of the record: AZRO_FUZZ_CASES=100000 cargo test --release -p azro-verify-pipeline --test fuzz_translation -- --ignored --nocapture"]
fn record_run() {
    run(Config::from_env(RECORD_RUN));
}

/// The same seed gives the same inputs: a run is reproduced by its seed.
#[test]
fn the_generator_is_deterministic() {
    let first: Vec<String> = {
        let mut rng = Rng::new(7);
        (0..300)
            .map(|_| text_of(&generate::input(&mut rng).0))
            .collect()
    };
    let mut rng = Rng::new(7);
    for text in first {
        assert_eq!(text_of(&generate::input(&mut rng).0), text);
    }
}

/// The stream reaches every stage: over enough inputs of seed 1, the lexer
/// and the parser refuse some, the translation refuses some and accepts
/// others, in each family.
#[test]
fn the_stream_reaches_every_stage() {
    let mut rng = Rng::new(1);
    let mut reached: BTreeMap<(&'static str, &'static str), u64> = BTreeMap::new();
    for _ in 0..8_000 {
        let (input, family) = generate::input(&mut rng);
        if let Ok(evidence) = check(&input) {
            *reached.entry((family, name_of(evidence))).or_default() += 1;
        }
    }
    let families: Vec<&str> = reached
        .keys()
        .map(|(family, _)| *family)
        .collect::<std::collections::BTreeSet<_>>()
        .into_iter()
        .collect();
    assert_eq!(
        families,
        ["program", "soup", "text", "tokens"],
        "a family of inputs never reaches a stage"
    );
    for stage in [
        "lexer error",
        "parser error",
        "translation refusal",
        "translated",
    ] {
        let count: u64 = reached
            .iter()
            .filter(|((_, what), _)| *what == stage)
            .map(|(_, count)| *count)
            .sum();
        assert!(count > 0, "the stream of seed 1 never reaches {stage}");
    }
}
