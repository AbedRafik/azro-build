//! The contracts of the output of the real `azroc`, started with piped
//! streams: the results on the output stream, the diagnostics on the error
//! stream, the exit codes, and one decision of color: piped, no byte 0x1B
//! whatever the environment says, unless `--color always` asks for the
//! sequences. `azroc run` goes through the native entry (slice R5): with the
//! feature `llvm23-1` a file it refuses names its construct and its position,
//! without the feature nothing runs (`LLVM_NOT_COMPILED_IN`).

mod common;

use common::{NEXT_STEP, outside};
use std::fs;
use std::io::{Read, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::thread;

/// The variables that color other tools. Every case starts without them
/// and states its own.
const COLOR_VARIABLES: [&str; 6] = [
    "NO_COLOR",
    "CLICOLOR",
    "CLICOLOR_FORCE",
    "FORCE_COLOR",
    "TERM",
    "COLORTERM",
];

/// The first byte of every escape sequence.
const ESCAPE: char = '\x1b';

/// Whether the binary runs programs: the feature `llvm23-1`.
const NATIVE: bool = cfg!(feature = "llvm23-1");

/// What one run of the program left on its streams, and how it ended.
#[derive(Debug)]
struct Outcome {
    code: i32,
    stdout: String,
    stderr: String,
}

/// `azroc` with `args`, run in `cwd` with piped streams and with `input` on
/// its input, on the environment of a pipe: the variables of the color are
/// removed, then `env` sets them.
fn azroc(cwd: &Path, args: &[&str], env: &[(&str, &str)], input: Option<&str>) -> Outcome {
    let mut command = Command::new(PathBuf::from(env!("CARGO_BIN_EXE_azroc")));
    command
        .args(args)
        .current_dir(cwd)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    for name in COLOR_VARIABLES {
        command.env_remove(name);
    }
    for (name, value) in env {
        command.env(name, value);
    }
    let mut child = command.spawn().expect("failed to spawn azroc");
    // Each pipe is read on its own thread, so the program never blocks on a
    // full one.
    let read = |mut pipe: Box<dyn Read + Send>| {
        thread::spawn(move || {
            let mut text = String::new();
            pipe.read_to_string(&mut text)
                .expect("read the output of azroc");
            text
        })
    };
    let stdout = read(Box::new(child.stdout.take().expect("piped stdout")));
    let stderr = read(Box::new(child.stderr.take().expect("piped stderr")));
    let mut stdin = child.stdin.take().expect("piped stdin");
    if let Some(input) = input {
        stdin
            .write_all(input.as_bytes())
            .expect("write the input of azroc");
    }
    drop(stdin);
    let status = child.wait().expect("azroc exits");
    // Clap names the program by its file: `azroc.exe` on Windows. Every
    // contract is written for one name of the program on every system.
    let program = Path::new(env!("CARGO_BIN_EXE_azroc"))
        .file_name()
        .and_then(|name| name.to_str())
        .unwrap_or("azroc");
    let rename = |mut text: String| {
        if program != "azroc" {
            text = text.replace(program, "azroc");
        }
        text
    };
    Outcome {
        code: status.code().unwrap_or(-1),
        stdout: rename(stdout.join().expect("the reader of the output stream ends")),
        stderr: rename(stderr.join().expect("the reader of the error stream ends")),
    }
}

fn temp_dir(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "azroc-output-contracts-{name}-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).expect("the temporary directory is created");
    dir
}

/// Writes `source` under `name` in `dir`, where the commands run, and
/// returns the name.
fn write(dir: &Path, name: &str, source: &str) -> String {
    fs::write(dir.join(name), source).expect("the file is written");
    name.to_owned()
}

#[test]
fn a_success_writes_its_result_on_the_output_stream_only() {
    let dir = temp_dir("success");
    let good = write(&dir, "good.az", "x = 1\n");
    // `check` prints its verdict; `verify` says that an ordinary file
    // carries no obligation.
    let cases = [
        (vec!["check", &good], format!("OK {good}\n")),
        (
            vec!["verify", &good],
            format!("OK {good} carries no verification obligation\n"),
        ),
    ];
    for (args, line) in cases {
        let outcome = azroc(&dir, &args, &[], None);
        assert_eq!(outcome.code, 0, "{outcome:?}");
        assert_eq!(outcome.stdout, line, "{outcome:?}");
        assert!(outcome.stderr.is_empty(), "{outcome:?}");
        assert!(!outcome.stdout.contains(ESCAPE), "{outcome:?}");
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn a_failing_command_writes_plain_text_on_the_error_stream_only() {
    let dir = temp_dir("failure");
    // A name nothing defines: the native entry refuses the file with the
    // construct and its position, and nothing runs.
    let runtime = write(&dir, "runtime.az", "nope\n");
    let refused = azroc(&dir, &["run", &runtime], &[], None);
    assert_eq!(refused.code, 1, "{refused:?}");
    assert!(refused.stdout.is_empty(), "{refused:?}");
    let expected = if NATIVE {
        outside(
            "the top level of the file",
            "`nope`, which is neither a parameter nor a local of the function",
            &runtime,
            1,
            1,
        )
    } else {
        common::llvm()
    };
    assert!(refused.stderr.starts_with(&expected), "{refused:?}");
    assert!(refused.stderr.ends_with(NEXT_STEP), "{refused:?}");
    // The refusal of a program is plain text too, one arrow.
    assert!(!refused.stderr.contains(ESCAPE), "{refused:?}");
    assert_eq!(refused.stderr.matches('→').count(), 1, "{refused:?}");
    // The text of the system after the colon is its own: the contract
    // stops where the system speaks.
    let cases = [
        (vec!["run", "missing.az"], "error: cannot open missing.az:"),
        (
            vec!["check", "missing.az"],
            "error: cannot open missing.az:",
        ),
    ];
    for (args, start) in cases {
        let outcome = azroc(&dir, &args, &[], None);
        assert_eq!(outcome.code, 1, "{outcome:?}");
        assert!(outcome.stdout.is_empty(), "{outcome:?}");
        // The first byte is the one of plain text.
        assert!(outcome.stderr.starts_with(start), "{outcome:?}");
        assert!(outcome.stderr.ends_with('\n'), "{outcome:?}");
        assert!(!outcome.stderr.contains(ESCAPE), "{outcome:?}");
        // What failed names the file; the arrow says what to do, once.
        assert!(outcome.stderr.contains(".az"), "{outcome:?}");
        assert_eq!(outcome.stderr.matches('→').count(), 1, "{outcome:?}");
    }
    // The next step of a missing file names the directory of the run.
    let outcome = azroc(&dir, &["run", "missing.az"], &[], None);
    // The next step is chosen from what the system says of the file: each of
    // the two systems of the mirror has its own words, and so its own step.
    assert!(
        outcome.stderr.ends_with(&format!(
            "→ check the name of the file and the current directory ({})\n",
            dir.display()
        )) || outcome
            .stderr
            .ends_with("→ check that the path names a file of UTF-8 text\n"),
        "{outcome:?}"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn a_syntax_error_shows_the_line_and_the_caret() {
    let dir = temp_dir("syntax");
    let lex = write(&dir, "lex.az", "x = 1 $ 2\n");
    let outcome = azroc(&dir, &["run", &lex], &[], None);
    assert_eq!(outcome.code, 1, "{outcome:?}");
    assert!(outcome.stdout.is_empty(), "{outcome:?}");
    assert_eq!(
        outcome.stderr,
        "error: lex error: 1:7: unexpected character `$`\n  in lex.az:1:7\n  x = 1 $ 2\n        ^\n  → remove or replace the character `$` under the caret: no token of the language starts with it\n"
    );
    let parse = write(&dir, "parse.az", "1 < 2 < 3\n");
    let outcome = azroc(&dir, &["check", &parse], &[], None);
    assert_eq!(outcome.code, 1, "{outcome:?}");
    assert_eq!(
        outcome.stderr,
        "error: parse error: 1:7: chained comparison: a comparison takes two operands; write `a < b and b < c` instead of `a < b < c`\n  in parse.az:1:7\n  1 < 2 < 3\n        ^\n  → correct the file under the caret, then rerun `azroc check parse.az`\n"
    );
    // A spelling that left the language: the next step is the kept spelling.
    let old = write(&dir, "old.az", "x = False\n");
    let outcome = azroc(&dir, &["run", &old], &[], None);
    assert!(
        outcome
            .stderr
            .ends_with("\n  x = False\n      ^^^^^\n  → write `false` instead of `False`\n"),
        "{outcome:?}"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn piped_no_escape_byte_whatever_the_environment_says() {
    let dir = temp_dir("piped");
    let good = write(&dir, "good.az", "x = 1\n");
    let bad = write(&dir, "bad.az", "1 < 2 < 3\n");
    let environments: [&[(&str, &str)]; 3] = [
        &[],
        &[("CLICOLOR_FORCE", "1")],
        &[
            ("FORCE_COLOR", "1"),
            ("TERM", "xterm-256color"),
            ("COLORTERM", "truecolor"),
        ],
    ];
    for env in environments {
        for args in [
            vec!["check", &good],
            vec!["run", &bad],
            vec!["--help"],
            vec!["--bogus"],
            vec!["info"],
        ] {
            let outcome = azroc(&dir, &args, env, None);
            assert!(
                !outcome.stdout.contains(ESCAPE),
                "{args:?} {env:?}: {outcome:?}"
            );
            assert!(
                !outcome.stderr.contains(ESCAPE),
                "{args:?} {env:?}: {outcome:?}"
            );
        }
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn no_color_beats_color_always() {
    let dir = temp_dir("no-color");
    let good = write(&dir, "good.az", "x = 1\n");
    for value in ["1", "0", "true"] {
        let outcome = azroc(
            &dir,
            &["check", &good, "--color", "always"],
            &[("NO_COLOR", value), ("TERM", "xterm-256color")],
            None,
        );
        assert_eq!(outcome.code, 0, "{outcome:?}");
        assert_eq!(outcome.stdout, format!("OK {good}\n"), "{outcome:?}");
    }
    // `--color never` ends the same way, in both of its spellings.
    for form in ["--color never", "--color=never"] {
        let mut args = vec!["check", &good];
        args.extend(form.split(' '));
        let outcome = azroc(&dir, &args, &[("TERM", "xterm-256color")], None);
        assert_eq!(outcome.stdout, format!("OK {good}\n"), "{outcome:?}");
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn term_dumb_and_a_pipe_keep_the_color_off_in_auto() {
    let dir = temp_dir("dumb");
    let good = write(&dir, "good.az", "x = 1\n");
    let outcome = azroc(&dir, &["check", &good], &[("TERM", "dumb")], None);
    assert_eq!(outcome.stdout, format!("OK {good}\n"), "{outcome:?}");
    // The default and `--color auto` are the same choice; a full color
    // environment changes nothing on a pipe.
    for args in [
        vec!["check", &good],
        vec!["check", &good, "--color", "auto"],
    ] {
        let outcome = azroc(
            &dir,
            &args,
            &[
                ("TERM", "xterm-256color"),
                ("CLICOLOR", "1"),
                ("CLICOLOR_FORCE", "0"),
            ],
            None,
        );
        assert_eq!(outcome.stdout, format!("OK {good}\n"), "{outcome:?}");
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn color_always_writes_the_sequences_on_a_pipe() {
    let dir = temp_dir("always");
    let good = write(&dir, "good.az", "x = 1\n");
    let bad = write(&dir, "bad.az", "x = 1 $ 2\n");
    let outcome = azroc(&dir, &["check", &good, "--color", "always"], &[], None);
    assert_eq!(
        outcome.stdout,
        format!("\x1b[1;32mOK\x1b[0m {good}\n"),
        "{outcome:?}"
    );
    let outcome = azroc(&dir, &["run", &bad, "--color=always"], &[], None);
    assert_eq!(outcome.code, 1, "{outcome:?}");
    // The label of the error, the place, the caret and the arrow take their
    // roles. The caret stands under `$`, the seventh column of the line.
    assert!(
        outcome.stderr.starts_with(
            "\x1b[1;31merror:\x1b[0m lex error: 1:7: unexpected character `$`\n  \x1b[1min bad.az:1:7\x1b[0m\n  x = 1 $ 2\n  \x1b[36m      ^\x1b[0m\n  \x1b[36m→ remove"
        ),
        "{outcome:?}"
    );
    assert!(
        outcome.stderr.ends_with("starts with it\x1b[0m\n"),
        "{outcome:?}"
    );
    // The help follows the same decision.
    let outcome = azroc(&dir, &["--color", "always", "--help"], &[], None);
    assert_eq!(outcome.code, 0, "{outcome:?}");
    assert!(
        outcome
            .stdout
            .contains("\x1b[1mUsage:\x1b[0m azroc [OPTIONS] <COMMAND>"),
        "{outcome:?}"
    );
    assert!(
        outcome.stdout.contains("\x1b[1mCommands:\x1b[0m"),
        "{outcome:?}"
    );
    assert!(
        outcome.stdout.contains("\x1b[1mOptions:\x1b[0m"),
        "{outcome:?}"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn a_usage_error_exits_2_on_the_error_stream_only() {
    let dir = temp_dir("usage");
    let good = write(&dir, "good.az", "x = 1\n");
    let outcome = azroc(&dir, &["--bogus"], &[], None);
    assert_eq!(outcome.code, 2, "{outcome:?}");
    assert!(outcome.stdout.is_empty(), "{outcome:?}");
    assert!(
        outcome
            .stderr
            .starts_with("error: unexpected argument '--bogus' found\n"),
        "{outcome:?}"
    );
    assert!(
        outcome.stderr.contains("Usage: azroc [OPTIONS] <COMMAND>"),
        "{outcome:?}"
    );
    assert_eq!(
        outcome.stderr,
        "error: unexpected argument '--bogus' found\n\nUsage: azroc [OPTIONS] <COMMAND>\n  → run `azroc --help` to read the usage\n"
    );
    // Inside a subcommand, the next step names the help of that subcommand.
    let outcome = azroc(&dir, &["run", "--bogus", &good], &[], None);
    assert_eq!(outcome.code, 2, "{outcome:?}");
    assert!(outcome.stdout.is_empty(), "{outcome:?}");
    assert!(
        outcome.stderr.contains("Usage: azroc run [OPTIONS] <FILE>"),
        "{outcome:?}"
    );
    assert!(
        outcome
            .stderr
            .ends_with("  → run `azroc run --help` to read the usage\n"),
        "{outcome:?}"
    );
    assert_eq!(outcome.stderr.matches('→').count(), 1, "{outcome:?}");
    // An unknown value of `--color` is a usage error as well.
    let outcome = azroc(&dir, &["check", &good, "--color", "sometimes"], &[], None);
    assert_eq!(outcome.code, 2, "{outcome:?}");
    assert!(outcome.stdout.is_empty(), "{outcome:?}");
    assert!(
        outcome.stderr.contains("auto, always, never"),
        "{outcome:?}"
    );
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn the_help_and_the_help_of_every_subcommand_go_to_the_output_stream() {
    let dir = temp_dir("help");
    let outcome = azroc(&dir, &["--help"], &[], None);
    assert_eq!(outcome.code, 0, "{outcome:?}");
    assert!(outcome.stderr.is_empty(), "{outcome:?}");
    assert!(
        outcome
            .stdout
            .starts_with("azro language toolchain\n\nUsage: azroc [OPTIONS] <COMMAND>\n"),
        "{}",
        outcome.stdout
    );
    // One line of help for the argument, with its default and its values.
    assert!(
        outcome.stdout.contains(
            "--color <WHEN>  Color the output: auto (on a terminal only), always or never \
             [default: auto] [possible values: auto, always, never]"
        ),
        "{}",
        outcome.stdout
    );
    for subcommand in ["run", "build", "check", "verify", "lex", "ast", "info"] {
        let outcome = azroc(&dir, &[subcommand, "--help"], &[], None);
        assert_eq!(outcome.code, 0, "{subcommand}: {outcome:?}");
        assert!(outcome.stderr.is_empty(), "{subcommand}: {outcome:?}");
        assert!(
            outcome
                .stdout
                .contains(&format!("Usage: azroc {subcommand}")),
            "{subcommand}: {:?}",
            outcome.stdout
        );
        // The argument is global: every subcommand documents it.
        assert!(
            outcome.stdout.contains("--color <WHEN>"),
            "{subcommand}: {:?}",
            outcome.stdout
        );
        assert!(
            !outcome.stdout.contains(ESCAPE),
            "{subcommand}: {outcome:?}"
        );
    }
    // The version goes the same way.
    let outcome = azroc(&dir, &["--version"], &[], None);
    assert_eq!(outcome.code, 0, "{outcome:?}");
    assert!(outcome.stderr.is_empty(), "{outcome:?}");
    assert!(outcome.stdout.starts_with("azroc "), "{outcome:?}");
    assert!(!outcome.stdout.contains(ESCAPE), "{outcome:?}");
    let _ = fs::remove_dir_all(&dir);
}

/// `info` names the version, the license, the author and the repository, then
/// says where the commands are. It lists no module: the standard library of
/// the interpreter is retired (decision D0032), and the native suite inventories
/// what a program imports.
#[test]
fn info_prints_the_version_the_license_and_the_repository() {
    let dir = temp_dir("info");
    let outcome = azroc(&dir, &["info"], &[], None);
    assert_eq!(outcome.code, 0, "{outcome:?}");
    assert!(outcome.stderr.is_empty(), "{outcome:?}");
    assert_eq!(
        outcome.stdout,
        concat!(
            "azro lang v",
            env!("AZRO_BUILD_VERSION"),
            "\n\n",
            "License      Apache-2.0 / CC BY 4.0\n",
            "Author       Abed Rafik\n",
            "Repository   https://github.com/AbedRafik/azro-lang\n\n",
            "Commands\n",
            "Run `azroc --help` for the commands of the toolchain and `azro --help` for those of the package manager.\n",
        ),
        "{outcome:?}"
    );
    let _ = fs::remove_dir_all(&dir);
}

/// Without a subcommand there is nothing to do: `azroc` answers the help of
/// clap on the error stream, with the code of a command line without
/// arguments, the one of a usage error. A global option alone is not a
/// subcommand: clap then says that one is required.
#[test]
fn without_a_subcommand_azroc_prints_its_help_and_exits_with_the_usage_code() {
    let dir = temp_dir("no-subcommand");
    let outcome = azroc(&dir, &[], &[], None);
    assert_eq!(outcome.code, 2, "{outcome:?}");
    assert!(outcome.stdout.is_empty(), "{outcome:?}");
    assert!(
        outcome
            .stderr
            .starts_with("azro language toolchain\n\nUsage: azroc [OPTIONS] <COMMAND>\n"),
        "{outcome:?}"
    );
    for subcommand in ["run", "build", "check", "verify", "lex", "ast", "info"] {
        assert!(
            outcome.stderr.contains(&format!("  {subcommand} ")),
            "{subcommand}: {outcome:?}"
        );
        assert!(!outcome.stderr.contains("repl"), "{outcome:?}");
    }
    assert!(!outcome.stderr.contains(ESCAPE), "{outcome:?}");

    let outcome = azroc(&dir, &["--color", "never"], &[], None);
    assert_eq!(outcome.code, 2, "{outcome:?}");
    assert!(outcome.stdout.is_empty(), "{outcome:?}");
    assert!(
        outcome.stderr.contains("requires a subcommand"),
        "{outcome:?}"
    );
    assert!(!outcome.stderr.contains(ESCAPE), "{outcome:?}");
    let _ = fs::remove_dir_all(&dir);
}

/// An import that names no file is refused by the discovery of the units of
/// the program (AZ-0307; the design of the multi-file build, R-R1): the
/// diagnostic names the file, the position and the two paths searched. With
/// LLVM `azroc run` prints it on the error stream, then the failure that
/// says nothing runs; the exit code is 1, and the command never panics: an
/// abort of the host would end with another code and other text.
#[test]
fn an_import_is_refused_by_the_native_entry() {
    let dir = temp_dir("unknown-module");
    // The file is not named after the module: a file `math.az` next to the
    // program would be the module, found by a local import resolution.
    let import = write(&dir, "unknown_module.az", "import json\n");
    let outcome = azroc(&dir, &["run", &import], &[], None);
    assert_eq!(outcome.code, 1, "{outcome:?}");
    assert!(outcome.stdout.is_empty(), "{outcome:?}");
    let expected = if NATIVE {
        unresolved("unknown_module.az")
    } else {
        common::llvm()
    };
    assert!(outcome.stderr.starts_with(&expected), "{outcome:?}");
    assert!(outcome.stderr.ends_with(next_step()), "{outcome:?}");

    // The other spelling of the import is refused the same way.
    let from = write(&dir, "from_unknown_module.az", "from json import pi\n");
    let outcome = azroc(&dir, &["run", &from], &[], None);
    assert_eq!(outcome.code, 1, "{outcome:?}");
    assert!(outcome.stdout.is_empty(), "{outcome:?}");
    let expected = if NATIVE {
        unresolved("from_unknown_module.az")
    } else {
        common::llvm()
    };
    assert!(outcome.stderr.starts_with(&expected), "{outcome:?}");
    assert!(outcome.stderr.ends_with(next_step()), "{outcome:?}");
    let _ = fs::remove_dir_all(&dir);
}

/// The refusal of `azroc run` of the file `file`, whose import names no
/// file: the diagnostic of the discovery (`json` is searched as `json.az`,
/// then as `json/lib.az`), then the failure that says nothing runs.
fn unresolved(file: &str) -> String {
    format!(
        "{file}:1:1: error[E-IMPORT-UNRESOLVED]: `json` names no file\n  searched json.az\n  \
         searched json/lib.az\nerror: the units of the program cannot be discovered (1 error); \
         nothing is built and nothing runs\n"
    )
}

/// The last line of the refusal of a program the discovery refuses.
#[cfg(feature = "llvm23-1")]
fn next_step() -> &'static str {
    "  → read the diagnostics above from the first: each names its file, its position and its \
     message; correct the program, then rerun the command\n"
}

/// Without LLVM the refusal is the one of every file, and so is its next
/// step.
#[cfg(not(feature = "llvm23-1"))]
fn next_step() -> &'static str {
    NEXT_STEP
}

/// The syntax profiles are retired: a source is read as written, whatever file
/// lies in its directory. The file that once rewrote the keywords of a source
/// and the file that once made every command fail are not read any more: the
/// commands answer as they do without them, and the error stream carries no
/// notice. A keyword of a profile is no longer translated: a source written
/// with it is lexed as written, and the parser reports it.
#[test]
fn a_source_is_read_as_written_whatever_file_lies_in_its_directory() {
    let dir = temp_dir("profile-file");
    // A program, and the same written with the keyword of the profile.
    let source = |keyword: &str| format!("{keyword} double(x)\n    x * 2\nprint(double(21))\n");
    let program = write(&dir, "main.az", &source("fn"));
    // A profile that once replaced `def` by `fn` and printed a note on the
    // error stream of every command.
    fs::write(
        dir.join("syntax.toml"),
        "version = 1\nenabled = true\nname = \"Python-style\"\ncanonical = false\n\n[keywords]\nfn = [\"def\"]\nlet = [\"var\"]\n",
    )
    .expect("the profile is written");
    // The program runs natively: `42`, the error stream empty. Without LLVM
    // `run` refuses and nothing runs; the two other commands answer the same
    // on both builds.
    let outcome = azroc(&dir, &["run", &program], &[], None);
    if NATIVE {
        assert_eq!(outcome.code, 0, "{outcome:?}");
        assert_eq!(outcome.stdout, "42\n", "{outcome:?}");
        assert!(outcome.stderr.is_empty(), "{outcome:?}");
    } else {
        assert_eq!(outcome.code, 1, "{outcome:?}");
        assert!(outcome.stdout.is_empty(), "{outcome:?}");
        assert_eq!(
            outcome.stderr,
            format!("{}{NEXT_STEP}", common::llvm()),
            "{outcome:?}"
        );
    }
    let cases = [
        (vec!["check", &program], format!("OK {program}\n")),
        (
            vec!["verify", &program],
            format!("OK {program} carries no verification obligation\n"),
        ),
    ];
    for (args, stdout) in cases {
        let outcome = azroc(&dir, &args, &[], None);
        assert_eq!(outcome.code, 0, "{args:?}: {outcome:?}");
        assert_eq!(outcome.stdout, stdout, "{args:?}: {outcome:?}");
        assert!(outcome.stderr.is_empty(), "{args:?}: {outcome:?}");
    }
    // `lex` and `ast` show the source as written, without a notice.
    for command in ["lex", "ast"] {
        let outcome = azroc(&dir, &[command, &program], &[], None);
        assert_eq!(outcome.code, 0, "{outcome:?}");
        assert!(!outcome.stdout.is_empty(), "{outcome:?}");
        assert!(outcome.stderr.is_empty(), "{outcome:?}");
    }

    // A profile of a version the loader did not support once made every
    // command fail: it is not read either.
    fs::write(
        dir.join("syntax.toml"),
        "version = 2\nenabled = true\nname = \"later\"\n",
    )
    .expect("the profile is written");
    let run = azroc(&dir, &["run", &program], &[], None);
    assert_eq!(run.code, i32::from(!NATIVE), "{run:?}");
    assert_eq!(run.stdout, if NATIVE { "42\n" } else { "" }, "{run:?}");
    for command in ["check", "lex"] {
        let outcome = azroc(&dir, &[command, &program], &[], None);
        assert_eq!(outcome.code, 0, "{command}: {outcome:?}");
        assert!(outcome.stderr.is_empty(), "{command}: {outcome:?}");
    }

    // A keyword of a profile is no longer translated: a source written with
    // the alias is lexed as written, and the parser reports it.
    let aliased = write(&dir, "aliased.az", &source("def"));
    let outcome = azroc(&dir, &["run", &aliased], &[], None);
    assert_eq!(outcome.code, 1, "{outcome:?}");
    assert!(outcome.stdout.is_empty(), "{outcome:?}");
    assert!(
        outcome.stderr.starts_with("error: parse error: ") && outcome.stderr.contains("`def`"),
        "{outcome:?}"
    );
    let _ = fs::remove_dir_all(&dir);
}
