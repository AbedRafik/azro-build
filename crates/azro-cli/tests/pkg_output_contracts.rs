//! The contracts of the output of the real `azro`, started with piped
//! streams from a copy of the program named `azro.exe`, as on Windows: the
//! results on the output stream, the diagnostics on the error stream, the
//! exit codes (0, 1 and 2 for a usage error), and one decision of color per
//! stream. Every test works in its own directory, with its own empty
//! directory of packages, and never touches the network. `azro run` is the
//! route of `azroc run` (slice R5): with the feature `llvm23-1` a program of
//! the subset runs natively and a file outside it is refused with its
//! construct; without the feature nothing runs (`LLVM_NOT_COMPILED_IN`).

mod common;

use common::{NEXT_STEP, outside};
use std::fs;
use std::io::Read;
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

/// One case: the arguments of the program and the variables of its environment.
type Case = (
    &'static [&'static str],
    &'static [(&'static str, &'static str)],
);

/// What one run of the program left on its streams, and how it ended.
#[derive(Debug)]
struct Outcome {
    code: i32,
    stdout: String,
    stderr: String,
}

/// A directory for one test: `home` holds an empty directory of packages
/// (the program reads `$HOME/.azro/packages`), `work` is where the commands
/// run and `bin` holds the copy of the program named `azro.exe`.
fn site(name: &str) -> PathBuf {
    let root = std::env::temp_dir().join(format!(
        "azro-pkg-output-contracts-{name}-{}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&root);
    fs::create_dir_all(root.join("home").join(".azro").join("packages"))
        .expect("the directory of the packages");
    fs::create_dir_all(root.join("work")).expect("the directory of the work");
    fs::create_dir_all(root.join("bin")).expect("the directory of the program");
    fs::copy(
        env!("CARGO_BIN_EXE_azro"),
        root.join("bin").join("azro.exe"),
    )
    .expect("the copy of the program");
    root
}

/// The directory of the packages of the test.
fn packages(root: &Path) -> PathBuf {
    root.join("home").join(".azro").join("packages")
}

/// `azro` with `args`, run as `azro.exe` in `cwd` with piped streams: the
/// home of the test is the home of the program, the variables of the color
/// are removed, then `env` sets them.
fn azro(root: &Path, cwd: &Path, args: &[&str], env: &[(&str, &str)]) -> Outcome {
    let mut command = Command::new(root.join("bin").join("azro.exe"));
    command
        .args(args)
        .current_dir(cwd)
        .env("HOME", root.join("home"))
        .env("USERPROFILE", root.join("home"))
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    for name in COLOR_VARIABLES {
        command.env_remove(name);
    }
    for (name, value) in env {
        command.env(name, value);
    }
    // Linux may answer `Text file busy` (ETXTBSY, 26) for an instant after
    // the copy of the program was written: the start is tried again.
    let mut child = loop {
        match command.spawn() {
            Ok(child) => break child,
            Err(error) if error.raw_os_error() == Some(26) => {
                std::thread::sleep(std::time::Duration::from_millis(50));
            }
            Err(error) => panic!("failed to spawn azro: {error}"),
        }
    };
    // Each pipe is read on its own thread, so the program never blocks on a
    // full one.
    let read = |mut pipe: Box<dyn Read + Send>| {
        thread::spawn(move || {
            let mut text = String::new();
            pipe.read_to_string(&mut text)
                .expect("read the output of azro");
            text
        })
    };
    let stdout = read(Box::new(child.stdout.take().expect("piped stdout")));
    let stderr = read(Box::new(child.stderr.take().expect("piped stderr")));
    let status = child.wait().expect("azro exits");
    // Clap names the program by its file, `azro.exe`: every contract is
    // written for the name the user types.
    Outcome {
        code: status.code().unwrap_or(-1),
        stdout: stdout
            .join()
            .expect("the reader of the output stream ends")
            .replace("azro.exe", "azro"),
        stderr: stderr
            .join()
            .expect("the reader of the error stream ends")
            .replace("azro.exe", "azro"),
    }
}

/// Writes `source` under `name` where the commands run.
fn write(root: &Path, name: &str, source: &str) {
    fs::write(root.join("work").join(name), source).expect("the file is written");
}

/// Whether the binary runs programs: the feature `llvm23-1`.
const NATIVE: bool = cfg!(feature = "llvm23-1");

/// `azro run <file>` of a program the native entry translates: `output` on
/// the output stream, exit 0, no notice. Without the feature nothing runs:
/// the refusal of the build and an empty output stream.
///
/// The program under test is a copy (`bin/azro.exe`), and the native entry
/// looks for the runtime static library next to the running executable: the
/// copy is given the library of the build through `AZRO_RUNTIME_STATICLIB`,
/// as the refusal of a program without it says.
fn runs_or_refused(root: &Path, work: &Path, file: &str, output: &str) {
    #[cfg(not(feature = "llvm23-1"))]
    let outcome = azro(root, work, &["run", file], &[]);
    #[cfg(feature = "llvm23-1")]
    let outcome = {
        let library = azro_codegen::link::locate_runtime_staticlib()
            .expect("the runtime static library of the build");
        azro(
            root,
            work,
            &["run", file],
            &[("AZRO_RUNTIME_STATICLIB", &library.display().to_string())],
        )
    };
    if NATIVE {
        assert_eq!(outcome.code, 0, "{outcome:?}");
        assert_eq!(outcome.stdout, output, "{outcome:?}");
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
}

#[test]
fn a_piped_stream_has_no_escape_sequence_whatever_the_environment() {
    // Every kind of answer: a help, a list, an empty search, a failure of a
    // package, of a file, a usage error, a guide.
    let cases: [Case; 10] = [
        (&["--help"], &[]),
        (&["list"], &[("CLICOLOR_FORCE", "1")]),
        (&["registry"], &[("FORCE_COLOR", "1")]),
        (&["search", "nomatch"], &[("COLORTERM", "truecolor")]),
        (&["native", "list"], &[("TERM", "xterm-256color")]),
        (
            &["info", "missing"],
            &[("CLICOLOR", "1"), ("TERM", "xterm")],
        ),
        (&["remove", "missing"], &[]),
        (&["run", "missing.az"], &[("FORCE_COLOR", "1")]),
        (&["--bogus"], &[("CLICOLOR_FORCE", "1")]),
        (&["upgrade"], &[("TERM", "xterm-256color")]),
    ];
    for (index, (args, env)) in cases.iter().enumerate() {
        let root = site(&format!("piped-{index}"));
        let outcome = azro(&root, &root.join("work"), args, env);
        assert!(!outcome.stdout.contains(ESCAPE), "{args:?}: {outcome:?}");
        assert!(!outcome.stderr.contains(ESCAPE), "{args:?}: {outcome:?}");
        let _ = fs::remove_dir_all(&root);
    }
}

#[test]
fn no_color_wins_and_color_always_is_obeyed_on_a_pipe() {
    let root = site("color");
    let work = root.join("work");
    // Piped, the sequences come only from `--color always`.
    let automatic = azro(&root, &work, &["list"], &[("CLICOLOR_FORCE", "1")]);
    assert!(!automatic.stdout.contains(ESCAPE), "{automatic:?}");
    let always = azro(&root, &work, &["--color", "always", "list"], &[]);
    assert_eq!(always.code, 0, "{always:?}");
    assert!(always.stdout.contains(ESCAPE), "{always:?}");
    // `NO_COLOR` wins over the argument, and `never` over the environment.
    let refused = azro(
        &root,
        &work,
        &["--color", "always", "list"],
        &[("NO_COLOR", "1")],
    );
    assert!(!refused.stdout.contains(ESCAPE), "{refused:?}");
    let never = azro(
        &root,
        &work,
        &["--color", "never", "list"],
        &[("CLICOLOR_FORCE", "1")],
    );
    assert!(!never.stdout.contains(ESCAPE), "{never:?}");
    // The argument is accepted before or after the command.
    let after = azro(&root, &work, &["list", "--color", "always"], &[]);
    assert!(after.stdout.contains(ESCAPE), "{after:?}");
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn a_usage_error_exits_2_with_its_diagnostic_on_the_error_stream_only() {
    let root = site("usage");
    let work = root.join("work");
    let cases = [
        (vec!["--bogus"], "azro --help"),
        (vec!["add", "--bogus"], "azro add --help"),
        // A command that left the program is a usage error, like an unknown option.
        (vec!["syntax", "info"], "azro --help"),
        (vec!["--color", "sometimes", "list"], "azro --help"),
    ];
    for (args, help) in cases {
        let outcome = azro(&root, &work, &args, &[]);
        assert_eq!(outcome.code, 2, "{args:?}: {outcome:?}");
        assert!(outcome.stdout.is_empty(), "{args:?}: {outcome:?}");
        assert!(
            outcome.stderr.starts_with("error:"),
            "{args:?}: {outcome:?}"
        );
        // The one next step names the help of the program, by the name the
        // user types, never the name of the file.
        assert!(
            outcome
                .stderr
                .ends_with(&format!("→ run `{help}` to read the usage\n")),
            "{args:?}: {outcome:?}"
        );
        assert_eq!(
            outcome.stderr.matches('→').count(),
            1,
            "{args:?}: {outcome:?}"
        );
        assert!(
            !outcome.stderr.contains("azro.exe"),
            "{args:?}: {outcome:?}"
        );
    }
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn a_package_not_installed_exits_1_with_what_where_the_cause_and_the_next_step() {
    let root = site("not-installed");
    let work = root.join("work");
    let cases = [vec!["info", "missing"], vec!["remove", "missing"]];
    for args in cases {
        let outcome = azro(&root, &work, &args, &[]);
        assert_eq!(outcome.code, 1, "{args:?}: {outcome:?}");
        assert!(outcome.stdout.is_empty(), "{args:?}: {outcome:?}");
        // A notice may come first on the error stream; the report follows.
        let lines: Vec<&str> = outcome.stderr.lines().collect();
        let first = lines
            .iter()
            .position(|line| line.starts_with("error: "))
            .expect("the report starts with error:");
        assert!(lines[first].contains("missing"), "{args:?}: {outcome:?}");
        assert_eq!(
            lines[first + 1],
            format!("  in {}", packages(&root).display()),
            "{args:?}: {outcome:?}"
        );
        // Where, the cause, then one next step that says how to get the
        // package.
        assert!(lines.len() >= first + 4, "{args:?}: {outcome:?}");
        assert!(
            lines
                .last()
                .is_some_and(|line| line.starts_with("  → run `azro"))
                && outcome.stderr.contains("azro add"),
            "{args:?}: {outcome:?}"
        );
        assert_eq!(
            outcome.stderr.matches('→').count(),
            1,
            "{args:?}: {outcome:?}"
        );
    }
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn a_missing_file_exits_1_with_what_where_and_the_next_step() {
    let root = site("missing-file");
    let work = root.join("work");
    let outcome = azro(&root, &work, &["run", "missing.az"], &[]);
    assert_eq!(outcome.code, 1, "{outcome:?}");
    assert!(outcome.stdout.is_empty(), "{outcome:?}");
    assert!(
        outcome.stderr.starts_with("error: ") && outcome.stderr.contains("missing.az"),
        "{outcome:?}"
    );
    assert!(
        outcome.stderr.ends_with(&format!(
            "→ check the name of the file and the current directory ({})\n",
            work.display()
        )),
        "{outcome:?}"
    );
    assert_eq!(outcome.stderr.matches('→').count(), 1, "{outcome:?}");
    // A directory where a file is expected has its own next step.
    fs::create_dir_all(work.join("a_directory")).expect("the directory is created");
    let outcome = azro(&root, &work, &["run", "a_directory"], &[]);
    assert_eq!(outcome.code, 1, "{outcome:?}");
    assert!(
        outcome
            .stderr
            .ends_with("→ give the path of a file: this path names a directory\n"),
        "{outcome:?}"
    );
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn a_result_is_on_the_output_stream_and_the_program_exits_0() {
    let root = site("result");
    let work = root.join("work");
    let cases = [
        (
            vec!["list"],
            "No packages installed.\nUse `azro add User/Lib` to install a package.\n",
        ),
        (
            vec!["native", "list"],
            "No native packages installed.\n\nTo create a native package:\n  azro new my_lib --template native\n",
        ),
    ];
    for (args, text) in cases {
        let outcome = azro(&root, &work, &args, &[]);
        assert_eq!(outcome.code, 0, "{args:?}: {outcome:?}");
        assert_eq!(outcome.stdout, text, "{args:?}: {outcome:?}");
        assert!(outcome.stderr.is_empty(), "{args:?}: {outcome:?}");
    }
    // An empty search is a result too.
    let outcome = azro(&root, &work, &["search", "nomatch"], &[]);
    assert_eq!(outcome.code, 0, "{outcome:?}");
    assert!(
        outcome
            .stdout
            .starts_with("No packages found matching 'nomatch'."),
        "{outcome:?}"
    );
    assert!(outcome.stderr.is_empty(), "{outcome:?}");
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn the_long_help_keeps_the_hints_of_add_and_the_help_lists_every_command() {
    let root = site("help");
    let work = root.join("work");
    let add = azro(&root, &work, &["add", "--help"], &[]);
    assert_eq!(add.code, 0, "{add:?}");
    assert!(add.stderr.is_empty(), "{add:?}");
    for hint in [
        "User/Lib",
        "https://github.com/User/Lib",
        "git:https://",
        "github:User/Lib",
        "azro add name",
    ] {
        assert!(add.stdout.contains(hint), "{hint}: {add:?}");
    }
    // Every command is listed, with the two options of the program.
    let help = azro(&root, &work, &["--help"], &[]);
    assert_eq!(help.code, 0, "{help:?}");
    for command in [
        "add", "remove", "update", "upgrade", "search", "list", "registry", "info", "new", "init",
        "verify", "publish", "native", "run",
    ] {
        assert!(help.stdout.contains(command), "{command}: {help:?}");
    }
    assert!(help.stdout.contains("--color"), "{help:?}");
    assert!(help.stdout.contains("--yes"), "{help:?}");
    // The templates of `new` and of `init` name `native`, and `verify` does
    // not promise an entry file to every package: a native one has none.
    for command in ["new", "init"] {
        let help = azro(&root, &work, &[command, "--help"], &[]);
        assert_eq!(help.code, 0, "{command}: {help:?}");
        assert!(
            help.stdout
                .contains("lib (default), app, minimal, or native"),
            "{command}: {help:?}"
        );
    }
    assert!(
        help.stdout.contains(
            "Verify a package: checks package.toml, then the entry file and the native library the package declares"
        ),
        "{help:?}"
    );
    assert!(!help.stdout.contains("entry file, and syntax"), "{help:?}");
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn a_name_the_package_system_refuses_stops_before_any_download() {
    let root = site("refused-name");
    let work = root.join("work");
    let outcome = azro(
        &root,
        &work,
        &["add", "--name", "bad/name", "User/Lib"],
        &[],
    );
    assert_eq!(outcome.code, 1, "{outcome:?}");
    assert!(outcome.stdout.is_empty(), "{outcome:?}");
    assert!(
        outcome.stderr.starts_with("error: package name"),
        "{outcome:?}"
    );
    assert!(
        outcome.stderr.contains("→ give another name"),
        "{outcome:?}"
    );
    // Nothing was installed: the directory of the packages is still empty.
    let installed = fs::read_dir(packages(&root))
        .expect("the directory of the packages")
        .count();
    assert_eq!(installed, 0);
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn run_reports_a_lexical_error_a_refused_name_and_a_program_like_azroc() {
    let root = site("run");
    let work = root.join("work");
    write(&root, "lex.az", "x = 1 $ 2\n");
    let outcome = azro(&root, &work, &["run", "lex.az"], &[]);
    assert_eq!(outcome.code, 1, "{outcome:?}");
    assert!(outcome.stdout.is_empty(), "{outcome:?}");
    assert!(outcome.stderr.contains("  in lex.az:1:"), "{outcome:?}");
    // The caret stands alone on its line, under the character.
    assert!(
        outcome
            .stderr
            .lines()
            .any(|line| line.trim_start().starts_with('^')),
        "{outcome:?}"
    );
    assert_eq!(outcome.stderr.matches('→').count(), 1, "{outcome:?}");
    // The next step of the lexer names the character and what to do of it.
    assert!(
        outcome
            .stderr
            .contains("→ remove or replace the character `$` under the caret"),
        "{outcome:?}"
    );

    // A name nothing defines: the native entry refuses the file with the
    // construct and its position, and nothing runs.
    write(&root, "runtime.az", "nope\n");
    let outcome = azro(&root, &work, &["run", "runtime.az"], &[]);
    assert_eq!(outcome.code, 1, "{outcome:?}");
    assert!(outcome.stdout.is_empty(), "{outcome:?}");
    let expected = if NATIVE {
        outside(
            "the top level of the file",
            "`nope`, which is neither a parameter nor a local of the function",
            "runtime.az",
            1,
            1,
        )
    } else {
        common::llvm()
    };
    assert!(outcome.stderr.starts_with(&expected), "{outcome:?}");
    assert!(outcome.stderr.ends_with(NEXT_STEP), "{outcome:?}");
    assert_eq!(outcome.stderr.matches('→').count(), 1, "{outcome:?}");

    // A program of the subset writes its result on the output stream.
    write(&root, "good.az", "print(1 + 1)\n");
    runs_or_refused(&root, &work, "good.az", "2\n");
    let _ = fs::remove_dir_all(&root);
}

/// The syntax profiles are retired: `azro run` reads a source as written,
/// whatever file lies in its directory. The file that once rewrote the
/// keywords of a source and the file that once stopped the command are not
/// read any more: the command answers as it does without them, and the error
/// stream carries no notice. A keyword of a profile is no longer translated:
/// a source written with it is lexed as written, and the parser reports it.
#[test]
fn run_reads_the_source_as_written_whatever_file_lies_in_its_directory() {
    let root = site("profile-file");
    let work = root.join("work");
    // A program, and the same written with the keyword of the profile.
    let source = |keyword: &str| format!("{keyword} double(x)\n    x * 2\nprint(double(21))\n");
    write(&root, "main.az", &source("fn"));
    // A profile that once replaced `def` by `fn` and printed a note.
    fs::write(
        work.join("syntax.toml"),
        "version = 1\nenabled = true\nname = \"Python-style\"\ncanonical = false\n\n[keywords]\nfn = [\"def\"]\nlet = [\"var\"]\n",
    )
    .expect("the profile is written");
    runs_or_refused(&root, &work, "main.az", "42\n");

    // A profile of a version the loader did not support once stopped the
    // command: it is not read either.
    fs::write(
        work.join("syntax.toml"),
        "version = 2\nenabled = true\nname = \"later\"\n",
    )
    .expect("the profile is written");
    runs_or_refused(&root, &work, "main.az", "42\n");

    // A keyword of a profile is no longer translated: a source written with
    // the alias is lexed as written, and the parser reports it.
    write(&root, "aliased.az", &source("def"));
    let outcome = azro(&root, &work, &["run", "aliased.az"], &[]);
    assert_eq!(outcome.code, 1, "{outcome:?}");
    assert!(outcome.stdout.is_empty(), "{outcome:?}");
    assert!(
        outcome.stderr.starts_with("error: parse error: ") && outcome.stderr.contains("`def`"),
        "{outcome:?}"
    );
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn verify_keeps_its_checks_on_the_output_stream_and_reports_the_failure_on_the_error_stream() {
    let root = site("verify");
    let work = root.join("work");
    // Outside a package: the check is a result, the verdict is a failure.
    let outcome = azro(&root, &work, &["verify"], &[]);
    assert_eq!(outcome.code, 1, "{outcome:?}");
    assert!(
        outcome.stdout.contains("package.toml — MISSING"),
        "{outcome:?}"
    );
    assert!(
        outcome
            .stderr
            .contains("error: package verification failed with 1 error(s)"),
        "{outcome:?}"
    );
    assert!(
        outcome.stderr.ends_with(
            "→ run `azro init` in this directory to create package.toml, then rerun `azro verify`\n"
        ),
        "{outcome:?}"
    );
    assert_eq!(outcome.stderr.matches('→').count(), 1, "{outcome:?}");

    // A package created by `azro new` passes the verification.
    let created = azro(&root, &work, &["new", "demo"], &[]);
    assert_eq!(created.code, 0, "{created:?}");
    // The error stream carries the notice of the work, nothing else.
    assert!(
        created
            .stderr
            .starts_with("note: creating the new package 'demo'"),
        "{created:?}"
    );
    assert!(!created.stderr.contains("error:"), "{created:?}");
    assert!(
        created
            .stdout
            .contains("package 'demo' created successfully!"),
        "{created:?}"
    );
    // A library has a source entry: the steps run it and verify the package,
    // and the file to edit first is that entry.
    assert!(created.stdout.contains("azro run lib.az"), "{created:?}");
    assert!(
        created
            .stdout
            .contains("Edit lib.az to start writing your package."),
        "{created:?}"
    );
    assert!(!created.stdout.contains("azro run main.az"), "{created:?}");
    let verified = azro(&root, &work.join("demo"), &["verify"], &[]);
    assert_eq!(verified.code, 0, "{verified:?}");
    // The error stream carries the notice of the work, no failure.
    assert!(
        verified.stderr.starts_with("note: verifying"),
        "{verified:?}"
    );
    assert!(!verified.stderr.contains("error:"), "{verified:?}");
    assert!(
        verified.stdout.contains("package.toml — valid"),
        "{verified:?}"
    );
    assert!(
        verified.stdout.contains("entry file parses — OK"),
        "{verified:?}"
    );
    // The same name twice is a failure that says where and what to do.
    let twice = azro(&root, &work, &["new", "demo"], &[]);
    assert_eq!(twice.code, 1, "{twice:?}");
    assert!(twice.stderr.contains("already exists"), "{twice:?}");
    assert!(
        twice.stderr.contains(&format!("  in {}", work.display())),
        "{twice:?}"
    );
    assert_eq!(twice.stderr.matches('→').count(), 1, "{twice:?}");
    let _ = fs::remove_dir_all(&root);
}

/// The names of the entries of the directory `dir`, sorted.
fn names_in(dir: &Path) -> Vec<String> {
    let mut names = fs::read_dir(dir)
        .expect("the directory is read")
        .map(|entry| {
            entry
                .expect("an entry")
                .file_name()
                .to_string_lossy()
                .to_string()
        })
        .collect::<Vec<_>>();
    names.sort();
    names
}

#[test]
fn the_native_template_writes_a_package_that_names_no_loader() {
    let root = site("new-native");
    let work = root.join("work");
    let created = azro(&root, &work, &["new", "demo", "--template", "native"], &[]);
    assert_eq!(created.code, 0, "{created:?}");
    assert!(
        created
            .stdout
            .contains("package 'demo' created successfully!"),
        "{created:?}"
    );
    // The steps printed after the creation are those of a native package: no
    // program of it runs, since it has no Azro source entry.
    for command in ["azro native build", "azro verify", "azro native list"] {
        assert!(created.stdout.contains(command), "{command}: {created:?}");
    }
    assert!(!created.stdout.contains("azro run"), "{created:?}");
    assert!(!created.stdout.contains("lib.az"), "{created:?}");
    assert!(
        created
            .stdout
            .contains("Edit native/src/lib.rs to start writing your package."),
        "{created:?}"
    );

    // `azro init` prints the same steps in a directory which holds a package.
    let directory = root.join("initialized");
    fs::create_dir_all(&directory).expect("the directory of the package");
    let initialized = azro(&root, &directory, &["init", "--template", "native"], &[]);
    assert_eq!(initialized.code, 0, "{initialized:?}");
    for command in ["azro native build", "azro verify", "azro native list"] {
        assert!(
            initialized.stdout.contains(command),
            "{command}: {initialized:?}"
        );
    }
    assert!(!initialized.stdout.contains("azro run"), "{initialized:?}");

    // The layout of the README: a native package has no Azro wrapper, under
    // any name, and one Rust crate.
    let package = work.join("demo");
    assert_eq!(
        names_in(&package),
        [".gitignore", "README.md", "native", "package.toml"],
        "the entries of the package"
    );
    assert_eq!(
        names_in(&package.join("native")),
        [".gitignore", "Cargo.toml", "src"],
        "the entries of the crate"
    );
    assert_eq!(names_in(&package.join("native").join("src")), ["lib.rs"]);

    // No file names a loader, the interpreter, or a usage which does not
    // exist.
    let files = [
        "package.toml",
        "README.md",
        ".gitignore",
        "native/Cargo.toml",
        "native/src/lib.rs",
        "native/.gitignore",
    ];
    for file in files {
        let text = fs::read_to_string(package.join(file)).expect("a file of the template");
        let lower = text.to_lowercase();
        for stale in [
            "loader",
            "interpreter",
            "azro run",
            "native load",
            "import demo",
            "/path/to/",
            "azro-pkg",
        ] {
            assert!(!lower.contains(stale), "{file} names {stale:?}: {text}");
        }
    }

    // The README describes the two commands of a native package and says
    // that loading one into a program is not available.
    let readme = fs::read_to_string(package.join("README.md")).expect("the README");
    assert!(readme.contains("azro native build\n"), "{readme}");
    assert!(readme.contains("azro native list\n"), "{readme}");
    assert!(
        readme.contains(
            "Loading a native module into a program is not available until the Native\nExtension is redesigned"
        ),
        "{readme}"
    );

    // The manifest is that of a native package without a source entry: the
    // library of the package tool reads it as such.
    let manifest = fs::read_to_string(package.join("package.toml")).expect("the manifest");
    let meta = azro_pkg::parse_package_toml(&manifest).expect("the manifest is valid");
    assert_eq!(meta.name, "demo");
    assert_eq!(meta.kind, azro_pkg::PackageKind::Native);
    assert_eq!(meta.entry, "");
    assert_eq!(meta.native.entry_symbol, "azro_native_register");
    let cargo = fs::read_to_string(package.join("native").join("Cargo.toml"))
        .expect("the manifest of the crate");
    assert!(cargo.contains("crate-type = [\"cdylib\"]"), "{cargo}");

    // The check of the package before the build: no wrapper to parse, the
    // crate is there, the library is not, and the next step builds it.
    let verified = azro(&root, &package, &["verify"], &[]);
    assert_eq!(verified.code, 1, "{verified:?}");
    assert!(
        verified
            .stdout
            .contains("native-only package — no Azro source wrapper declared"),
        "{verified:?}"
    );
    assert!(
        verified.stdout.contains("native/Cargo.toml — valid"),
        "{verified:?}"
    );
    assert!(
        verified
            .stdout
            .contains("native library — invalid or missing"),
        "{verified:?}"
    );
    assert!(
        verified.stdout.contains("azro native build"),
        "{verified:?}"
    );
    assert_eq!(verified.stderr.matches('→').count(), 1, "{verified:?}");
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn the_steps_of_a_new_package_name_the_entry_file_of_its_template() {
    let root = site("new-app");
    let work = root.join("work");
    // An application: its entry is `main.az`, which `azro run` runs.
    let created = azro(&root, &work, &["new", "demo", "--template", "app"], &[]);
    assert_eq!(created.code, 0, "{created:?}");
    assert!(created.stdout.contains("azro run main.az"), "{created:?}");
    assert!(!created.stdout.contains("azro run lib.az"), "{created:?}");
    assert!(
        created
            .stdout
            .contains("Edit main.az to start writing your package."),
        "{created:?}"
    );
    assert!(!created.stdout.contains("azro native build"), "{created:?}");
    assert!(work.join("demo").join("main.az").is_file());
    // A minimal library: its entry is `lib.az`.
    let minimal = azro(
        &root,
        &work,
        &["new", "small", "--template", "minimal"],
        &[],
    );
    assert_eq!(minimal.code, 0, "{minimal:?}");
    assert!(minimal.stdout.contains("azro run lib.az"), "{minimal:?}");
    // `azro init` in a directory names the entry of the default template.
    let directory = root.join("initialized");
    fs::create_dir_all(&directory).expect("the directory of the package");
    let initialized = azro(&root, &directory, &["init"], &[]);
    assert_eq!(initialized.code, 0, "{initialized:?}");
    assert!(
        initialized.stdout.contains("azro run lib.az"),
        "{initialized:?}"
    );
    let _ = fs::remove_dir_all(&root);
}

/// A package installed by the library under the directory of the packages of
/// the test, without Git: its record holds the digest of its content and no
/// commit. The result is its directory.
fn installed(root: &Path, name: &str) -> PathBuf {
    let package = packages(root).join(name);
    fs::create_dir_all(&package).expect("the directory of the package");
    fs::write(
        package.join("package.toml"),
        format!(
            "name = \"{name}\"\nversion = \"0.1.0\"\ndescription = \"a package of the tests\"\nentry = \"lib.az\"\n"
        ),
    )
    .expect("the manifest is written");
    fs::write(
        package.join("lib.az"),
        "fn value()\n    1\n\nexport value\n",
    )
    .expect("the library is written");
    let source = format!("https://example.invalid/{name}.git");
    let message =
        azro_pkg::install_cloned_package_in(&packages(root), name, &source).expect("installed");
    assert!(message.starts_with("installed"), "{message}");
    package
}

#[test]
fn update_without_packages_is_a_result_with_an_empty_error_stream() {
    // Nothing to recover and nothing to update: the two lines of the result,
    // no note.
    let root = site("update-empty");
    let work = root.join("work");
    let outcome = azro(&root, &work, &["update"], &[]);
    assert_eq!(outcome.code, 0, "{outcome:?}");
    assert_eq!(
        outcome.stdout, "No packages installed.\nUse `azro add User/Lib` to install a package.\n",
        "{outcome:?}"
    );
    assert!(outcome.stderr.is_empty(), "{outcome:?}");
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn a_recovered_update_is_one_note_on_the_error_stream_and_the_result_follows() {
    for (label, args) in [("list", vec!["list"]), ("info", vec!["info", "kept"])] {
        let root = site(&format!("recovered-update-{label}"));
        let work = root.join("work");
        installed(&root, "kept");
        // The update was interrupted after the swap: the journal is written and
        // the package is in its backup.
        azro_pkg::begin_update_in(&packages(&root), "kept").expect("the update begins");
        let outcome = azro(&root, &work, &args, &[]);
        assert_eq!(outcome.code, 0, "{label}: {outcome:?}");
        // The package, what was found and what was done, in one note.
        let lines: Vec<&str> = outcome.stderr.lines().collect();
        assert_eq!(lines.len(), 1, "{label}: {outcome:?}");
        assert!(
            lines[0].starts_with(
                "note: recovered the update of package 'kept' which was interrupted: the new version was not installed; the previous one was put back"
            ),
            "{label}: {outcome:?}"
        );
        // The result names the package.
        assert!(outcome.stdout.contains("kept"), "{label}: {outcome:?}");
        // Nothing is left to recover: the next command says nothing.
        let again = azro(&root, &work, &["list"], &[]);
        assert_eq!(again.code, 0, "{label}: {again:?}");
        assert!(again.stderr.is_empty(), "{label}: {again:?}");
        let _ = fs::remove_dir_all(&root);
    }
}

#[test]
fn info_distinguishes_verified_a_mismatch_and_the_absence_of_a_record() {
    let root = site("integrity");
    let work = root.join("work");
    let package = installed(&root, "alpha");

    // Verified: the source, the commit and the digest of the record, then the
    // result, and the exit code 0.
    let verified = azro(&root, &work, &["info", "alpha"], &[]);
    assert_eq!(verified.code, 0, "{verified:?}");
    assert!(verified.stderr.is_empty(), "{verified:?}");
    for line in [
        "  source:      https://example.invalid/alpha.git\n",
        "  commit:      (not recorded)\n",
        "  digest:      sha256:",
        "  integrity:   verified\n",
    ] {
        assert!(verified.stdout.contains(line), "{line:?}: {verified:?}");
    }

    // No record, for a package installed before the record existed: said
    // plainly, with one note, and the exit code 0.
    fs::remove_file(package.join(azro_pkg::INSTALL_RECORD_FILE)).expect("the record is removed");
    let absent = azro(&root, &work, &["info", "alpha"], &[]);
    assert_eq!(absent.code, 0, "{absent:?}");
    assert!(
        absent
            .stdout
            .contains("  integrity:   no record of the installation\n"),
        "{absent:?}"
    );
    assert!(
        absent
            .stderr
            .starts_with("note: package 'alpha' was installed before its content was recorded")
            && absent.stderr.lines().count() == 1,
        "{absent:?}"
    );

    // A record again, then one file of the package changes: the digest
    // recorded and the digest found, and the exit code 1.
    azro_pkg::install_cloned_package_in(
        &packages(&root),
        "alpha",
        "https://example.invalid/alpha.git",
    )
    .expect("the record is written again");
    fs::write(
        package.join("lib.az"),
        "fn value()\n    2\n\nexport value\n",
    )
    .expect("the library is changed");
    let mismatch = azro(&root, &work, &["info", "alpha"], &[]);
    assert_eq!(mismatch.code, 1, "{mismatch:?}");
    assert!(
        mismatch.stdout.contains("  integrity:   mismatch\n"),
        "{mismatch:?}"
    );
    assert_eq!(
        mismatch
            .stdout
            .lines()
            .filter(|line| line.starts_with("  digest:      sha256:"))
            .count(),
        2,
        "{mismatch:?}"
    );
    assert!(
        mismatch.stderr.starts_with(
            "error: the content of package 'alpha' differs from its record: expected digest sha256:"
        ),
        "{mismatch:?}"
    );
    assert!(
        mismatch.stderr.contains(&format!(
            "\n  in {}\n",
            fs::canonicalize(&package).expect("the package").display()
        )),
        "{mismatch:?}"
    );
    assert_eq!(mismatch.stderr.matches('→').count(), 1, "{mismatch:?}");
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn info_of_a_record_which_cannot_be_read_exits_1_with_the_report() {
    // The record of an older azro held the address of the repository only:
    // the library cannot read it, so the content cannot be verified. Like a
    // mismatch, that is a failure of the verification (decision of the owner
    // of 2026-12-26), never a plain note.
    let root = site("old-record");
    let work = root.join("work");
    let package = installed(&root, "alpha");
    fs::write(
        package.join(azro_pkg::INSTALL_RECORD_FILE),
        "https://example.invalid/alpha.git\n",
    )
    .expect("the record of an older azro is written");
    let outcome = azro(&root, &work, &["info", "alpha"], &[]);
    assert_eq!(outcome.code, 1, "{outcome:?}");
    assert!(
        outcome
            .stdout
            .contains("  integrity:   no record which can be read\n"),
        "{outcome:?}"
    );
    assert!(!outcome.stdout.contains("verified"), "{outcome:?}");
    // What, where, the likely cause and one next step; no note.
    assert!(
        outcome.stderr.starts_with(
            "error: the record of the installation of package 'alpha' cannot be read at "
        ),
        "{outcome:?}"
    );
    let record = fs::canonicalize(&package)
        .expect("the package")
        .join(azro_pkg::INSTALL_RECORD_FILE);
    assert!(
        outcome
            .stderr
            .contains(&format!("\n  in {}\n", record.display())),
        "{outcome:?}"
    );
    assert_eq!(outcome.stderr.matches('→').count(), 1, "{outcome:?}");
    assert!(
        outcome
            .stderr
            .lines()
            .last()
            .is_some_and(|line| line.starts_with("  → ") && line.contains("azro add")),
        "{outcome:?}"
    );
    assert!(!outcome.stderr.contains("note:"), "{outcome:?}");
    let _ = fs::remove_dir_all(&root);
}

// =========================================================================
// The exit codes of the commands of the packages: 0 on success, 1 when an
// item fails, 2 on a usage error
// =========================================================================

/// Run Git in `directory` with an identity of test, without the configuration
/// of the user and of the system, and without a prompt.
fn git(root: &Path, directory: &Path, arguments: &[&str]) -> String {
    let null_device = if cfg!(windows) { "NUL" } else { "/dev/null" };
    let output = Command::new("git")
        .args([
            "-c",
            "user.name=Pkg Test",
            "-c",
            "user.email=pkg-test@example.invalid",
            "-c",
            "commit.gpgsign=false",
        ])
        .args(arguments)
        .current_dir(directory)
        .env("HOME", root.join("home"))
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .env("GIT_CONFIG_GLOBAL", null_device)
        .env("GIT_TERMINAL_PROMPT", "0")
        .output()
        .expect("git runs");
    assert!(
        output.status.success(),
        "git {arguments:?} failed: {}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout)
        .expect("git answers UTF-8")
        .trim()
        .to_owned()
}

/// A local repository with the package `name`, whose library returns `1`, made
/// with `git init` in `directory` of the site. The result is its path.
fn local_repository(root: &Path, directory: &str, name: &str) -> PathBuf {
    let repository = root.join(directory);
    fs::create_dir_all(&repository).expect("the repository is created");
    git(root, &repository, &["init", "--quiet", "."]);
    fs::write(
        repository.join("package.toml"),
        format!(
            "name = \"{name}\"\nversion = \"0.1.0\"\ndescription = \"a package of the tests\"\nentry = \"lib.az\"\n"
        ),
    )
    .expect("the manifest is written");
    fs::write(
        repository.join("lib.az"),
        "fn value()\n    1\n\nexport value\n",
    )
    .expect("the library is written");
    git(root, &repository, &["add", "--all"]);
    git(
        root,
        &repository,
        &["commit", "--quiet", "--message", "one"],
    );
    repository
}

/// A local repository with the package `name` whose manifest declares a
/// native extension of `kind` (`native`, without an Azro source entry, or
/// `hybrid`, with one), made with `git init` in `directory` of the site. The
/// result is its path.
fn native_repository(root: &Path, directory: &str, name: &str, kind: &str) -> PathBuf {
    let repository = root.join(directory);
    fs::create_dir_all(&repository).expect("the repository is created");
    git(root, &repository, &["init", "--quiet", "."]);
    let entry = if kind == "hybrid" {
        "entry = \"lib.az\"\n"
    } else {
        ""
    };
    fs::write(
        repository.join("package.toml"),
        format!(
            "name = \"{name}\"\nversion = \"0.1.0\"\ndescription = \"a package of the tests\"\nkind = \"{kind}\"\n{entry}\n[native]\nentry_symbol = \"azro_native_register\"\n"
        ),
    )
    .expect("the manifest is written");
    if kind == "hybrid" {
        fs::write(repository.join("lib.az"), "fn value()\n    1\n").expect("the entry is written");
    }
    git(root, &repository, &["add", "--all"]);
    git(
        root,
        &repository,
        &["commit", "--quiet", "--message", "one"],
    );
    repository
}

/// Add to `repository` a commit whose library returns `value`; the result is
/// the identifier of that commit.
fn commit(root: &Path, repository: &Path, value: &str) -> String {
    fs::write(
        repository.join("lib.az"),
        format!("fn value()\n    {value}\n\nexport value\n"),
    )
    .expect("the library is written");
    git(root, repository, &["add", "--all"]);
    git(
        root,
        repository,
        &["commit", "--quiet", "--message", "next"],
    );
    git(root, repository, &["rev-parse", "--verify", "HEAD"])
}

/// Install `name` from a clone of the local `repository`, with `source` as
/// the source its record names.
fn install_from_local_clone(root: &Path, repository: &Path, name: &str, source: &str) {
    git(
        root,
        root,
        &[
            "clone",
            "--quiet",
            "--",
            &repository.to_string_lossy(),
            &packages(root).join(name).to_string_lossy(),
        ],
    );
    let message = azro_pkg::install_cloned_package_in(&packages(root), name, source)
        .expect("the package is installed");
    assert!(message.starts_with("installed"), "{message}");
}

/// The names of the entries of the directory of the packages, sorted.
fn entries(root: &Path) -> Vec<String> {
    let mut names: Vec<String> = fs::read_dir(packages(root))
        .expect("the directory of the packages")
        .map(|entry| {
            entry
                .expect("an entry")
                .file_name()
                .to_string_lossy()
                .into_owned()
        })
        .collect();
    names.sort();
    names
}

#[test]
fn update_exits_0_when_every_package_is_updated_from_its_repository() {
    let root = site("update-all");
    let work = root.join("work");
    // Two packages installed from two local repositories made with `git init`;
    // each repository then receives a new commit.
    let alpha = local_repository(&root, "alpha-repository", "alpha");
    let beta = local_repository(&root, "beta-repository", "beta");
    let alpha_source = alpha.to_string_lossy().into_owned();
    let beta_source = beta.to_string_lossy().into_owned();
    install_from_local_clone(&root, &alpha, "alpha", &alpha_source);
    install_from_local_clone(&root, &beta, "beta", &beta_source);
    let alpha_next = commit(&root, &alpha, "2");
    let beta_next = commit(&root, &beta, "2");

    let outcome = azro(&root, &work, &["update"], &[]);
    assert_eq!(outcome.code, 0, "{outcome:?}");
    assert!(
        outcome.stdout.ends_with("✓ 2 updated, 0 failed\n"),
        "{outcome:?}"
    );
    assert_eq!(
        outcome.stdout.matches(" updated\n").count(),
        2,
        "{outcome:?}"
    );
    // Only the notice of the work comes on the error stream: no report.
    assert_eq!(
        outcome.stderr, "note: updating 2 package(s)...\n",
        "{outcome:?}"
    );
    // The new versions are in place and verify; nothing of the transactions
    // remains.
    assert_eq!(entries(&root), vec!["alpha".to_owned(), "beta".to_owned()]);
    for (name, next) in [("alpha", alpha_next), ("beta", beta_next)] {
        let info = azro(&root, &work, &["info", name], &[]);
        assert_eq!(info.code, 0, "{name}: {info:?}");
        assert!(
            info.stdout.contains(&format!("  commit:      {next}\n")),
            "{name}: {info:?}"
        );
        assert!(
            info.stdout.contains("  integrity:   verified\n"),
            "{name}: {info:?}"
        );
        assert!(info.stderr.is_empty(), "{name}: {info:?}");
    }
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn update_exits_1_when_one_package_fails_and_the_other_is_updated() {
    let root = site("update-one-fails");
    let work = root.join("work");
    let alpha = local_repository(&root, "alpha-repository", "alpha");
    install_from_local_clone(&root, &alpha, "alpha", &alpha.to_string_lossy());
    let alpha_next = commit(&root, &alpha, "2");
    // The source of `broken` names a local repository which does not exist.
    let broken = local_repository(&root, "broken-repository", "broken");
    let missing = format!("git:{}", root.join("missing-repository").display());
    install_from_local_clone(&root, &broken, "broken", &missing);

    let outcome = azro(&root, &work, &["update"], &[]);
    assert_eq!(outcome.code, 1, "{outcome:?}");
    assert!(
        outcome.stdout.ends_with("✗ 1 updated, 1 failed\n"),
        "{outcome:?}"
    );
    assert!(
        outcome
            .stdout
            .contains("  • broken... failed update failed; the previous package is restored: "),
        "{outcome:?}"
    );
    // The report on the error stream is that of the failure, after the notice.
    let lines: Vec<&str> = outcome.stderr.lines().collect();
    assert_eq!(lines[0], "note: updating 2 package(s)...", "{outcome:?}");
    assert!(
        lines[1].starts_with(&format!(
            "error: the update of package 'broken' failed: local repository {missing} (in "
        )),
        "{outcome:?}"
    );
    assert_eq!(outcome.stderr.matches("error:").count(), 1, "{outcome:?}");
    assert_eq!(outcome.stderr.matches('→').count(), 1, "{outcome:?}");
    // The package which failed is whole, with its previous content.
    let info = azro(&root, &work, &["info", "broken"], &[]);
    assert_eq!(info.code, 0, "{info:?}");
    assert!(
        info.stdout.contains("  integrity:   verified\n"),
        "{info:?}"
    );
    // The other one has its new version.
    let info = azro(&root, &work, &["info", "alpha"], &[]);
    assert_eq!(info.code, 0, "{info:?}");
    assert!(
        info.stdout
            .contains(&format!("  commit:      {alpha_next}\n")),
        "{info:?}"
    );
    assert_eq!(
        entries(&root),
        vec!["alpha".to_owned(), "broken".to_owned()]
    );
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn update_warns_for_a_native_package_as_add_does() {
    for kind in ["native", "hybrid"] {
        let root = site(&format!("update-{kind}"));
        let work = root.join("work");
        let repository = native_repository(&root, "repository", "demo", kind);
        install_from_local_clone(&root, &repository, "demo", &repository.to_string_lossy());
        let outcome = azro(&root, &work, &["update"], &[]);
        assert_eq!(outcome.code, 0, "{outcome:?}");
        assert!(
            outcome.stdout.ends_with("✓ 1 updated, 0 failed\n"),
            "{outcome:?}"
        );
        // The notice of the work, then the warning `azro add` prints for the
        // package: the installation built no library. No failure.
        let lines: Vec<&str> = outcome.stderr.lines().collect();
        assert_eq!(lines.len(), 2, "{outcome:?}");
        assert_eq!(lines[0], "note: updating 1 package(s)...", "{outcome:?}");
        assert!(
            lines[1].starts_with(&format!(
                "warning: 'demo' is a native package (kind = {kind}): the installation built no library, and loading a native module into a program is not available until the Native Extension is redesigned"
            )),
            "{outcome:?}"
        );
        assert!(!outcome.stderr.contains("error:"), "{outcome:?}");
        let _ = fs::remove_dir_all(&root);
    }
}

#[test]
fn the_commands_of_the_packages_exit_2_on_a_usage_error() {
    let root = site("usage-of-the-packages");
    let work = root.join("work");
    let cases = [
        vec!["list", "unexpected"],
        vec!["add"],
        vec!["add", "one", "two"],
        vec!["remove"],
        vec!["update", "unexpected"],
        vec!["info"],
    ];
    for args in cases {
        let outcome = azro(&root, &work, &args, &[]);
        assert_eq!(outcome.code, 2, "{args:?}: {outcome:?}");
        assert!(outcome.stdout.is_empty(), "{args:?}: {outcome:?}");
        assert!(
            outcome.stderr.starts_with("error:"),
            "{args:?}: {outcome:?}"
        );
    }
    assert_eq!(entries(&root), Vec::<String>::new());
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn remove_exits_0_and_the_package_is_gone() {
    let root = site("remove");
    let work = root.join("work");
    installed(&root, "kept");
    let outcome = azro(&root, &work, &["remove", "kept"], &[]);
    assert_eq!(outcome.code, 0, "{outcome:?}");
    assert_eq!(outcome.stdout, "✓ removed kept\n", "{outcome:?}");
    assert_eq!(outcome.stderr, "note: removing 'kept'...\n", "{outcome:?}");
    assert_eq!(entries(&root), Vec::<String>::new());
    // Once removed, the package is no longer installed.
    let info = azro(&root, &work, &["info", "kept"], &[]);
    assert_eq!(info.code, 1, "{info:?}");
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn publish_outside_a_package_exits_1_with_its_report() {
    // Kept by decision of the owner (2026-12-26).
    let root = site("publish");
    let work = root.join("work");
    let outcome = azro(&root, &work, &["publish"], &[]);
    assert_eq!(outcome.code, 1, "{outcome:?}");
    assert!(
        outcome.stderr.starts_with(
            "error: cannot publish: package.toml is missing in the current directory\n"
        ),
        "{outcome:?}"
    );
    assert_eq!(outcome.stderr.matches('→').count(), 1, "{outcome:?}");
    let _ = fs::remove_dir_all(&root);
}

#[test]
fn info_of_a_package_whose_manifest_cannot_be_read_warns_and_exits_0() {
    // Kept by decision of the owner (2026-12-26): the manifest cannot be read,
    // but the content is the one which was recorded, so the exit code is 0.
    let root = site("unreadable-manifest");
    let work = root.join("work");
    let package = installed(&root, "alpha");
    fs::write(package.join("package.toml"), "name = \"unterminated\n")
        .expect("the manifest is damaged");
    // The record is written again for the content as it is now.
    let digest = azro_pkg::content_digest(&package).expect("the digest");
    fs::write(
        package.join(azro_pkg::INSTALL_RECORD_FILE),
        azro_pkg::InstallRecord {
            source: "https://example.invalid/alpha.git".to_owned(),
            commit: None,
            digest,
        }
        .to_text(),
    )
    .expect("the record is written again");
    let outcome = azro(&root, &work, &["info", "alpha"], &[]);
    assert_eq!(outcome.code, 0, "{outcome:?}");
    assert!(
        outcome.stderr.starts_with(
            "warning: package 'alpha' is installed, but its package.toml cannot be read: "
        ),
        "{outcome:?}"
    );
    assert!(!outcome.stderr.contains("error:"), "{outcome:?}");
    assert!(
        outcome.stdout.contains("  integrity:   verified\n"),
        "{outcome:?}"
    );
    let _ = fs::remove_dir_all(&root);
}
