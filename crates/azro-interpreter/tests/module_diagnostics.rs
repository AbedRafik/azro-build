//! A module that the lexer or the parser rejects keeps the kind of its error (card AZ-0050).
//!
//! `load_module` used to wrap every message of the loading of a module in a type error, and
//! the message held the kind twice, so a module with a syntax error was reported as
//! `type error: parse error in ./m.az: parse error: ...`.

use std::path::PathBuf;

use azro_interpreter::{Interpreter, RuntimeError};

/// The module `a = 1` then `if a > 0`: the parser expects an indented block.
const BAD_MODULE: &str = "a = 1\nif a > 0\n";
const BAD_MODULE_TEXT: &str = "3:1: expected indented block, got Eof";

/// The module `a = 1 $ 2`: the lexer rejects `$`.
const BAD_LEX_MODULE: &str = "a = 1 $ 2\n";
const BAD_LEX_MODULE_TEXT: &str = "1:7: unexpected character `$`";

#[test]
fn a_module_that_does_not_parse_keeps_the_kind_of_its_error() {
    // A directory of the modules of its own, reached through the directory of the script:
    // the interpreter looks in the working directory first.
    let dir = std::env::temp_dir().join(format!("azro-az0050-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create the directory of the modules");
    let dir: PathBuf = dir
        .canonicalize()
        .expect("resolve the directory of the modules");
    let cases = [
        ("az0050_badmod", BAD_MODULE, "parse error", BAD_MODULE_TEXT),
        (
            "az0050_badlex",
            BAD_LEX_MODULE,
            "lex error",
            BAD_LEX_MODULE_TEXT,
        ),
    ];
    for (name, source, kind, text) in cases {
        let path = dir.join(format!("{name}.az"));
        std::fs::write(&path, source).expect("write the module");
        let program = azro_parser::parse(&format!("import {name}")).expect("the program parses");
        let mut interpreter = Interpreter::new();
        interpreter.script_dir = Some(dir.clone());
        let error = interpreter
            .exec_module(&program)
            .expect_err("the module must fail to load");
        assert!(
            matches!(error, RuntimeError::SyntaxError { .. }),
            "{name}: the error was {error:?}"
        );
        assert_eq!(
            error.to_string(),
            format!("{kind} in {}: {text}", path.display()),
            "{name}: the diagnostic"
        );
    }
    std::fs::remove_dir_all(&dir).expect("remove the directory of the modules");
}
