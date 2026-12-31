//! The print name in the static descriptors of a function value (AZ-0187):
//! the descriptor of a nested function carries its source name, that of a
//! function of the file its name and that of a lambda none, a null pointer
//! and zero. Before, every descriptor ended with `env` alone and a nested
//! function printed its module name, `<function <fn inner L:C>>`.

#![cfg(feature = "llvm23-1")]

mod common;

use std::sync::Mutex;

use azro_codegen::compile_source;
use common::source;

static LLVM: Mutex<()> = Mutex::new(());

fn lock() -> std::sync::MutexGuard<'static, ()> {
    LLVM.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// The lowered text before the pipeline of the program `source`, named
/// `tag`.
fn lowered(source: &str, tag: &str) -> String {
    let options = source::options(tag);
    let compiled = compile_source(source, tag, &options)
        .unwrap_or_else(|error| panic!("{tag}: the source does not compile: {error}"));
    let text = compiled.ir_before;
    let _ = std::fs::remove_dir_all(&options.out_dir);
    text
}

/// The initializer of the static descriptor of the function whose module
/// name has `name_len` bytes, with the text of the global its print name
/// names, when it names one.
fn descriptor(text: &str, name_len: usize) -> (String, Option<String>) {
    let line = text
        .lines()
        .find(|line| {
            line.starts_with("@azro.fn_desc.") && line.contains(&format!(", i64 {name_len}, i64"))
        })
        .unwrap_or_else(|| panic!("no descriptor of a name of {name_len} bytes:\n{text}"));
    let initializer = line
        .split_once("constant ")
        .map_or(line, |(_, rest)| rest)
        .trim_end()
        .to_owned();
    let print = line.rsplit_once(", ptr @").map(|(before, global)| {
        let global = global.split(", ").next().unwrap_or_default();
        let defined = text
            .lines()
            .find(|candidate| candidate.starts_with(&format!("@{global} = ")))
            .unwrap_or_else(|| panic!("the global {global} of the print name:\n{text}"));
        assert!(
            before.ends_with("ptr null"),
            "{line}: the print name follows `env`:\n{text}"
        );
        defined.split_once("c\"").map_or_else(
            || Some(String::new()),
            |(_, rest)| Some(rest.trim_end_matches("\"").to_owned()),
        )
    });
    (initializer, print)
}

/// A nested function, a function of the file and a lambda: the descriptor
/// of the first two carries their source name as a static string, `inner`
/// with its five bytes and `f` with its one, and the descriptor of the
/// lambda ends with no name, a null pointer and zero.
#[test]
fn the_descriptor_of_a_fn_carries_its_source_name_and_that_of_a_lambda_none() {
    let _guard = lock();
    let text = lowered(
        "fn f(x)\n    return x + 1\nfn outer()\n    fn inner(x)\n        return x + 2\n    ? inner\n\
         ? f\n? x => x + 3\n",
        "function_print_names",
    );
    assert_eq!(
        text.lines()
            .filter(|line| line.starts_with("@azro.fn_desc."))
            .count(),
        3,
        "one descriptor per function value:\n{text}"
    );
    let (nested, print) = descriptor(&text, 14);
    assert_eq!(
        (
            nested.trim_end_matches(',').ends_with("i64 5 }"),
            print.as_deref()
        ),
        (true, Some("inner\00")),
        "the nested function `{nested}`:\n{text}"
    );
    let (plain, print) = descriptor(&text, 1);
    assert_eq!(
        (
            plain.trim_end_matches(',').ends_with("i64 1 }"),
            print.as_deref()
        ),
        (true, Some("f\00")),
        "the function of the file `{plain}`:\n{text}"
    );
    let (lambda, print) = descriptor(&text, 12);
    assert_eq!(
        (lambda.ends_with("ptr null, i64 0 }"), print),
        (true, None),
        "the lambda `{lambda}`:\n{text}"
    );
}

/// The native entry: a nested function printed as a value writes its name,
/// as the reference does, and the call runs.
#[test]
fn a_nested_function_prints_its_source_name_natively() {
    let _guard = lock();
    let options = source::options("function_print_native");
    let program = options.out_dir.join("program");
    let compiled = compile_source(
        "fn outer()\n    fn inner(n)\n        return n + 1\n    ? inner\n    ? inner(1)\nouter()\n",
        "function_print_native",
        &options,
    )
    .expect("the source compiles");
    let runtime = azro_codegen::link::locate_runtime_staticlib().expect("the runtime library");
    azro_codegen::link::link_executable(&compiled.object_path, &runtime, &program)
        .unwrap_or_else(|error| panic!("the link failed: {error:?}"));
    let output =
        common::run_program(&program, common::PROGRAM_LIMIT_SECONDS).expect("the program runs");
    assert_eq!(
        String::from_utf8_lossy(&output.stdout).replace('\r', ""),
        "<function inner>\n2\n",
        "{output:?}"
    );
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    let _ = std::fs::remove_dir_all(&options.out_dir);
}
