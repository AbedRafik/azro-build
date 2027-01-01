//! The `name` of the static descriptors of a function value (AZ-0187; the
//! decision (552)): a function of the file carries its name, a nested function
//! its source name, `inner`, where its module name is `<fn inner L:C>`, and a
//! lambda its module name, `<lambda L:C>`. Before, a nested function printed
//! its module name, `<function <fn inner L:C>>`.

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

/// The text of a global of the lowered `text`: from its definition to the
/// closing quote of its string, without the null byte LLVM prints at its end.
fn global_text(text: &str, global: &str) -> String {
    let line = text
        .lines()
        .find(|candidate| candidate.starts_with(&format!("@{global} = ")))
        .unwrap_or_else(|| panic!("no global {global}:\n{text}"));
    let rest = line
        .split_once("c\"")
        .map(|(_, rest)| rest)
        .unwrap_or_else(|| panic!("{line}: no string constant"));
    rest.split('"')
        .next()
        .unwrap_or_default()
        .to_owned()
}

/// The names the static descriptors of the lowered `text` carry, each with
/// the byte length its descriptor declares.
fn descriptor_names(text: &str) -> Vec<(String, usize)> {
    text.lines()
        .filter(|line| line.starts_with("@azro.fn_desc."))
        .map(|line| {
            let fields: Vec<&str> = line
                .rsplit_once('{')
                .map(|(_, rest)| rest)
                .unwrap_or(line)
                .trim_end_matches('}')
                .split(", ")
                .map(str::trim)
                .collect();
            let global = fields[0]
                .strip_prefix("ptr @")
                .unwrap_or_else(|| panic!("{line}: the name is a global"));
            let len: usize = fields[1]
                .strip_prefix("i64 ")
                .and_then(|len| len.parse().ok())
                .unwrap_or_else(|| panic!("{line}: the byte length of the name"));
            (global_text(text, global), len)
        })
        .collect()
}

/// A function of the file, a nested function and a lambda: the descriptors
/// carry `f` with its one byte, `inner` with its five, and the module name of
/// the lambda with as many bytes as it has.
#[test]
fn the_descriptor_of_a_nested_function_carries_its_source_name() {
    let _guard = lock();
    let text = lowered(
        "fn f(x)\n    return x + 1\nfn outer()\n    fn inner(x)\n        return x + 2\n    ? inner\n\
         ? f\n? x => x + 3\n",
        "function_names",
    );
    let names = descriptor_names(&text);
    assert_eq!(names.len(), 3, "one descriptor per function value:\n{text}");
    for (expected, len) in [("f", 1), ("inner", 5)] {
        assert!(
            names.contains(&(expected.to_owned(), len)),
            "{expected} with {len} bytes among {names:?}:\n{text}"
        );
    }
    let lambdas: Vec<&(String, usize)> = names
        .iter()
        .filter(|(name, _)| name.starts_with("<lambda "))
        .collect();
    assert_eq!(lambdas.len(), 1, "{names:?}:\n{text}");
    let (lambda, len) = lambdas[0];
    assert_eq!(lambda.len(), *len, "{names:?}:\n{text}");
    assert!(
        !names.iter().any(|(name, _)| name.starts_with("<fn ")),
        "{names:?}:\n{text}"
    );
}

/// The native entry: a nested function printed as a value writes its name,
/// as the reference does, and the call runs.
#[test]
fn a_nested_function_prints_its_source_name_natively() {
    let _guard = lock();
    let options = source::options("function_name_native");
    let program = options.out_dir.join("program");
    let compiled = compile_source(
        "fn outer()\n    fn inner(n)\n        return n + 1\n    ? inner\n    ? inner(1)\nouter()\n",
        "function_name_native",
        &options,
    )
    .expect("the source compiles");
    let runtime = azro_codegen::link::locate_runtime_staticlib().expect("the runtime library");
    azro_codegen::link::link_executable(&compiled.object_path, &runtime, &program)
        .unwrap_or_else(|error| panic!("the link failed: {error:?}"));
    let output = common::run_program(&program, common::PROGRAM_LIMIT_SECONDS)
        .expect("the program runs");
    assert_eq!(
        String::from_utf8_lossy(&output.stdout).replace('\r', ""),
        "<function inner>\n2\n",
        "{output:?}"
    );
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    let _ = std::fs::remove_dir_all(&options.out_dir);
}
