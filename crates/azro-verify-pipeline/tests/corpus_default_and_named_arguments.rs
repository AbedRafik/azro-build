//! The corpus case `syntax_fn_default_and_named_arguments` (AZ-0194, the
//! decision (543)) at L1: its two parameters annotated `str`, the program
//! whose run the retired interpreter recorded translates in the native path
//! and its Typed IR verifies. The native run against the recording is
//! `source_to_native.rs` of `azro-codegen`.

use azro_ir::{Op, Type, verify::verify_module};

const CASE: &str = concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../azro-cli/tests/compat/L1/syntax_fn_default_and_named_arguments.az"
);

/// The module of the case, which must pass the verifier of the Typed IR.
fn translated() -> azro_ir::Module {
    let source = std::fs::read_to_string(CASE)
        .unwrap_or_else(|error| panic!("the case is a case of L1 since AZ-0194: {error}"));
    let ast = azro_parser::parse(&source).expect("the case parses");
    let module = azro_verify_pipeline::translate_module(&ast, "program", &source)
        .unwrap_or_else(|diagnostics| panic!("refused: {diagnostics:?}"));
    verify_module(&module).expect("the module passes the verifier");
    module
}

/// The function `name` of the module.
fn function<'m>(module: &'m azro_ir::Module, name: &str) -> &'m azro_ir::Function {
    module
        .functions
        .iter()
        .find(|function| function.name.as_str() == name)
        .unwrap_or_else(|| panic!("no function {name}"))
}

/// The operations of `function`, in order.
fn ops(function: &azro_ir::Function) -> Vec<&Op> {
    function
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .map(|instruction| &instruction.op)
        .collect()
}

/// `fn greet(name: str, greeting: str = "Hello")` translates: the two
/// parameters are `str`, the default is a function of the module holding its
/// literal, and the module body calls `greet` three times with one value per
/// parameter: the first through its default, the second by two keywords,
/// the third by a position and a keyword which skips the default.
#[test]
fn the_case_with_its_parameters_annotated_str_translates_and_verifies() {
    let module = translated();
    let greet = function(&module, "greet");
    assert_eq!(greet.params.len(), 2, "{greet:?}");
    assert!(
        greet.params.iter().all(|param| param.ty == Type::Str),
        "{:?}",
        greet.params
    );
    let default = function(&module, "<default of greeting in greet>");
    assert!(
        matches!(
            &ops(default)[..],
            [Op::ConstStr(text)] if text == "Hello"
        ),
        "{:?}",
        ops(default)
    );

    let body = function(&module, "module");
    let calls: Vec<(String, usize)> = ops(body)
        .iter()
        .filter_map(|op| match op {
            Op::Call { callee, args, .. } => Some((callee.as_str().to_owned(), args.len())),
            _ => None,
        })
        .collect();
    assert_eq!(
        calls,
        [
            ("<default of greeting in greet>".to_owned(), 0),
            ("greet".to_owned(), 2),
            ("greet".to_owned(), 2),
            ("greet".to_owned(), 2),
        ]
    );
    // The arguments in the order the calls evaluate them: `greet("Bob")`,
    // `greet(name = "Ann", greeting = "Hi")`, `greet("Cy", greeting =
    // "Hey")`.
    let arguments: Vec<&str> = ops(body)
        .iter()
        .filter_map(|op| match op {
            Op::ConstStr(text) => Some(text.as_str()),
            _ => None,
        })
        .collect();
    assert_eq!(arguments, ["Bob", "Ann", "Hi", "Cy", "Hey"]);
}
