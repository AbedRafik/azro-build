//! A function mutates a list or a dict held by a module-level binding
//! (AZ-0149): the module body tells the functions the collection each of
//! its `dynamic` bindings holds, and the loaded box is a list or a dict the
//! function knows: the append, the index store, the store by a key, `len`
//! and the attribute store name the service of that collection. A binding
//! the body fills with two kinds stays a plain box, and an assignment inside
//! a function binds a local.

use azro_ir::verify::verify_module;
use azro_verify_pipeline::{MODULE_BODY, translate_module};

fn translated(source: &str) -> azro_ir::Module {
    let module = azro_parser::parse(source).expect("the source parses");
    let module = translate_module(&module, "m", source).expect("the source translates");
    verify_module(&module).expect("the module passes the verifier");
    module
}

fn lines(module: &azro_ir::Module, name: &str) -> Vec<String> {
    module
        .functions
        .iter()
        .filter(|function| function.name.as_str() == name)
        .flat_map(|function| function.blocks.iter())
        .flat_map(|block| block.instrs.iter())
        .map(azro_ir::printer::print_instruction)
        .collect()
}

/// The mutation of a module-level list or dict inside a function names the
/// service of its collection, on the box of `load.global`.
#[test]
fn a_function_mutates_a_module_level_list_or_dict_through_its_service() {
    for (source, service) in [
        (
            "xs = [1, 2]\nfn f()\n    xs[0] = 9\nf()\n? xs\n",
            "list.set",
        ),
        (
            "xs = [1, 2]\nfn f(i, v)\n    xs[i] = v\nf(1, 5)\n? xs\n",
            "list.set",
        ),
        (
            "xs = [1, 2]\nfn f(v)\n    xs.append(v)\nf(3)\n? xs\n",
            "list.append",
        ),
        (
            "xs = [1, 2]\nfn f()\n    return len(xs)\n? f()\n",
            "list.len",
        ),
        (
            "d = {\"a\": 1}\nfn f(k: str)\n    d[k] = 2\nf(\"a\")\n? d\n",
            "dict.set",
        ),
        (
            "d = {\"a\": 1}\nfn f()\n    d.a = 2\nf()\n? d\n",
            "dict.set",
        ),
        (
            "d = {\"a\": 1}\nfn f()\n    return len(d)\n? f()\n",
            "dict.len",
        ),
    ] {
        let module = translated(source);
        let function = lines(&module, "f");
        assert!(
            function
                .iter()
                .any(|line| line.contains("load.global $global.")),
            "{source}: {function:?}"
        );
        assert!(
            function.iter().any(|line| line.contains(service)),
            "{source}: no `{service}` in {function:?}"
        );
        assert!(
            lines(&module, MODULE_BODY)
                .iter()
                .any(|line| line.contains("store.box $global.")),
            "{source}"
        );
    }
}

/// A binding the module body fills with values of two kinds names no
/// collection for a function: the append stays refused by name, and the
/// store stays on the services of an unknown box.
#[test]
fn a_binding_of_two_kinds_tells_a_function_no_collection() {
    let source = "xs = [1, 2]\nxs = {\"a\": 1}\nfn f()\n    xs.append(3)\nf()\n";
    let module = azro_parser::parse(source).expect("the source parses");
    let diagnostics = translate_module(&module, "m", source).expect_err("refused");
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains("does not know to be a list")),
        "{diagnostics:?}"
    );
    let module = translated("xs = [1, 2]\nfn f()\n    xs = {\"a\": 1}\nf()\n");
    let function = lines(&module, "f");
    assert!(
        !function.iter().any(|line| {
            line.contains("load.global")
                || ["dict.set", "dict.get", "dict.has", "dict.len"]
                    .iter()
                    .any(|service| line.contains(service))
        }),
        "{function:?}"
    );
    // The same for a list: the function's own list is appended to, and the
    // binding keeps its value.
    let module = translated("xs = [1]\nfn f()\n    xs = [2]\n    xs.append(3)\nf()\n? xs\n");
    let function = lines(&module, "f");
    assert!(
        function.iter().any(|line| line.contains("list.append")),
        "{function:?}"
    );
    assert!(
        !function.iter().any(|line| line.contains("load.global")),
        "{function:?}"
    );
}
