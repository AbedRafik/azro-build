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
    let module = azro_parser::parse(source).unwrap_or_else(|error| panic!("{source}: {error:?}"));
    let module = translate_module(&module, "m", source)
        .unwrap_or_else(|diagnostics| panic!("{source}: {diagnostics:?}"));
    verify_module(&module).unwrap_or_else(|error| panic!("{source}: {error}"));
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
/// service of its collection, on the box of `load.global`. A store by a
/// string key on a box of an unknown kind names `dict.set`, as a read of it
/// names `dict.get`; the attribute store on a module-level dict is admitted,
/// as it is on a `dict` parameter.
#[test]
fn a_function_mutates_a_module_level_list_or_dict_through_its_service() {
    let programs: [(&str, &str); 9] = [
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
            "d = {\"a\": 1}\nfn f()\n    return len(d)\n? f()\n",
            "dict.len",
        ),
        (
            "d = {\"a\": 1}\nfn f()\n    d.a = 2\nf()\n? d\n",
            "dict.set",
        ),
        (
            "d = {\"a\": {\"b\": 1}}\nfn f()\n    d[\"a\"][\"b\"] = 2\nf()\n? d[\"a\"][\"b\"]\n",
            "dict.set",
        ),
        (
            "d = {\"a\": 1}\nfn f(k: str)\n    return k in d\n? f(\"a\")\n",
            "dict.has",
        ),
    ];
    for (source, service) in programs {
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

/// The programs of the native tests of the slice
/// (`crates/azro-codegen/tests/source_to_native.rs`), each translated and
/// verified: the native answer comes from the CI alone.
#[test]
fn the_native_programs_of_the_slice_translate_and_verify() {
    let programs: [&str; 8] = [
        "xs = [1, 2]\nfn set0()\n    xs[0] = 9\nset0()\n? xs\n",
        "xs = [1, 2]\nfn push(v)\n    xs.append(v)\npush(3)\npush(4)\n? xs\n",
        "xs = [1, 2]\nfn setv(i, v)\n    xs[i] = v\nsetv(1, 5)\n? xs\n",
        "d = {\"a\": 1}\nfn put(k: str)\n    d[k] = 2\nput(\"a\")\n? d\n",
        "d = {\"a\": 1}\nfn put(k: str, v)\n    d[k] = v\nput(\"b\", 3)\n? len(d)\n? d[\"b\"]\n",
        "d = {\"a\": 1}\nfn f()\n    d.a = 2\nf()\n? d\n",
        "xs = [1, 2]\nd = {\"a\": 1}\nfn build()\n    return \"a\" + \"b\"\nfn push(v)\n    ys = xs\n    ? build()\n    ys.append(v)\n    ys[0] = 9\nfn put(k: str, v)\n    ? build()\n    d[k] = v\npush(3)\npush(4)\nput(\"a\", 2)\nput(\"b\", 5)\n? xs\n? d[\"a\"]\n? d[\"b\"]\n",
        "count = 0\nfn f()\n    count = 1\n    ? count\nf()\n? count\n",
    ];
    for source in programs {
        translated(source);
    }
}
