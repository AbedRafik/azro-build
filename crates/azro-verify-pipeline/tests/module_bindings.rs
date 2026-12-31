//! A function mutates a list or a dict held by a module-level binding
//! (AZ-0149): the module body tells the functions the collection each of
//! its `dynamic` bindings holds, and the loaded box is a list or a dict the
//! function knows: the append, the index store, the store by a key, `len`
//! and the attribute store name the service of that collection. A binding
//! the body fills with two kinds stays a plain box, and an assignment inside
//! a function binds a local. The bindings a function may read are those of
//! the module body translated as the native entry translates it, with the
//! imports of the file; a binding that holds a function value is one of them,
//! and a function calls it through its value. A `mem explicit` function
//! reads a scalar binding and no managed one, and the ownership facts of
//! its body name no binding of the module.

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

/// The lines of the function `name` of `module`, as one text.
fn text_of(module: &azro_ir::Module, name: &str) -> String {
    lines(module, name).join("\n")
}

/// A file that imports a module publishes its module-level bindings to its
/// functions: the pre-pass of the bindings translates the module body with
/// the imports of the file, as the native entry does. Before, a use of an
/// imported name at the top level refused the body of that pre-pass, its map
/// of the bindings was empty and every function of the file that read a
/// binding was refused ("`x`, which is neither a parameter nor a local of
/// the function").
#[test]
fn a_file_that_imports_a_module_publishes_its_bindings_to_its_functions() {
    for (source, binding, imported) in [
        (
            "import math\nx = 1\nfn f()\n    return x\n? math.sqrt(16)\n? f()\n",
            "x",
            "fsqrt",
        ),
        (
            "from math import sqrt as root\ny = 2\nfn f()\n    ? root(y)\n? root(y)\nf()\n",
            "y",
            "fsqrt",
        ),
        // A file that calls `list.sum` at the top level, a walk of the list
        // in the module body: the sum refuses a module-level list inside a
        // function by name (its elements are not known there), so the
        // function reads an element instead.
        (
            "import list\nxs = [1, 2]\nfn f()\n    return xs[0]\n? list.sum(xs)\n? f()\n",
            "xs",
            "list.get",
        ),
    ] {
        let module = translated(source);
        let function = text_of(&module, "f");
        assert!(
            function.contains(&format!("load.global $global.{binding}")),
            "{source}: {function}"
        );
        let body = text_of(&module, MODULE_BODY);
        assert!(
            body.contains(&format!("store.box $global.{binding}")),
            "{source}: {body}"
        );
        assert!(body.contains(imported), "{source}: {body}");
    }
}

/// A module-level binding that holds a function value is published to the
/// functions, whatever its name: a call of it inside a function is a call
/// through its value (`dyn.call`, which R13 runs), never a built-in and never
/// a refusal by name. A lambda returned by a function of the file is one too:
/// the body of the last pass knows the kind the call gives the binding, as
/// the native entry does, and a binding whose kind stays unknown is called
/// through its value all the same, as the run time decides. A binding the
/// body knows to hold no function is refused by name.
#[test]
fn a_module_level_binding_that_holds_a_function_is_called_through_its_value() {
    for (source, binding, printed) in [
        (
            "double = x => x * 2\nfn f()\n    return double(3)\n? f()\n",
            "double",
            false,
        ),
        (
            "fn make(n)\n    return x => x + n\ng = make(2)\nfn f()\n    return g(1)\n? f()\n",
            "g",
            false,
        ),
        (
            "fn make(n)\n    return x => x + n\ng = make(2)\nfn f()\n    ? g(1)\nf()\n",
            "g",
            true,
        ),
        // A binding the body fills with a function and with a list: its kind
        // is not one, and the call goes through the value, which R13 decides.
        (
            "pick = x => x\npick = [1]\nfn f()\n    return pick(1)\n",
            "pick",
            false,
        ),
    ] {
        let module = translated(source);
        let function = text_of(&module, "f");
        assert!(
            function.contains(&format!("load.global $global.{binding}"))
                && function.contains("dyn.call"),
            "{source}: {function}"
        );
        assert!(
            function.contains("print") == printed,
            "{source}: {function}"
        );
        let body = text_of(&module, MODULE_BODY);
        assert!(
            body.contains(&format!("store.box $global.{binding}")),
            "{source}: {body}"
        );
    }
    for (source, held) in [
        ("x = 5\nfn f()\n    return x(1)\n", "an `int`"),
        ("xs = [1]\nfn f()\n    return xs(0)\n", "a list"),
        ("d = {\"a\": 1}\nfn f()\n    return d(0)\n", "a dict"),
    ] {
        let module = azro_parser::parse(source).expect("the source parses");
        let diagnostics = translate_module(&module, "m", source).expect_err("refused");
        assert!(
            diagnostics.iter().any(|diagnostic| diagnostic
                .message
                .contains(&format!(", which is a module-level binding holding {held}"))),
            "{source}: {diagnostics:?}"
        );
    }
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

/// A `mem explicit` function reads a scalar module-level binding: the read is
/// the box of `load.global` unboxed to the kind of the binding (R16), for
/// each kind the rule admits, and the program translates. The binding is no
/// local of the function: the ownership facts of its body record no use of
/// it. Before, the `return` of the binding was recorded as the return of a
/// local and the replay of the facts looked the name up among the locals of
/// the function and panicked.
#[test]
fn a_mem_explicit_function_reads_a_scalar_module_level_binding() {
    for (source, kind) in [
        (
            "x = 5\nfn f() mem explicit -> int\n    return x\n? f()\n",
            "int",
        ),
        (
            "x = 2.5\nfn f() mem explicit -> int\n    if x > 2.0\n        return 1\n    return 0\n? f()\n",
            "float",
        ),
        (
            "x = true\nfn f() mem explicit -> int\n    if x\n        return 1\n    return 0\n? f()\n",
            "bool",
        ),
    ] {
        let module = translated(source);
        let function = lines(&module, "f");
        assert!(
            function
                .iter()
                .any(|line| line.contains("load.global $global.x")),
            "{source}: {function:?}"
        );
        assert!(
            function
                .iter()
                .any(|line| line.contains("unbox") && line.contains(&format!("-> {kind}"))),
            "{source}: {function:?}"
        );
    }
}

/// The name of a module-level binding reaches the ownership facts of a `mem
/// explicit` function wherever a name of the body is written in them: as the
/// value of a `return`, as the source of the assignment of a local that
/// exists, and as an argument of a call. The binding is no local of the
/// function, so no fact names it: the `return` carries its value as the
/// return of an expression does, the assignment writes its local, and the
/// call reads the arguments that are locals alone. Before, each of the three
/// looked the name up among the locals and panicked.
#[test]
fn a_module_level_binding_is_no_local_of_the_facts_of_a_mem_explicit_function() {
    for source in [
        "x = 5\nfn f() mem explicit -> int\n    return x\n? f()\n",
        "x = 5\nfn f() mem explicit -> int\n    let y = x\n    return y + 1\n? f()\n",
        "x = 5\nfn f() mem explicit -> int\n    let y = 0\n    y = x\n    return y\n? f()\n",
        "x = 5\nfn g(a) -> int\n    return a + 1\nfn f() mem explicit -> int\n    return g(x)\n? \
         f()\n",
        "x = 5\nfn g(a, b) -> int\n    return a + b\nfn f() mem explicit -> int\n    return g(x, x)\n? \
         f()\n",
        "b = true\nfn f() mem explicit -> int\n    if b\n        return 1\n    return 0\n? f()\n",
        "x = 5\nfn f() mem explicit -> int\n    own a = alloc int(1)\n    release(a)\n    return x\n? f()\n",
        "x = 5\nfn f() mem explicit -> int\n    return 1 if x > 2 else 0\n? f()\n",
    ] {
        translated(source);
    }
}

/// A read of a module-level binding beside an owner of the body: the
/// ownership analysis accepts the body, the read being no use of the owner.
#[test]
fn a_module_level_read_beside_an_owner_of_the_body_keeps_the_analysis_accepting_it() {
    translated(
        "x = 5\nfn f() mem explicit -> int\n    own a = alloc int(1)\n    let t = *a + x\n    return t\n? \
         f()\n",
    );
}

/// A module-level binding that may hold a managed object stays refused by
/// name inside a `mem explicit` function, before any fact of the body: a
/// list, a dict, a static or a built string and a function value (C-3 of the
/// review VERIFY-70, E-MEM-MANAGED). The rule admits `int`, `float`, `bool`
/// and the null value alone.
#[test]
fn a_managed_module_level_binding_stays_refused_inside_a_mem_explicit_function() {
    for (source, name) in [
        (
            "xs = [1]\nfn f() mem explicit -> int\n    return xs[0]\n",
            "xs",
        ),
        (
            "d = {\"a\": 1}\nfn f() mem explicit -> int\n    return d[\"a\"]\n",
            "d",
        ),
        (
            "s = \"a\"\nfn f() mem explicit -> int\n    return len(s)\n",
            "s",
        ),
        (
            "s = \"a\" + \"b\"\nfn f() mem explicit -> int\n    return len(s)\n",
            "s",
        ),
        (
            "fn double(x)\n    return x * 2\ng = double\nfn f() mem explicit -> int\n    let h = g\n    \
             return 1\n",
            "g",
        ),
    ] {
        let module = azro_parser::parse(source).expect("the source parses");
        let diagnostics = translate_module(&module, "m", source)
            .err()
            .unwrap_or_else(|| panic!("{source}: translated"));
        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.message.contains(&format!(
                    "a read of the module-level binding `{name}` inside a `mem explicit` function"
                )) && diagnostic.message.contains("E-MEM-MANAGED")),
            "{source}: {diagnostics:?}"
        );
    }
}

/// The program of the native test
/// (`crates/azro-codegen/tests/source_to_native.rs`) of a `mem explicit`
/// function that reads a scalar module-level binding, translated and
/// verified: the native answer comes from the CI alone.
#[test]
fn the_native_program_of_a_mem_explicit_function_reading_a_binding_translates_and_verifies() {
    translated("x = 5\nfn f() mem explicit -> int\n    return x\n? f()\n");
}

/// The programs of the native tests
/// (`crates/azro-codegen/tests/source_to_native.rs`) that read a binding
/// under an import or call a function value a binding holds, each translated
/// and verified: the native answer comes from the CI alone.
#[test]
fn the_native_programs_of_an_import_and_of_a_function_value_binding_translate_and_verify() {
    for source in [
        "import math\nx = 1\nfn f()\n    return x\n? math.sqrt(16)\n? f()\n",
        "range = x => x * 2\nfn f()\n    return range(3)\n? f()\n",
        "fn make(n)\n    return x => x + n\ng = make(2)\nfn churn()\n    s = \"a\" + \"b\"\n    \
         xs = [1, 2]\n    return s\nfn f()\n    return g(1)\nchurn()\nchurn()\n? g(1)\n? f()\n",
    ] {
        translated(source);
    }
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
