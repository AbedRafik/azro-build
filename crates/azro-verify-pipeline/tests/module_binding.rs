//! A function reads a module-level binding (AZ-0149, the compiler side of
//! the global root): the module body stores the box of the binding into a
//! module-level slot through `store.box`, the slot is declared at the level
//! of the module, and a function reads it through `load.global`; a scalar
//! binding is unboxed to its kind. A function that stores into a module-level
//! binding, and a name nothing binds, are refused by name.

use azro_verify_pipeline::{MODULE_BODY, translate_module};

fn translated(source: &str) -> azro_ir::Module {
    let module = azro_parser::parse(source).expect("the source parses");
    translate_module(&module, "m", source).expect("the source translates")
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

fn slot_names(module: &azro_ir::Module) -> Vec<String> {
    module
        .slots
        .iter()
        .map(|slot| slot.name.to_string())
        .collect()
}

/// One binding of each kind a function reads as a box it unboxes: the slot,
/// the `load.global`, the `unbox` of the scalar kinds and the `store.box` of
/// the module body.
#[test]
fn a_function_reads_a_scalar_or_a_static_string_module_level_binding() {
    for (source, unboxed) in [
        ("x = 1\nfn f()\n    ? x\nf()\n", Some("-> int")),
        ("x = 2.5\nfn f()\n    ? x\nf()\n", Some("-> float")),
        ("x = true\nfn f()\n    ? x\nf()\n", Some("-> bool")),
        ("x = \"azro\"\nfn f()\n    ? x\nf()\n", None),
    ] {
        let module = translated(source);
        assert_eq!(slot_names(&module), ["$global.x".to_owned()], "{source}");
        let function = lines(&module, "f");
        let load = function
            .iter()
            .find(|line| line.contains("load.global $global.x"))
            .unwrap_or_else(|| panic!("no load.global in {function:?}"));
        assert!(load.contains("-> dynamic"), "{load}");
        match unboxed {
            Some(ty) => assert!(
                function
                    .iter()
                    .any(|line| line.contains("unbox") && line.contains(ty)),
                "{function:?}"
            ),
            None => assert!(
                !function.iter().any(|line| line.contains("unbox")),
                "{function:?}"
            ),
        }
        assert!(
            lines(&module, MODULE_BODY)
                .iter()
                .any(|line| line.contains("store.box $global.x")),
            "{source}"
        );
        // The module body keeps its own reading of the binding.
        assert!(
            !lines(&module, MODULE_BODY)
                .iter()
                .any(|line| line.contains("load.global"))
        );
    }
}

/// A managed binding (a list, a dict, a built string) is read as the box
/// that carries the global handle: no unbox, and a slot of the module.
#[test]
fn a_function_reads_a_managed_module_level_binding() {
    for source in [
        "xs = [1, 2]\nfn f()\n    ? xs\nf()\n",
        "d = {1: 2}\nfn f()\n    ? d\nf()\n",
        "s = \"a\" + \"b\"\nfn f()\n    ? s\nf()\n",
    ] {
        let module = translated(source);
        assert_eq!(slot_names(&module).len(), 1, "{source}");
        let function = lines(&module, "f");
        assert!(
            function
                .iter()
                .any(|line| line.contains("load.global $global.")),
            "{function:?}"
        );
        assert!(
            !function.iter().any(|line| line.contains("unbox")),
            "{function:?}"
        );
        assert!(
            lines(&module, MODULE_BODY)
                .iter()
                .any(|line| line.contains("store.box $global.")),
            "{source}"
        );
    }
}

/// The read of a scalar binding keeps its type inside the function: the
/// arithmetic sees an `int`.
#[test]
fn a_scalar_module_level_binding_keeps_its_type_inside_a_function() {
    let module = translated("x = 1\nfn f()\n    ? x + 10\nf()\n");
    let function = lines(&module, "f");
    assert!(
        function.iter().any(|line| line.contains("iadd")),
        "{function:?}"
    );
}

/// An assignment to the name of a module-level binding inside a function
/// binds a local of the function, as the native entry defines a new name: no
/// store reaches the binding, which stays the module body's alone.
#[test]
fn an_assignment_to_a_module_level_name_inside_a_function_binds_a_local() {
    let module = translated("x = 1\nfn f()\n    x = 2\n    ? x\nf()\n? x\n");
    assert!(slot_names(&module).is_empty(), "nothing reads the binding");
    for name in ["f", MODULE_BODY] {
        assert!(
            !lines(&module, name)
                .iter()
                .any(|line| line.contains("store.box")),
            "{name}"
        );
    }
}

/// A name no module-level binding defines stays refused as before.
#[test]
fn a_name_no_binding_defines_is_refused_by_name() {
    let source = "fn f()\n    ? y\nf()\n";
    let module = azro_parser::parse(source).expect("the source parses");
    let diagnostics = translate_module(&module, "m", source).expect_err("refused");
    assert!(
        diagnostics[0]
            .message
            .contains("`y`, which is neither a parameter nor a local of the function"),
        "{}",
        diagnostics[0].message
    );
}

/// The verifier of the Typed IR admits the module: the slot is declared
/// once and every load and store names it.
#[test]
fn the_module_of_a_function_reading_a_binding_passes_the_verifier() {
    let module = translated("x = 1\nxs = [1, 2]\nfn f()\n    ? x\n    ? xs\nf()\n");
    assert_eq!(slot_names(&module), ["$global.x", "$global.xs"]);
    azro_ir::verify::verify_module(&module).expect("the module verifies");
}

/// A `mem explicit` function reads no managed module-level binding (C-3 of
/// the review VERIFY-70; the decision (226) of the Director): a list, a dict
/// and a built string are refused by name at the read, with E-MEM-MANAGED,
/// and no function is produced. A binding of type `str` is refused as well:
/// the type alone does not tell a built string, which a call whose result is
/// `str` may store, from a literal. A scalar binding stays admitted: its box
/// is unboxed through R16, a service that does no work of the collector.
#[test]
fn an_explicit_function_reads_no_managed_module_level_binding() {
    for (source, name, what) in [
        (
            "xs = [1, 2]\nfn f() mem explicit -> int\n    ? xs\n    return 0\n",
            "xs",
            "a boxed value",
        ),
        (
            "d = {1: 2}\nfn f() mem explicit -> int\n    ? d\n    return 0\n",
            "d",
            "a boxed value",
        ),
        (
            "s = \"a\" + \"b\"\nfn f() mem explicit -> int\n    ? s\n    return 0\n",
            "s",
            "a boxed value",
        ),
        (
            "s = \"azro\"\nfn f() mem explicit -> int\n    ? s\n    return 0\n",
            "s",
            "a `str`",
        ),
    ] {
        let parsed = azro_parser::parse(source).expect("the source parses");
        let diagnostics = translate_module(&parsed, "m", source).expect_err("refused");
        assert_eq!(diagnostics.len(), 1, "{source}: {diagnostics:?}");
        let diagnostic = &diagnostics[0];
        assert_eq!(diagnostic.function, "f", "{diagnostic:?}");
        assert_eq!(
            (diagnostic.line, diagnostic.column),
            (3, 7),
            "{diagnostic:?}"
        );
        let text = format!("{} {}", diagnostic.function, diagnostic.message);
        for part in [
            "a read of the module-level binding",
            &format!("`{name}`"),
            "inside a `mem explicit` function",
            what,
            "E-MEM-MANAGED",
        ] {
            assert!(
                text.contains(part),
                "the refusal does not name {part:?}: {text}"
            );
        }
    }
    let module = translated("x = 1\nfn f() mem explicit\n    ? x\nf()\n");
    assert!(
        lines(&module, "f")
            .iter()
            .any(|line| line.contains("load.global $global.x")),
        "{:?}",
        lines(&module, "f")
    );
}

/// A module-level binding returned through a function value (C-1 of the
/// review VERIFY-70): a function that returns the binding, called through
/// the value bound to its name, and a lambda inside a function that returns
/// it, called through its local, both translate and pass the verifier. The
/// callee reads the binding through `load.global` and the caller calls
/// through a `dyn.call` whose result is the box of the binding, global
/// handle included; the lowering takes no handle over there
/// (`source_to_native.rs` runs them).
#[test]
fn a_module_level_binding_returned_through_a_function_value_translates() {
    for (source, reader, caller) in [
        (
            "xs = [1, 2]\nfn f()\n    return xs\ng = f\n? g()\n",
            "f",
            MODULE_BODY,
        ),
        (
            "xs = [1, 2]\nfn h()\n    g = () => xs\n    ? g()\nh()\n",
            "<lambda 3:9>",
            "h",
        ),
    ] {
        let module = translated(source);
        let readers: Vec<&str> = module
            .functions
            .iter()
            .filter(|function| {
                lines(&module, function.name.as_str())
                    .iter()
                    .any(|line| line.contains("load.global $global.xs"))
            })
            .map(|function| function.name.as_str())
            .collect();
        assert_eq!(readers, [reader], "{source}");
        assert!(
            lines(&module, caller)
                .iter()
                .any(|line| line.contains("dyn.call")),
            "{source}: {:?}",
            lines(&module, caller)
        );
        azro_ir::verify::verify_module(&module).expect("the module verifies");
    }
}

/// AZ-0160 (C1 of the review VERIFY-77): the shapes through which the module
/// body stores a closure into a binding a function reads. Every assignment
/// of the body is one `store.box` into the slot of the binding, whatever its
/// shape: a `let` of the result of a call, a binding of one arm of an `if`
/// (one store per arm), a destructuring (one store per name), a binding of a
/// file that imports a module, a store in a loop (one site, executed once per
/// iteration) and a rebinding. A store inside a function binds a local of the
/// function: the function holds no `store.box`. The lowering gives the first
/// value that carries a handle the slot of the binding in the global root
/// table and stores each later one into it (`lowering_strings.rs` counts the
/// services; `source_to_native.rs` runs the programs under the hook).
#[test]
fn every_shape_of_a_store_into_a_binding_is_one_store_box_per_site() {
    for (shape, source, stores) in [
        (
            "a `let` of a call result a function reads",
            "fn make(n)\n    return x => x + n\nlet g = make(2)\nfn f()\n    return g(1)\n? f()\n",
            1,
        ),
        (
            "a binding of each arm of an `if`",
            "fn make(n)\n    return x => x + n\nif true\n    g = make(2)\nelse\n    g = make(3)\nfn f()\n    \
             return g(1)\n? f()\n",
            2,
        ),
        (
            "a destructuring",
            "fn make(n)\n    return x => x + n\nlet [g, h] = [make(2), make(3)]\nfn f()\n    \
             return g(1) + h(1)\n? f()\n",
            2,
        ),
        (
            "a binding of a file that imports a module",
            "import math\nfn make(n)\n    return x => x + n\ng = make(2)\nfn f()\n    return g(1)\n\
             ? math.sqrt(16)\n? f()\n",
            1,
        ),
        (
            "a store in a loop (a built string; a closure or a list is refused: below)",
            "s = \"a\" + \"b\"\nlet i = 0\nwhile i < 3\n    s = \"c\" + \"d\"\n    i = i + 1\nfn f()\n    \
             return len(s)\n? f()\n",
            2,
        ),
        (
            "a rebinding",
            "fn make(n)\n    return x => x + n\ng = make(2)\ng = make(3)\nfn f()\n    return g(1)\n? f()\n",
            2,
        ),
        (
            "the same loop assigning a local no function reads",
            "let s = \"a\" + \"b\"\nlet i = 0\nwhile i < 3\n    s = \"c\" + \"d\"\n    i = i + 1\n? s\n",
            0,
        ),
        (
            "a store inside a function, which binds a local",
            "fn make(n)\n    return x => x + n\ng = make(2)\nfn f()\n    g = make(3)\n    return g(1)\n\
             fn h()\n    return g(1)\n? f()\n? h()\n",
            1,
        ),
    ] {
        let module = translated(source);
        let body = lines(&module, MODULE_BODY);
        let sites = body
            .iter()
            .filter(|line| line.contains("store.box $global."))
            .count();
        assert_eq!(sites, stores, "{shape}: {source}\n{body:?}");
        for function in &module.functions {
            if function.name.as_str() != MODULE_BODY {
                assert!(
                    !lines(&module, function.name.as_str())
                        .iter()
                        .any(|line| line.contains("store.box")),
                    "{shape}: {} stores into a slot",
                    function.name.as_str()
                );
            }
        }
        azro_ir::verify::verify_module(&module).expect("the module verifies");
    }
    // A loop that assigns a binding holding a closure or a list is refused by
    // the translation, before any store: the loop carries the local as a
    // parameter of its header, and a function or a boxed value crosses no
    // edge. The loop of a built string above is the shape through which the
    // growth of the global table from a loop is reachable (F81-3).
    for (source, name, held) in [
        (
            "fn make(n)\n    return x => x + n\ng = make(0)\nlet i = 0\nwhile i < 3\n    g = make(i)\n    \
             i = i + 1\nfn f()\n    return g(1)\n? f()\n",
            "g",
            "a function",
        ),
        (
            "xs = [0]\nlet i = 0\nwhile i < 3\n    xs = [i]\n    i = i + 1\nfn f()\n    return xs\n? f()\n",
            "xs",
            "a boxed value",
        ),
    ] {
        let parsed = azro_parser::parse(source).expect("the source parses");
        let diagnostics = translate_module(&parsed, "m", source).expect_err("refused");
        let refusal = format!("the local `{name}`, which the loop assigns and which holds {held}");
        assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.message == refusal),
            "{source}: {diagnostics:?}"
        );
    }
}
