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
/// it, called through its local, both translate. The callee reads the
/// binding through `load.global` and the caller calls through a `dyn.call`
/// whose result is the box of the binding, global handle included; the
/// lowering takes no handle over there (`source_to_native.rs` runs them). A
/// function value that returns the list it received translates the same way.
#[test]
fn a_module_level_binding_returned_through_a_function_value_translates() {
    for (source, reader, caller) in [
        (
            "xs = [1, 2]\nfn f()\n    return xs\ng = f\n? g()\n",
            Some("f"),
            MODULE_BODY,
        ),
        (
            "xs = [1, 2]\nfn h()\n    g = () => xs\n    ? g()\nh()\n",
            Some("<lambda 3:9>"),
            "h",
        ),
        (
            "xs = [1, 2]\nfn f(ys: list)\n    return ys\ng = f\n? g([3, 4])\n",
            None,
            MODULE_BODY,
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
        assert_eq!(readers, reader.into_iter().collect::<Vec<_>>(), "{source}");
        assert!(
            lines(&module, caller)
                .iter()
                .any(|line| line.contains("dyn.call")),
            "{source}: {:?}",
            lines(&module, caller)
        );
    }
}
