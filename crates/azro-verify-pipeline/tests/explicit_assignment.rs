//! A `mem explicit` function assigns a value to a name nothing defined yet
//! (AZ-0145; the panic F5 of VERIFY-51 names): the assignment declares the
//! local, as a `let` does, before the ownership script writes into it. The
//! script of an explicit function alone is replayed, and before the repair
//! the replay looked a local up that nothing declared, for any value (`d = 5`,
//! `d = "a"`, `d = "a" if 1 else "b"`), and panicked; a name the arms of an
//! `if` define alone met a second panic at the merge. A concatenation, in an
//! arm of a conditional expression or alone, stays refused by name.

use azro_ir::Module;
use azro_ir::verify::verify_module;

/// The module `source` translates to, which must pass the verifier of the
/// Typed IR.
fn translated(source: &str) -> Module {
    let ast = azro_parser::parse(source).expect("the source parses");
    let module = azro_verify_pipeline::translate_module(&ast, "program", source)
        .unwrap_or_else(|diagnostics| panic!("refused: {diagnostics:?}"));
    verify_module(&module).expect("the module passes the verifier");
    module
}

/// The first assignment to a name declares it, whatever the kind of its
/// value; the next ones write it.
#[test]
fn an_assignment_declares_a_local_in_an_explicit_function() {
    for source in [
        "fn f(n) mem explicit -> int:\n    d = 5\n    return d\n? f(1)\n",
        "fn f(n) mem explicit -> int:\n    d = \"a\"\n    return 1\n? f(1)\n",
        "fn f(n) mem explicit -> int:\n    d = \"a\" if 1 else \"b\"\n    return 1\n? f(1)\n",
        "fn f(n) mem explicit -> int:\n    d = n\n    d = d + 1\n    d = n\n    return d\n? f(1)\n",
    ] {
        translated(source);
    }
}

/// A name each arm of an `if` defines, by `let` or by an assignment, is a
/// local declared after the merge.
#[test]
fn a_local_the_arms_of_an_if_define_merges_in_an_explicit_function() {
    for source in [
        "fn f(n) mem explicit -> int:\n    if n:\n        let d = 5\n    else:\n        let d = 6\n    return d\n\
         ? f(1)\n? f(0)\n",
        "fn f(n) mem explicit -> int:\n    if n:\n        d = 5\n    else:\n        d = 6\n    return d\n\
         ? f(1)\n? f(0)\n",
    ] {
        translated(source);
    }
}

/// The concatenation creates a managed object: refused by name inside a
/// `mem explicit` function, in an arm of a conditional expression too.
#[test]
fn a_concatenation_stays_refused_by_name_in_an_explicit_function() {
    for source in [
        "fn f(n) mem explicit -> int:\n    d = (\"a\" + \"b\") if 1 else \"c\"\n    return 1\n? f(1)\n",
        "fn f(n) mem explicit -> int:\n    d = \"a\" + \"b\"\n    return 1\n? f(1)\n",
    ] {
        let ast = azro_parser::parse(source).expect("the source parses");
        let diagnostics =
            azro_verify_pipeline::translate_module(&ast, "program", source).expect_err("refused");
        assert!(
            diagnostics[0]
                .message
                .contains("the concatenation of two strings")
                && diagnostics[0].message.contains("E-MEM-MANAGED"),
            "{source:?}: {:?}",
            diagnostics[0].message
        );
    }
}
