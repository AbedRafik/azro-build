//! A `mem explicit` function assigns a value to a name nothing defined yet
//! (AZ-0145; the panic F5 of VERIFY-51 names): the assignment declares the
//! local, as a `let` does, before the ownership script writes into it. The
//! script of an explicit function alone is replayed, and before the repair
//! the replay looked a local up that nothing declared, for any value (`d = 5`,
//! `d = "a"`, `d = "a" if 1 else "b"`), and panicked; a name the arms of an
//! `if` define alone met a second panic at the merge. A concatenation, in an
//! arm of a conditional expression or alone, stays refused by name. A merge
//! nested in the else arm of an `if` (an `elif`) declares its own local.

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

/// A merge nested in the else arm of an `if` (AZ-0140; F1 of VERIFY-55):
/// an `elif` chain, a nested `if`, two `elif`s, two names, by assignment or
/// by `let`. The replay of the else arm used to start with every name the
/// then arm had declared, so the nested merge wrote into the local of the
/// then arm instead of declaring its own, and the move checker refused the
/// program ("`d` is not initialized on every path"). The same shapes with
/// the name declared before the `if`, and nested in the then arm, passed
/// before and stay.
#[test]
fn a_merge_nested_in_an_else_arm_declares_its_local_in_an_explicit_function() {
    let mut refused = Vec::new();
    for source in [
        // An `elif` chain, by assignment and by `let`.
        "fn f(n) mem explicit -> int:\n    if n == 1:\n        d = 5\n    elif n == 2:\n\
         \n        d = 6\n    else:\n        d = 7\n    return d\n? f(1)\n? f(2)\n? f(0)\n",
        "fn f(n) mem explicit -> int:\n    if n == 1:\n        let d = 5\n    elif n == 2:\n\
         \n        let d = 6\n    else:\n        let d = 7\n    return d\n? f(1)\n? f(2)\n? f(0)\n",
        // A nested `if` in the else arm, two `elif`s, two names.
        "fn f(n) mem explicit -> int:\n    if n == 1:\n        d = 5\n    else:\n\
         \n        if n == 2:\n            d = 6\n        else:\n            d = 7\n    return d\n\
         ? f(1)\n? f(2)\n? f(0)\n",
        "fn f(n) mem explicit -> int:\n    if n == 1:\n        d = 5\n    elif n == 2:\n\
         \n        d = 6\n    elif n == 3:\n        d = 7\n    else:\n        d = 8\n    return d\n\
         ? f(1)\n? f(2)\n? f(3)\n? f(0)\n",
        "fn f(n) mem explicit -> int:\n    if n == 1:\n        d = 5\n        e = 1\n\
         \n    elif n == 2:\n        d = 6\n        e = 2\n    else:\n        d = 7\n        e = 3\n\
         \n    return d + e\n? f(1)\n? f(2)\n? f(0)\n",
        // The name declared before the `if`, and the merge nested in the then
        // arm: both passed before the repair.
        "fn f(n) mem explicit -> int:\n    let d = 0\n    if n == 1:\n        d = 5\n\
         \n    elif n == 2:\n        d = 6\n    else:\n        d = 7\n    return d\n? f(1)\n\
         ? f(2)\n? f(0)\n",
        "fn f(n) mem explicit -> int:\n    if n == 1:\n        if n == 2:\n            d = 6\n\
         \n        else:\n            d = 7\n    else:\n        d = 5\n    return d\n? f(1)\n\
         ? f(2)\n? f(0)\n",
    ] {
        // Every shape is judged: a refusal of one does not hide the others.
        let ast = azro_parser::parse(source).expect("the source parses");
        let verdict = azro_verify_pipeline::translate_module(&ast, "program", source)
            .map_err(|diagnostics| format!("{diagnostics:?}"))
            .and_then(|module| verify_module(&module).map_err(|error| error.to_string()));
        if let Err(error) = verdict {
            refused.push(format!("{source:?}: {error}"));
        }
    }
    assert!(
        refused.is_empty(),
        "{} shape(s) refused:\n{}",
        refused.len(),
        refused.join("\n")
    );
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
