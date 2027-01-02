//! AZ-0353 (the decision (B-63); the slice 3 of `DYNAMIC_VALUES_PLAN.md`): a
//! method call on a receiver of a kind the translation knows to hold no
//! instance is boxed and compiled as `instance.call`: the receiver, then the
//! arguments, then the call; R50 raises the error 19 at run time. A receiver
//! the IR states to be of another managed kind — a list, a dict, a tuple, a
//! class box, a built string — is called the same way (AZ-0358, the decision
//! (B-69)): its box as it is, the rule V16 e of the verifier admitting the
//! call alone on it. The refusals that stay: a keyword argument, a call in a
//! `mem explicit` function and a call in a verified file.

use azro_ir::{Module, verify::verify_module};
use azro_verify_pipeline::TranslationDiagnostic;

fn translated(source: &str) -> Result<Module, Vec<TranslationDiagnostic>> {
    azro_verify_pipeline::translate_module(
        &azro_parser::parse(source).expect("the program parses"),
        "known_kind_receiver",
        source,
    )
}

/// The text of the Typed IR of `source`, which translates and verifies.
fn text(source: &str) -> String {
    let module = translated(source)
        .unwrap_or_else(|diagnostics| panic!("{source:?} is refused: {diagnostics:?}"));
    verify_module(&module).unwrap_or_else(|error| panic!("{source:?} does not verify: {error}"));
    azro_ir::printer::print_module(&module)
}

/// The operations that define a value of the Typed IR of `source`, in their
/// order; `source` translates and verifies.
fn ops(source: &str) -> Vec<String> {
    text(source)
        .lines()
        .filter(|line| line.contains(" = "))
        .map(|line| line.trim_start().split(' ').nth(2).unwrap_or("").to_owned())
        .collect()
}

/// The program is refused, and a diagnostic names `construct`.
fn refused(source: &str, construct: &str) {
    let diagnostics = translated(source).expect_err("the program is refused");
    assert!(
        diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message.contains(construct)),
        "{source:?}: {diagnostics:?} does not name {construct:?}"
    );
}

/// The receiver is boxed once, then the arguments, then `instance.call` on
/// the boxes. A function value is its box already, and an instance keeps the
/// path of AZ-0158: no box of the receiver.
#[test]
fn a_method_call_on_a_known_kind_receiver_is_boxed_then_called_through_r50() {
    assert_eq!(
        ops("n = 2\n? n.foo(1, \"b\")\n"),
        [
            "const.int",
            "box",
            "const.int",
            "box",
            "const.str",
            "box",
            "instance.call"
        ],
    );
    for (source, constant) in [
        ("x = 2.5\n? x.foo()\n", "const.float"),
        ("x = true\n? x.foo()\n", "const.bool"),
        ("x = null\n? x.foo()\n", "const.none"),
        ("? \"ab\".foo()\n", "const.str"),
        ("let y = 7\n? y.upper()\n", "const.int"),
    ] {
        assert_eq!(
            ops(source)[..3],
            [constant, "box", "instance.call"],
            "{source:?}"
        );
    }
    assert_eq!(
        ops("fn f(x: int)\n    return x.foo()\nf(1)\n")[..2],
        ["box", "instance.call"]
    );
    let function = ops("fn g()\n    return 1\n? g.foo()\n");
    let call = function
        .iter()
        .position(|op| op == "instance.call")
        .expect("the call");
    assert_eq!(function[call - 1], "fn.ref", "{function:?}");
    let instance = ops("class K\n    fn m(self)\n        return 1\nk = K()\n? k.m()\n");
    let call = instance
        .iter()
        .position(|op| op == "instance.call")
        .expect("the call");
    assert_eq!(instance[call - 1], "instance.new", "{instance:?}");
}

/// The refusals that stay, each by name.
#[test]
fn the_keyword_argument_the_explicit_function_and_the_verified_file_stay_refused() {
    refused(
        "n = 2\n? n.foo(x = 1)\n",
        "a call whose callee is not a name",
    );
    refused(
        "? \"ab\".lower(y = 2)\n",
        "a call whose callee is not a name",
    );
    let diagnostics = translated("fn f() mem explicit\n    n = 2\n    return n.foo()\nf()\n")
        .expect_err("refused");
    assert!(
        diagnostics.iter().any(|diagnostic| {
            diagnostic.message.contains("E-MEM-MANAGED")
                && diagnostic.message.contains("the method `foo`")
        }),
        "{diagnostics:?}"
    );
    // The gate of a verified file translates in the mode of the verification,
    // where no attribute call is translated: the file is not permitted.
    let source = "@verify all\nfn small(n)\n    return n + 1\n? small(3)\nlet n = 2\n? n.foo()\n";
    let module = azro_parser::parse(source).expect("the program parses");
    let report = azro_verify_pipeline::verify_module(
        &module,
        &azro_analysis::edition::Edition::default(),
        source,
    );
    assert!(!report.artifact_permitted, "{:?}", report.diagnostics);
    assert!(
        report
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message == "a call whose callee is not a name"),
        "{:?}",
        report.diagnostics
    );
    assert!(translated(source).is_err());
}

/// A receiver the IR states to be of another managed kind is called through
/// R50 the same way (AZ-0358, the decision (B-69)): the box of the receiver
/// as it is — no `box` for a list, a dict, a class box or a built string —
/// then the arguments boxed, then `instance.call`; the verifier admits the
/// call alone on such a box, and R50 raises the error 19 at run time with the
/// name of the kind.
#[test]
fn a_receiver_of_a_stated_managed_kind_is_called_through_r50() {
    // A dict box is its box already: the call follows it directly.
    assert_eq!(ops("d = {}\n? d.upper()\n"), ["dict.new", "instance.call"]);
    // The arguments are evaluated and boxed after the receiver, before the call.
    assert_eq!(
        ops("d = {}\n? d.upper(1, \"b\")\n"),
        [
            "dict.new",
            "const.int",
            "box",
            "const.str",
            "box",
            "instance.call"
        ]
    );
    // A list box.
    assert_eq!(
        ops("? [1].foo()\n"),
        ["const.int", "box", "list.new", "instance.call"]
    );
    assert_eq!(
        ops("xs = [1]\n? xs.push(2)\n"),
        [
            "const.int",
            "box",
            "list.new",
            "const.int",
            "box",
            "instance.call"
        ]
    );
    // A built string: the result of `str.upper` is the receiver, unboxed again.
    assert_eq!(
        ops("? \"a\".upper().lower()\n"),
        ["const.str", "box", "str.upper", "instance.call"]
    );
    // A class box.
    assert_eq!(
        ops("class K\n    pass\n? K.foo()\n"),
        ["class.new", "instance.call"]
    );
    // The call carries the name of the method, the receiver and its argument,
    // at the position of the call.
    let text = text("d = {}\n? d.upper(1)\n");
    let call = text
        .lines()
        .find(|line| line.contains("= instance.call "))
        .expect("the call");
    assert!(
        call.contains("\"upper\", [") && call.ends_with("-> dynamic @2:3"),
        "{text}"
    );
}
