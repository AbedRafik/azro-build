//! AZ-0353 (the decision (B-63); the slice 3 of `DYNAMIC_VALUES_PLAN.md`): a
//! method call on a receiver of a kind the translation knows to hold no
//! instance is boxed and compiled as `instance.call`: the receiver, then the
//! arguments, then the call; R50 raises the error 19 at run time. A receiver
//! the IR states to be of another managed kind — a list, a dict, a tuple, a
//! class box, a built string — is called the same way (AZ-0358, the decision
//! (B-69)): its box as it is, the rule V16 e of the verifier admitting the
//! call alone on it. A tuple receiver follows the path too (AZ-0362, the
//! decision (B-72)): the refusal by name of AZ-0159 gives way to the call. The
//! refusals that stay: a keyword argument, a call in a `mem explicit`
//! function, a call in a verified file, and the list forms on a tuple, as on
//! any receiver that is no list.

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

/// A tuple receiver follows the path too (AZ-0362, the decision (B-72)): the
/// refusal by name of AZ-0159 gives way to `instance_call`. The tuple is its
/// box already — no `box` of the receiver — then the arguments boxed, then
/// `instance.call`, on a name bound to a tuple and on a literal alike; inside
/// a function the binding of the module body is loaded first. The verifier
/// admits the call alone on a tuple box (V16 e), and R50 raises the error 19
/// at run time with the name of the kind, `tuple`.
#[test]
fn a_method_call_on_a_tuple_receiver_is_called_through_r50() {
    // The tuple of the body: its two elements boxed, then `tuple.new`.
    let tuple = ["const.int", "box", "const.int", "box", "tuple.new"];
    // A tuple bound at the top level: the box as it is, then the call.
    assert_eq!(
        ops("t = (1, 2)\n? t.foo()\n"),
        [tuple.as_slice(), &["instance.call"]].concat()
    );
    // The arguments are evaluated and boxed after the receiver, before the call.
    assert_eq!(
        ops("t = (1, 2)\n? t.foo(1, \"b\")\n"),
        [
            tuple.as_slice(),
            &["const.int", "box", "const.str", "box", "instance.call"],
        ]
        .concat()
    );
    // A literal receiver.
    assert_eq!(
        ops("? (1, 2).foo()\n"),
        [tuple.as_slice(), &["instance.call"]].concat()
    );
    // Inside a function: the binding of the module body is loaded through its
    // slot, then the argument, then the call; the body builds the tuple.
    let function = ops("t = (1, 2)\nfn f()\n    return t.foo(1)\nf()\n");
    let call = function
        .iter()
        .position(|op| op == "instance.call")
        .expect("the call");
    assert_eq!(
        function[call - 3..=call],
        ["load.global", "const.int", "box", "instance.call"],
        "{function:?}"
    );
    assert_eq!(
        function[call + 1..],
        [tuple.as_slice(), &["call"]].concat(),
        "{function:?}"
    );
    // The call carries the name of the method, its receiver and no argument,
    // at the position of the call.
    let text = text("t = (1, 2)\n? t.foo()\n");
    let call = text
        .lines()
        .find(|line| line.contains(" = instance.call "))
        .expect("the call");
    assert!(
        call.contains("\"foo\", [") && call.ends_with("-> dynamic @2:3"),
        "{text}"
    );
}

/// The refusals that stay on a tuple receiver, each by name: the list forms
/// decide before the call, as on any receiver the translation does not know
/// to be a list, and a keyword argument keeps the refusal of a call whose
/// callee is not a name.
#[test]
fn the_list_forms_and_a_keyword_argument_stay_refused_on_a_tuple() {
    for (source, form) in [
        ("t = (1, 2)\n? t.append(3)\n", "append"),
        ("? (1, 2).append(3)\n", "append"),
        ("t = (1, 2)\n? t.map(f)\n", "map"),
        ("t = (1, 2)\n? t.filter(f)\n", "filter"),
    ] {
        refused(
            source,
            &format!("a call of `{form}` on a value the translation does not know to be a list"),
        );
    }
    refused(
        "t = (1, 2)\n? t.foo(x = 1)\n",
        "a call whose callee is not a name",
    );
}
