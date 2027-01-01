//! AZ-0201 and AZ-0204: a module-level binding that holds a string is a
//! string to every function (the decisions (556) and (561)). `s = "abc"` at
//! the top level, or `u = "a" + "b"`, a string the module body built: inside a
//! function `len(s)`, `s[0]`, a slice, the five methods of a string
//! (AZ-0171), the repetition and `for c in s` build the string forms
//! (`str.len`, `str.get`, `str.slice`, `str.upper`, `str.split`, `str.find`,
//! `str.repeat`) on the box `load.global` reads, exactly as at the top
//! level, and the Typed IR verifies. The box is recorded among the loaded
//! strings, apart from the built strings: the string plan of the Typed IR
//! proves no string box of the read of a slot, so a comparison, a
//! concatenation, a `str` parameter and a `ret` of a result `str` keep their
//! refusals of before (pinned below, with the reason). A binding of another
//! kind keeps its rule: a list is a list in a function, and a binding the
//! module body cannot place (the result of a call of unknown result) is
//! refused by name as before.

use azro_ir::verify::verify_module;
use azro_ir::{Function, Instruction, Module, Op, ValueId};
use azro_verify_pipeline::{MODULE_BODY, TranslationDiagnostic, translate_module};

/// The refusal of a loop over `name`, whose kind the translation cannot tell
/// (AZ-0188).
fn untold(name: &str) -> String {
    format!(
        "a `for` loop over `{name}`, whose kind the compiler cannot tell: the loop needs a list, a \
         dict or a string the compiler knows"
    )
}

fn translated(source: &str) -> Result<Module, Vec<TranslationDiagnostic>> {
    let ast = azro_parser::parse(source).expect("the source parses");
    translate_module(&ast, "module_string_binding", source)
}

/// The module `source` translates to; the verifier admits it.
fn accepted(source: &str) -> Module {
    let module = translated(source).unwrap_or_else(|diagnostics| {
        panic!("{source:?} is refused: {diagnostics:?}");
    });
    verify_module(&module).unwrap_or_else(|error| panic!("{source:?} does not verify: {error}"));
    module
}

fn function<'m>(module: &'m Module, name: &str) -> &'m Function {
    module
        .functions
        .iter()
        .find(|function| function.name.as_str() == name)
        .unwrap_or_else(|| panic!("no function `{name}`"))
}

/// The instructions of function `name`, in the order of the blocks.
fn instructions<'m>(module: &'m Module, name: &str) -> Vec<&'m Instruction> {
    function(module, name)
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .collect()
}

/// The kind of an operation, as its `Debug` text spells it before its fields.
fn kind(op: &Op) -> String {
    let text = format!("{op:?}");
    text.split([' ', '{', '('])
        .next()
        .unwrap_or(&text)
        .to_owned()
}

/// The forms of the strings and of the lists function `name` builds, in the
/// order of the blocks: every `str.*`, `list.*`, `value.*`, `dyn.*` and
/// `instance.*` form.
fn forms(module: &Module, name: &str) -> Vec<String> {
    let text = azro_ir::printer::print_function(function(module, name));
    text.lines()
        .filter_map(|line| {
            let rest = line.split_once("= ")?.1;
            let mut words = rest.split(' ');
            let first = words.next()?;
            (first.starts_with("str.")
                || first.starts_with("list.")
                || first.starts_with("value.")
                || first.starts_with("dyn.")
                || first.starts_with("instance."))
            .then(|| {
                if first == "dyn.binop" {
                    format!("{first} {}", words.next().unwrap_or(""))
                } else {
                    first.to_owned()
                }
            })
        })
        .collect()
}

/// The string operand of a `str.*` form.
fn string_of(op: &Op) -> Option<&ValueId> {
    match op {
        Op::StrLen { string }
        | Op::StrGet { string, .. }
        | Op::StrSlice { string, .. }
        | Op::StrRepeat { string, .. }
        | Op::StrUpper { string }
        | Op::StrSplit { string, .. }
        | Op::StrFind { string, .. } => Some(string),
        _ => None,
    }
}

/// The instruction of function `name` which defines `value`.
fn defining<'m>(module: &'m Module, name: &str, value: &ValueId) -> &'m Instruction {
    instructions(module, name)
        .into_iter()
        .find(|instr| instr.result.as_ref() == Some(value))
        .unwrap_or_else(|| panic!("nothing defines {value}"))
}

/// Every `str.*` form of function `name` reads the box `load.global` of the
/// slot of the binding `binding` gives: the loaded box is the string.
fn on_the_loaded_box(module: &Module, name: &str, binding: &str) {
    for instr in instructions(module, name) {
        if let Some(string) = string_of(&instr.op) {
            let load = defining(module, name, string);
            assert!(
                matches!(&load.op, Op::LoadGlobal { slot } if slot.as_str() == binding),
                "`{}` reads `{string}`, which {load:?} defines, not the load of `{binding}`:\n{}",
                kind(&instr.op),
                azro_ir::printer::print_function(function(module, name))
            );
        }
    }
}

/// The first diagnostic of the refusal of `source`.
fn refusal(source: &str) -> TranslationDiagnostic {
    let mut diagnostics = translated(source).expect_err("the program is refused");
    assert!(diagnostics.len() == 1, "{source:?}: {diagnostics:?}");
    diagnostics.remove(0)
}

/// The bindings of the cases: `s = "abc"` and `let t = "hello"`, each a
/// literal the module body types `str`.
const LITERAL: &str = "s = \"abc\"\n";
const LET: &str = "let t = \"hello\"\n";

/// `len(s)`, `s[0]`, `s[1:3]` and `s.upper()` in a function build the string
/// forms on the box of the binding, and `for c in s` the index loop over
/// `str.len` and `str.get`: the forms of the top level (the test below), on
/// the box `load.global` reads. Before, `len` and the index built `list.len`
/// and `list.get`, the rule of a list, and the loop was refused by name.
#[test]
fn a_string_binding_of_the_module_is_a_string_to_a_function() {
    let source = "fn f()\n    ? len(s)\n    ? s[0]\n    ? s[1:3]\n    ? s.upper()\n    for c in s:\n        ? c\n";
    let module = accepted(&format!("{LITERAL}{source}"));
    assert_eq!(
        forms(&module, "f"),
        [
            "str.len",
            "str.get",
            "str.len",
            "str.slice",
            "str.upper",
            "str.len",
            "str.get"
        ],
        "{}",
        azro_ir::printer::print_function(function(&module, "f"))
    );
    on_the_loaded_box(&module, "f", "global.s");

    // The same forms on a binding written with `let`.
    let module = accepted(&format!(
        "{LET}fn g()\n    ? len(t)\n    ? t[0]\n    ? t[1:3]\n    ? t.upper()\n    for c in t:\n        ? c\n"
    ));
    assert_eq!(
        forms(&module, "g"),
        [
            "str.len",
            "str.get",
            "str.len",
            "str.slice",
            "str.upper",
            "str.len",
            "str.get"
        ]
    );
    on_the_loaded_box(&module, "g", "global.t");
}

/// The five methods of a string value (AZ-0171) and the repetition on the
/// box of the binding: `split`, `find` and `repeat` their forms; `contains`
/// and `in` the answer of `str.find` compared with zero, since the lowering
/// would read the membership of an unproved box as that of a list; a slice of
/// negative bounds and of a negative step its `str.slice`. A lambda of a
/// function reads the binding the same way.
#[test]
fn the_methods_and_the_repetition_of_a_module_string_in_a_function() {
    let source = "fn g()\n    ? t.split(\"l\")\n    ? t.contains(\"el\")\n    ? \"h\" in t\n    ? \"z\" not in t\n    ? t.find(\"l\")\n    ? t.repeat(2)\n    ? t * 2\n    ? t[-1]\n    ? t[::-1]\n";
    let module = accepted(&format!("{LET}{source}"));
    assert_eq!(
        forms(&module, "g"),
        [
            "str.split",
            "str.find",
            "str.find",
            "str.find",
            "str.find",
            "str.repeat",
            "str.repeat",
            "str.get",
            "str.len",
            "str.slice",
        ],
        "{}",
        azro_ir::printer::print_function(function(&module, "g"))
    );
    on_the_loaded_box(&module, "g", "global.t");
    // The three memberships: `find` at or past zero is `in` (`contains`,
    // `in`) and `find` under zero is `not in`; each compares the answer of
    // `str.find` with zero and is a `bool`, as the `dyn.binop` form is. The
    // `isub` of the slice of the negative step is no membership.
    let mut memberships = 0;
    for instr in instructions(&module, "g") {
        let Op::Binary { op, lhs, rhs } = &instr.op else {
            continue;
        };
        if !matches!(defining(&module, "g", lhs).op, Op::StrFind { .. }) {
            continue;
        }
        memberships += 1;
        assert_eq!(
            *op,
            if memberships == 3 {
                azro_ir::BinaryOp::ILt
            } else {
                azro_ir::BinaryOp::IGe
            },
            "{instr:?}"
        );
        assert!(matches!(defining(&module, "g", rhs).op, Op::ConstInt(0)));
        assert_eq!(instr.ty, Some(azro_ir::Type::Bool), "{instr:?}");
    }
    assert_eq!(memberships, 3);

    // A lambda reads the binding as its enclosing function does.
    let module = accepted(&format!(
        "{LITERAL}fn f()\n    g = () => len(s)\n    ? g()\nf()\n"
    ));
    let lambda = module
        .functions
        .iter()
        .find(|function| function.name.as_str().starts_with("<lambda"))
        .expect("the lambda");
    assert_eq!(
        forms(&module, lambda.name.as_str()),
        ["str.len"],
        "{}",
        azro_ir::printer::print_function(lambda)
    );
    on_the_loaded_box(&module, lambda.name.as_str(), "global.s");
}

/// At the top level the forms are the ones before: on the box of the literal
/// the module body binds; no `load.global` is built there.
#[test]
fn the_top_level_forms_are_unchanged() {
    let source = "s = \"abc\"\n? len(s)\n? s[0]\n? s[1:3]\n? s.upper()\nfor c in s:\n    ? c\n";
    let module = accepted(source);
    let body = azro_ir::printer::print_function(function(&module, MODULE_BODY));
    assert!(!body.contains("load.global"), "{body}");
    assert_eq!(
        forms(&module, MODULE_BODY),
        [
            "str.len",
            "str.get",
            "str.len",
            "str.slice",
            "str.upper",
            "str.len",
            "str.get"
        ],
        "{body}"
    );
    // Each form reads a box of the `const.str`.
    for instr in instructions(&module, MODULE_BODY) {
        if let Some(string) = string_of(&instr.op) {
            let boxed = defining(&module, MODULE_BODY, string);
            let Op::Box { operand } = &boxed.op else {
                panic!("{boxed:?}")
            };
            assert!(
                matches!(defining(&module, MODULE_BODY, operand).op, Op::ConstStr(_)),
                "{boxed:?}"
            );
        }
    }
}

/// A binding of another kind keeps its rule: a list the module body binds is
/// a list inside a function (`list.len`, `list.get` and the index loop of a
/// list), on the box the binding loads.
#[test]
fn a_list_binding_is_still_a_list_in_a_function() {
    let module = accepted(
        "xs = [1, 2]\nfn g()\n    ? len(xs)\n    ? xs[0]\n    for x in xs:\n        ? x\n? g()\n",
    );
    assert_eq!(
        forms(&module, "g"),
        ["list.len", "list.get", "list.len", "list.get"],
        "{}",
        azro_ir::printer::print_function(function(&module, "g"))
    );
    for instr in instructions(&module, "g") {
        match &instr.op {
            Op::ListLen { list } | Op::ListGet { list, .. } => {
                let load = defining(&module, "g", list);
                assert!(
                    matches!(&load.op, Op::LoadGlobal { slot } if slot.as_str() == "global.xs")
                );
            }
            _ => {}
        }
    }
}

/// A string the module body built and a binding holds (AZ-0204, the decision
/// (561)): a concatenation, a repetition or an interpolation of a non-constant
/// is typed `dynamic` by the module body, and the body publishes it among its
/// built strings; inside a function the services of a string take it as they
/// take a literal binding — `len`, the index, `upper` and the loop build
/// their string forms on the box of its slot — and the Typed IR verifies.
/// Before, `len` and the index built `list.len` and `list.get` and the loop
/// was refused by name.
#[test]
fn a_string_the_module_body_built_is_a_string_to_every_function() {
    let cases: &[(&str, &str, &str, &[&str])] = &[
        (
            "u = \"a\" + \"b\"\n",
            "global.u",
            "fn k()\n    ? len(u)\n    ? u[0]\n    ? u.upper()\n    for c in u:\n        ? c\n",
            &["str.len", "str.get", "str.upper", "str.len", "str.get"],
        ),
        (
            "v = \"ab\" * 2\n",
            "global.v",
            "fn k()\n    ? len(v)\n    ? v[1]\n    ? v.upper()\n",
            &["str.len", "str.get", "str.upper"],
        ),
        (
            "a = 1\nw = $\"x${a}y\"\n",
            "global.w",
            "fn k()\n    ? len(w)\n    ? w.find(\"y\")\n",
            &["str.len", "str.find"],
        ),
    ];
    for (binding, slot, source, expected) in cases {
        let module = accepted(&format!("{binding}{source}"));
        let forms = forms(&module, "k");
        assert_eq!(forms, *expected, "{binding}{source}");
        on_the_loaded_box(&module, "k", slot);
    }
}

/// A binding the module body cannot place keeps its rule: the result of a call
/// of unknown result is read as any box of unstated kind (`list.len`, refused
/// at run time by the service), and a loop over it is refused by name
/// (AZ-0188).
#[test]
fn a_binding_the_module_body_cannot_place_keeps_its_rule() {
    let module = accepted("fn make(n)\n    ? n\nt = make(1)\nfn h()\n    ? len(t)\n? h()\n");
    assert_eq!(
        forms(&module, "h"),
        ["list.len"],
        "{}",
        azro_ir::printer::print_function(function(&module, "h"))
    );
    let diagnostic =
        refusal("fn make(n)\n    ? n\nt = make(1)\nfn h()\n    for c in t:\n        ? c\n");
    assert!(
        diagnostic.function == "h" && diagnostic.message == untold("t"),
        "{diagnostic:?}"
    );
}

/// A binding of the result of a function annotated `-> str` is typed `str` by
/// the module body: a string to a function as a literal is.
#[test]
fn a_binding_a_str_function_returns_is_a_string_to_a_function() {
    let module = accepted(
        "fn make()\n    return \"ab\"\nt = make()\nfn h()\n    ? len(t)\n    ? t[1]\n? h()\n",
    );
    assert_eq!(forms(&module, "h"), ["str.len", "str.get"]);
    on_the_loaded_box(&module, "h", "global.t");
}

/// A value which merges two boxes of module-level strings stays a loaded
/// string: the loop and the services of a string take it.
#[test]
fn a_merge_of_two_module_strings_stays_a_loaded_string() {
    let source = "s = \"abc\"\nu = \"hello\"\nk = 1\nfn f()\n    t = s if k else u\n    ? len(t)\n    for c in t:\n        ? c\n?f()\n";
    let module = accepted(source);
    let text = azro_ir::printer::print_function(function(&module, "f"));
    // The two arms pass the loaded boxes to the block of the merge.
    assert!(
        text.contains("load.global $global.s")
            && text.contains("load.global $global.u")
            && text
                .lines()
                .any(|line| line.trim_start().starts_with("jump ") && line.contains("(%global.")),
        "{text}"
    );
    assert_eq!(
        forms(&module, "f"),
        ["str.len", "str.len", "str.get"],
        "{text}"
    );
}

/// The text forms keep building boxes the string plan proves: `str(t)` and a
/// part of an interpolation take the `value.text` of the loaded box, which
/// concatenates and compares as before, never the loaded box itself.
#[test]
fn the_text_forms_build_proven_string_boxes() {
    let module = accepted(&format!(
        "{LET}fn g()\n    ? str(t)\n    ? $\"x${{t}}y\"\n    ? $\"x$t\"\n? g()\n"
    ));
    assert_eq!(
        forms(&module, "g"),
        [
            "value.text",
            "value.text",
            "dyn.binop AZOP_ADD",
            "dyn.binop AZOP_ADD",
            "value.text",
            "dyn.binop AZOP_ADD"
        ]
    );
    for instr in instructions(&module, "g") {
        if let Op::DynBinop { lhs, rhs, .. } = &instr.op {
            for operand in [lhs, rhs] {
                let defining = defining(&module, "g", operand);
                assert!(
                    matches!(
                        defining.op,
                        Op::ValueText { .. } | Op::Box { .. } | Op::DynBinop { .. }
                    ),
                    "{defining:?}"
                );
            }
        }
    }
}

/// The box of a module-level string is no string box on the rules of the
/// string plan of the Typed IR (the read of a slot): the forms the plan
/// decides keep their refusals of before, until the plan proves it.
#[test]
fn the_forms_the_string_plan_decides_keep_their_refusals() {
    // A comparison: the verifier refuses the `dynamic` operand.
    for source in [
        "s = \"abc\"\nfn f()\n    ? s == \"abc\"\nf()\n",
        "s = \"abc\"\nfn f()\n    ? \"abc\" == s\nf()\n",
    ] {
        let error = verify_module(&translated(source).expect("the module translates"))
            .expect_err("the verifier refuses the comparison");
        assert!(
            error.id == "V2" && error.message.contains("a string box"),
            "{source:?}: {error}"
        );
    }
    // A `str` parameter: the verifier refuses the argument.
    let source = "s = \"abc\"\nfn h(p: str)\n    ? len(p)\nfn f()\n    ? h(s)\nf()\n";
    let error = verify_module(&translated(source).expect("the module translates"))
        .expect_err("the verifier refuses the argument");
    assert!(
        error.id == "V2" && error.message.contains("call needs str"),
        "{error}"
    );

    // A concatenation: the `dyn.binop` of two boxes, which the lowering
    // refuses for the unproved operand, as for a box of unstated kind; on a
    // string the module body built and bound as on a literal binding
    // (AZ-0204: the narrow predicate stays).
    for binding in ["s = \"abc\"\n", "s = \"a\" + \"b\"\n"] {
        let module = accepted(&format!("{binding}fn f()\n    ? s + \"d\"\nf()\n"));
        assert_eq!(forms(&module, "f"), ["dyn.binop AZOP_ADD"], "{binding}");
    }

    // A `return` of a function annotated `-> str`: refused, by the
    // translation or by the verifier, since the plan proves nothing of the
    // box of the binding.
    let source = "s = \"abc\"\nfn r() -> str\n    return s\n";
    match translated(source) {
        Err(diagnostics) => assert!(
            diagnostics
                .iter()
                .any(|diagnostic| diagnostic.function == "r"
                    && diagnostic.message.contains("a function annotated `-> str`")),
            "{diagnostics:?}"
        ),
        Ok(module) => {
            let error = verify_module(&module).expect_err("the verifier refuses the return");
            assert!(error.id == "V7" || error.id == "V2", "{error}");
        }
    }
}
