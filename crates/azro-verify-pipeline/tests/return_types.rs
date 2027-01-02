//! The return types that translate (AZ-0191; the decision (544)): `-> str`
//! joins `int`, `list` and `dict`. Every `return` of a `-> str` function
//! gives a `str`: a literal, a parameter typed `str`, a call of a `-> str`
//! function. A computed string (a string box the Typed IR types `dynamic`)
//! is returned as the result of a `-> str` function: the verifier admits it
//! at the `ret` when the string analysis proves the box (AZ-0199). A `return`
//! of another type and a `return` without a value are refused by name. The result of a call of a
//! `-> str` function is typed `str` for its callers. `-> float` and `-> bool`
//! stay refused by name.

use azro_ir::printer::print_module;
use azro_ir::verify::verify_module;
use azro_ir::{Function, Module, Op, Terminator, Type, ValueId};
use azro_verify_pipeline::{TranslationDiagnostic, translate_module};

/// A literal, a parameter typed `str`, and a call of a `-> str` function
/// given to another.
const HELLO: &str = "fn greet() -> str\n    return \"Hello\"\nfn shout(g: str) -> str\n    \
                     return g\nfn chain() -> str\n    return shout(greet())\n? greet()\n? \
                     chain()\n";

fn translated(source: &str) -> Result<Module, Vec<TranslationDiagnostic>> {
    translate_module(
        &azro_parser::parse(source).expect("the source parses"),
        "program",
        source,
    )
}

fn refused(source: &str) -> TranslationDiagnostic {
    translated(source)
        .expect_err("the program is refused")
        .remove(0)
}

fn module(source: &str) -> Module {
    let module =
        translated(source).unwrap_or_else(|diagnostics| panic!("refused: {diagnostics:?}"));
    verify_module(&module).expect("the module passes the verifier");
    module
}

fn function<'m>(module: &'m Module, name: &str) -> &'m Function {
    module
        .functions
        .iter()
        .find(|function| function.name.as_str() == name)
        .unwrap_or_else(|| panic!("no function {name}"))
}

fn ops(module: &Module, name: &str, kept: impl Fn(&Op) -> bool) -> usize {
    function(module, name)
        .blocks
        .iter()
        .flat_map(|block| &block.instrs)
        .filter(|instruction| kept(&instruction.op))
        .count()
}

#[test]
fn a_function_annotated_str_translates_verifies_and_its_callers_read_a_str() {
    let module = module(HELLO);
    for name in ["greet", "shout", "chain"] {
        assert_eq!(function(&module, name).result, Type::Str, "{name}");
    }
    assert_eq!(ops(&module, "greet", |op| matches!(op, Op::ConstStr(_))), 1);
    assert_eq!(ops(&module, "chain", |op| matches!(op, Op::Call { .. })), 2);
    // The result of a call is typed `str`: each call is written `-> str`,
    // and the call inside `chain` gives the `str` its `return` gives.
    let calls: Vec<String> = print_module(&module)
        .lines()
        .filter(|line| line.contains("call @greet(") || line.contains("call @shout("))
        .map(str::to_owned)
        .collect();
    assert_eq!(calls.len(), 3, "{calls:?}");
    assert!(
        calls.iter().all(|line| line.contains("-> str")),
        "{calls:?}"
    );
}

#[test]
fn every_return_of_a_str_function_gives_a_str_or_is_refused_by_name() {
    let tail =
        "in `f`, a function annotated `-> str`: every `return` of the function gives a `str`";
    for (source, starts) in [
        ("fn f() -> str\n    return 1\n", "`return` of"),
        ("fn f() -> str\n    return [1]\n", "`return` of"),
    ] {
        let diagnostic = refused(source);
        assert!(
            diagnostic.message.starts_with(starts) && diagnostic.message.ends_with(tail),
            "{source:?}: {}",
            diagnostic.message
        );
        assert_eq!(
            (diagnostic.line, diagnostic.function.as_str()),
            (2, "f"),
            "{source:?}"
        );
    }
    // A `return` without a value, and a body that ends without one.
    for source in ["fn f() -> str\n    return\n", "fn f() -> str\n    ? 1\n"] {
        let diagnostic = refused(source);
        assert!(
            diagnostic.message.ends_with(tail) && diagnostic.function == "f",
            "{source:?}: {diagnostic:?}"
        );
    }
}

#[test]
fn float_and_bool_stay_refused_by_name_and_a_str_parameter_crosses_as_it_does() {
    for source in [
        "fn f() -> float\n    return 1\n",
        "fn f() -> bool\n    return 1\n",
    ] {
        let diagnostic = refused(source);
        assert!(
            diagnostic.message == "a return type other than `int`, `list`, `dict` and `str`",
            "{source:?}: {}",
            diagnostic.message
        );
        assert_eq!((diagnostic.line, diagnostic.function.as_str()), (1, "f"));
    }
    // A `str` parameter crosses a function boundary as it did (AZ-0140).
    let module = module("fn echo(s: str) -> str\n    return s\n? echo(\"a\")\n");
    assert_eq!(function(&module, "echo").result, Type::Str);
}

/// A computed string: each form a string box the Typed IR types `dynamic`,
/// returned by a function whose result is `str`. The verifier admits it at
/// the `ret` (AZ-0199, the decision (554)): the module passes, the result is
/// `str`, the `ret` gives the box itself typed `dynamic`, and no block
/// parameter typed `str` of the function hands it over.
#[derive(Clone, Copy)]
enum Computed {
    Concat,
    Slice,
    Repeat,
}

fn computed(op: &Op, kind: Computed) -> bool {
    match kind {
        Computed::Concat => matches!(op, Op::DynBinop { .. }),
        Computed::Slice => matches!(op, Op::StrSlice { .. }),
        Computed::Repeat => matches!(op, Op::StrRepeat { .. }),
    }
}

fn returned_computed(name: &str, source: &str, kind: Computed) {
    let module = module(source);
    let function = function(&module, name);
    assert_eq!(function.result, Type::Str, "{source:?}");
    assert!(
        ops(&module, name, |op| computed(op, kind)) >= 1,
        "{source:?}"
    );
    assert!(
        function
            .blocks
            .iter()
            .all(|block| block.params.iter().all(|param| param.ty != Type::Str)),
        "{source:?}: no block parameter typed `str` hands the value over"
    );
    let returned: Vec<&ValueId> = function
        .blocks
        .iter()
        .filter_map(|block| match &block.term {
            Terminator::Ret {
                value: Some(value), ..
            } => Some(value),
            _ => None,
        })
        .collect();
    assert_eq!(returned.len(), 1, "{source:?}");
    let defining = function
        .blocks
        .iter()
        .flat_map(|block| &block.instrs)
        .find(|instruction| instruction.result.as_ref() == Some(returned[0]))
        .unwrap_or_else(|| panic!("{source:?}: the returned value is defined"));
    assert_eq!(defining.ty, Some(Type::Dynamic), "{source:?}");
}

#[test]
fn a_concatenation_is_returned_by_a_str_function() {
    returned_computed(
        "f",
        "fn f(x: str) -> str\n    return x + \"!\"\n",
        Computed::Concat,
    );
}

#[test]
fn an_interpolation_is_returned_by_a_str_function() {
    returned_computed(
        "greet",
        "fn greet(name: str) -> str\n    return$\"Hello, $name\"\n",
        Computed::Concat,
    );
}

#[test]
fn a_slice_of_a_non_literal_is_returned_by_a_str_function() {
    returned_computed(
        "f",
        "fn f(x: str) -> str\n    return x[1:3]\n",
        Computed::Slice,
    );
}

#[test]
fn a_repeat_is_returned_by_a_str_function() {
    returned_computed(
        "f",
        "fn f(x: str) -> str\n    return x * 2\n",
        Computed::Repeat,
    );
}

/// The annotation `-> int` is a checked contract: a `return` of a box in a
/// function of the top level gives an
/// `int` through one `unbox -> int`, whose kind test R16 raises at run time
/// on a box of another kind. The result of the function is `int`, so a caller
/// reads an `int`: the addition beside the call is the static row, where the
/// base gave a box and the dynamic operation.
#[test]
fn a_box_at_the_return_of_an_int_function_is_unboxed_through_r16() {
    let module = module("d = {\"k\": 7}\nfn f() -> int\n    return d[\"k\"]\n? f() + 1\n");
    let f = function(&module, "f");
    assert_eq!(f.result, Type::Int);
    assert_eq!(ops(&module, "f", |op| matches!(op, Op::Unbox { .. })), 1);
    assert_eq!(
        ops(&module, "f", |op| matches!(op, Op::DictGet { .. })),
        1,
        "the box is the read of the dict"
    );
    let printed = print_module(&module);
    let unboxed = printed
        .lines()
        .find(|line| line.contains("unbox"))
        .expect("the `unbox` of the return");
    assert!(unboxed.contains("-> int"), "{unboxed}");
    // The `ret` carries the `int` the `unbox` gave.
    let returned = f
        .blocks
        .iter()
        .find_map(|block| match &block.term {
            Terminator::Ret {
                value: Some(value), ..
            } => Some(value.clone()),
            _ => None,
        })
        .expect("a `return` with a value");
    let defined_by = f
        .blocks
        .iter()
        .flat_map(|block| &block.instrs)
        .find(|instruction| instruction.result.as_ref() == Some(&returned))
        .expect("the value of the `ret` is defined in the function");
    assert!(matches!(defined_by.op, Op::Unbox { .. }), "{defined_by:?}");
    assert_eq!(
        ops(&module, "module", |op| matches!(
            op,
            Op::Binary {
                op: azro_ir::BinaryOp::IAdd,
                ..
            }
        )),
        1,
        "the caller adds an `int` to an `int`: {}",
        print_module(&module)
    );
}

/// A box that never gives an `int` — a function value — is refused by name
/// at the `return`, as the contract of a method refused every box before. A
/// merged value the translation types `dynamic` takes the kind test instead:
/// the function is admitted, and R16 raises at run time on a box of another
/// kind.
#[test]
fn a_box_that_never_gives_an_int_is_refused_at_the_return_of_an_int_function() {
    let diagnostic = refused("fn g()\n    return 1\nfn f() -> int\n    return g\n? f()\n");
    assert!(
        diagnostic.message.ends_with(
            "the annotation is a checked contract, and a value of this type is never an `int`"
        ),
        "{}",
        diagnostic.message
    );
    assert!(
        diagnostic
            .message
            .starts_with("`return` of a function in `f`"),
        "{}",
        diagnostic.message
    );
    assert_eq!((diagnostic.line, diagnostic.function.as_str()), (4, "f"));
    let module = module("c = 0\nfn f() -> int\n    return 1.0 if c else \"a\"\n? f()\n");
    let f = function(&module, "f");
    assert_eq!(f.result, Type::Int);
    let returned = f
        .blocks
        .iter()
        .find_map(|block| match &block.term {
            Terminator::Ret {
                value: Some(value), ..
            } => Some(value.clone()),
            _ => None,
        })
        .expect("a `return` with a value");
    assert!(
        f.blocks
            .iter()
            .flat_map(|block| &block.instrs)
            .any(|instruction| instruction.result.as_ref() == Some(&returned)
                && matches!(instruction.op, Op::Unbox { .. })
                && instruction.ty == Some(Type::Int)),
        "the `ret` carries the `int` of an `unbox`: {}",
        print_module(&module)
    );
}
