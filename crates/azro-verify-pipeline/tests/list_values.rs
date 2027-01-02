//! The translation of the list constructs (AZ-0099, slice 4b): the literal
//! `[a, b, ...]` is `list.new` of the boxes of its elements, the read `xs[i]`
//! is `list.get`, the store `xs[i] = v` is `list.set`, `xs.append(v)` is
//! `list.append` and `len(xs)` is `list.len`, on a value the translation
//! knows to be a list. An index that is not an `int` is boxed, and the
//! lowering checks it through R16 before the service. An index of a `str`,
//! `append` on a value that is not a known list, `len` of any other value and
//! the four list constructs inside a `mem explicit` function stay refused by
//! name, each under the name of its form; the refusal of the explicit domain
//! carries the identifier of a managed object, E-MEM-MANAGED (AZ-0145;
//! VERIFY-43, C1).

use azro_ir::{Op, Type};
use azro_verify_pipeline::{TranslationDiagnostic, translate_module};

/// The module `source` translates to, which must pass the verifier of the
/// Typed IR.
fn translated(source: &str) -> azro_ir::Module {
    let ast = azro_parser::parse(source).expect("the source parses");
    let module = translate_module(&ast, "program", source)
        .unwrap_or_else(|diagnostics| panic!("refused: {diagnostics:?}"));
    azro_ir::verify::verify_module(&module).expect("the module passes the verifier");
    module
}

fn text(source: &str) -> String {
    azro_ir::printer::print_module(&translated(source))
}

fn refused(source: &str) -> TranslationDiagnostic {
    translate_module(
        &azro_parser::parse(source).expect("the source parses"),
        "program",
        source,
    )
    .expect_err("the program is refused")
    .remove(0)
}

/// The ops of the module body, as names.
fn ops(module: &azro_ir::Module) -> Vec<String> {
    module.functions[0].blocks[0]
        .instrs
        .iter()
        .map(|instruction| match &instruction.op {
            Op::ListNew { elements } => format!("list.new {}", elements.len()),
            Op::ListLen { .. } => "list.len".to_owned(),
            Op::ListGet { .. } => "list.get".to_owned(),
            Op::ListSet { .. } => "list.set".to_owned(),
            Op::ListAppend { .. } => "list.append".to_owned(),
            Op::Box { .. } => "box".to_owned(),
            Op::Print { .. } => "print".to_owned(),
            Op::ConstNone => "const.none".to_owned(),
            Op::ConstInt(value) => format!("const.int {value}"),
            Op::ConstStr(value) => format!("const.str {value:?}"),
            _ => "other".to_owned(),
        })
        .collect()
}

/// The lines 1 to 14 of the corpus case `lists` (the line 15 waits for the
/// slice 4e): six literals (three on the line of the nested list), five
/// reads, one store and one length.
#[test]
fn the_lines_of_the_lists_case_translate_to_their_list_forms() {
    let text = text(
        "nums = [1, 2, 3]\n? nums\n? nums[0]\n? nums[2]\n? nums[-1]\n? len(nums)\nnums[1] = 20\n\
         ? nums\n? []\n? [1, \"a\", true, null]\nnested = [[1, 2], [3]]\n? nested[1][0]\n",
    );
    assert_eq!(text.matches(" = list.new ").count(), 6, "{text}");
    assert_eq!(text.matches(" = list.get ").count(), 5, "{text}");
    assert_eq!(text.matches("list.set ").count(), 1, "{text}");
    assert_eq!(text.matches(" = list.len ").count(), 1, "{text}");
    assert!(!text.contains("list.append"), "{text}");
}

/// The literal boxes its elements: an integer, the null value and a string;
/// the read of an element is a box the print takes as it is.
#[test]
fn a_literal_boxes_its_elements_and_a_read_is_a_box() {
    let ops = ops(&translated("? [1, null, \"a\"][1]\n"));
    assert_eq!(
        ops,
        [
            "const.int 1",
            "box",
            "const.none",
            "box",
            "const.str \"a\"",
            "box",
            "list.new 3",
            "const.int 1",
            "list.get",
            "print",
        ]
    );
}

/// `xs.append(v)` is `list.append`, and the value of the call is the null
/// value; `len(xs)` is `list.len` with the result `int`.
#[test]
fn append_and_len_translate_on_a_known_list() {
    let ops = ops(&translated("xs = [1, 2]\nxs.append(3)\n? xs\n? len(xs)\n"));
    assert_eq!(
        ops,
        [
            "const.int 1",
            "box",
            "const.int 2",
            "box",
            "list.new 2",
            "const.int 3",
            "box",
            "list.append",
            "const.none",
            "print",
            "list.len",
            "box",
            "print",
        ]
    );
    let module = translated("xs = []\n? len(xs)\n");
    let len = module.functions[0].blocks[0]
        .instrs
        .iter()
        .find(|instruction| matches!(instruction.op, Op::ListLen { .. }))
        .expect("list.len");
    assert_eq!(len.ty, Some(Type::Int));
}

/// An index that is not an `int` is boxed: the lowering checks it through
/// R16, and `list_index_type_error` keeps its recorded text. A negative
/// literal index is an `int`.
#[test]
fn an_index_that_is_not_an_int_is_boxed() {
    let ops = ops(&translated("nums = [1, 2]\n? nums[0.5]\n"));
    assert_eq!(
        ops[..6],
        [
            "const.int 1",
            "box",
            "const.int 2",
            "box",
            "list.new 2",
            "other",
        ]
    );
    assert_eq!(ops[6..], ["box", "list.get", "print"]);
    assert!(text("nums = [1, 2]\n? nums[-1]\n").contains("const.int -1"));
}

/// The refusals by name: an index of a `str` or of a scalar, `append` on a
/// value that is not a known list, `len` of another value, a slice of a value
/// that is not a known list, and a list literal inside a `mem explicit`
/// function. The five methods of a string translate since AZ-0171; a method
/// of a list other than `append`, `map` and `filter` is a call through R50
/// since AZ-0358 (the decision (B-69)): the list is its box already.
#[test]
fn the_constructs_outside_the_subset_are_refused_by_name() {
    for (source, construct) in [
        // The index, `len` and the slice of a `str` translate since AZ-0164.
        ("x = 1\n? x[0]\n", "an index of an `int`"),
        ("x = 1\nx.append(2)\n", "a call of `append` on a value"),
        ("? len([1, 2], 3)\n", "which is not a function of the file"),
        (
            "fn probe() mem explicit
    xs = [1]
    return 1
",
            "a list literal inside a `mem explicit` function",
        ),
    ] {
        let diagnostic = refused(source);
        assert!(
            diagnostic.message.contains(construct),
            "{source:?}: {:?} does not name {construct:?}",
            diagnostic.message
        );
    }
    // `push` is no method of a list in the subset: the call reaches R50, which
    // raises the error 19 at run time.
    let text = text("xs = [1]\n? xs.push(2)\n");
    let call = text
        .lines()
        .find(|line| line.contains("= instance.call "))
        .expect("the call reaches R50");
    assert!(
        call.contains("\"push\", [") && !text.contains("list.append"),
        "{text}"
    );
}

/// The identifier of the refusal of a managed object inside a `mem explicit`
/// function, as the diagnostics of the translation carry it (AZ-0145).
const MEM_MANAGED: &str = "E-MEM-MANAGED";

/// The diagnostic of the refusal of `source`, whose function `f` is `mem
/// explicit`: the native entry refuses the file with that one diagnostic,
/// at `line:column`, and the message names the `form` of the construct
/// refused, the rule and the identifier (VERIFY-43, C1; VERIFY-46, V46-7).
fn refused_managed(source: &str, form: &str, line: u32, column: u32) -> TranslationDiagnostic {
    let diagnostics = translate_module(
        &azro_parser::parse(source).expect("the source parses"),
        "program",
        source,
    )
    .expect_err("the native entry refuses the file");
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    let diagnostic = diagnostics.into_iter().next().expect("one diagnostic");
    assert_eq!(diagnostic.function, "f", "{diagnostic:?}");
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (line, column),
        "{diagnostic:?}"
    );
    // The form refused is named, beside the function that refuses it.
    let named = format!("{form} inside a `mem explicit` function");
    for part in [
        MEM_MANAGED,
        named.as_str(),
        "a `mem explicit` function creates no managed object",
    ] {
        assert!(
            diagnostic.message.contains(part),
            "{:?} does not name {part:?}",
            diagnostic.message
        );
    }
    diagnostic
}

/// A list literal inside a `mem explicit` function creates a list on the
/// managed heap: refused by name with E-MEM-MANAGED, at the literal.
#[test]
fn a_list_literal_inside_a_mem_explicit_function_is_refused_with_e_mem_managed() {
    refused_managed(
        "fn f() mem explicit:\n    xs = [1]\n    ? xs\n",
        "a list literal",
        2,
        10,
    );
    // The same statements in an ordinary function: the refusal is that of
    // the explicit domain alone.
    translated("fn g():\n    xs = [1]\n    ? xs\n");
}

/// The read of an element inside a `mem explicit` function roots the
/// element and reads a managed list: refused by name with E-MEM-MANAGED, at
/// the index.
#[test]
fn an_index_inside_a_mem_explicit_function_is_refused_with_e_mem_managed() {
    refused_managed(
        "fn f(xs) mem explicit -> int:\n    return xs[0]\n",
        "an index of a list",
        2,
        12,
    );
    translated("xs = [1]\n? xs[0]\n");
}

/// The store to an element inside a `mem explicit` function writes a
/// managed list: refused by name with E-MEM-MANAGED, at the statement.
#[test]
fn a_store_inside_a_mem_explicit_function_is_refused_with_e_mem_managed() {
    refused_managed(
        "fn f(xs) mem explicit -> int:\n    xs[0] = 1\n    return 1\n",
        "a store to an element of a list",
        2,
        5,
    );
    translated("xs = [1]\nxs[0] = 1\n? xs\n");
}

/// `append` inside a `mem explicit` function grows a managed list: refused
/// by name with E-MEM-MANAGED, at the call.
#[test]
fn an_append_inside_a_mem_explicit_function_is_refused_with_e_mem_managed() {
    refused_managed(
        "fn f(xs) mem explicit -> int:\n    xs.append(1)\n    return 1\n",
        "an append to a list",
        2,
        5,
    );
    translated("xs = [1]\nxs.append(2)\n? xs\n");
}

/// A list a callee annotated `-> list` returned into a `mem explicit`
/// function (AZ-0099, VERIFY-48 C4): its `len` would put the service R24 on
/// the call path of the function. The translation refuses the call itself by
/// name with E-MEM-MANAGED (AZ-0145, VERIFY-49 F3: before, the call was
/// admitted and the `len` alone was refused, at line 6 column 12), and the
/// refusal names the list the annotation declares (AZ-0320); the same
/// statements in an ordinary function translate.
#[test]
fn the_len_of_a_list_a_callee_returned_into_a_mem_explicit_function_is_refused_with_e_mem_managed()
{
    refused_managed(
        "fn build() -> list:\n    return [1]\n\nfn f() mem explicit -> int:\n    xs = build()\n    \
         return len(xs)\n",
        "a call of `build` returning a list",
        5,
        10,
    );
    translated(
        "fn build() -> list:\n    return [1]\n\nfn h() -> int:\n    xs = build()\n    return len(xs)\n",
    );
}
