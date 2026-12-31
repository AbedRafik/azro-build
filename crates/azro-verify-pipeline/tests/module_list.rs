//! The import of the module `list` (AZ-0121, slice 2): the four import forms
//! bind `map`, `filter` and `sum`; `list.map(xs, f)` is the form `list.map`
//! of `xs.map(f)` and `list.filter(xs, f)` the form `list.filter`, with the
//! same instructions; `xs |> list.map(f)` is `list.map(xs, f)`; `list.sum(xs)`
//! is a loop over the list, an `int` or a `float` by its elements; a list the
//! sum cannot decide, another number of arguments, an unknown name and a
//! callee that is no call are refused by name, before LLVM.
//! A store by index follows the elements the sum reads: a literal index
//! replaces the element, any other store, and a list a call or a lambda
//! receives, makes the sum refuse by name.

use azro_ir::verify::verify_module;
use azro_ir::{Block, Function, Module, Op, Type};
use azro_verify_pipeline::{TranslationDiagnostic, translate_module};

fn translated(source: &str) -> Result<Module, Vec<TranslationDiagnostic>> {
    translate_module(
        &azro_parser::parse(source).expect("the source parses"),
        "program",
        source,
    )
}

/// The module `source` translates to, which must pass the verifier of the
/// Typed IR.
fn accepted(source: &str) -> Module {
    let module = translated(source).unwrap_or_else(|diagnostics| {
        panic!("{source:?}: refused: {diagnostics:?}");
    });
    verify_module(&module).unwrap_or_else(|report| panic!("{source:?}: {report}"));
    module
}

fn function<'a>(module: &'a Module, name: &str) -> &'a Function {
    module
        .functions
        .iter()
        .find(|function| function.name.as_str() == name)
        .unwrap_or_else(|| panic!("no function `{name}`"))
}

/// One entry per instruction of the module body: its operation without its
/// values.
fn shape(source: &str) -> Vec<String> {
    function(&accepted(source), "module")
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .map(|instruction| match &instruction.op {
            Op::ConstInt(_) => "const.int".to_owned(),
            Op::ConstFloat(_) => "const.float".to_owned(),
            Op::ConstStr(_) => "const.str".to_owned(),
            Op::Unary { op, .. } => format!("unary {op}"),
            Op::Binary { op, .. } => format!("binary {op}"),
            Op::Box { .. } => "box".to_owned(),
            Op::Unbox { .. } => "unbox".to_owned(),
            Op::KindTest { kind, .. } => format!("kind.test {kind}"),
            Op::Print { .. } => "print".to_owned(),
            Op::ListNew { .. } => "list.new".to_owned(),
            Op::ListLen { .. } => "list.len".to_owned(),
            Op::ListGet { .. } => "list.get".to_owned(),
            Op::ListAppend { .. } => "list.append".to_owned(),
            Op::ListSet { .. } => "list.set".to_owned(),
            Op::ConstNone => "const.none".to_owned(),
            Op::ListMap { .. } => "list.map".to_owned(),
            Op::ListFilter { .. } => "list.filter".to_owned(),
            Op::FnRef { .. } => "fn.ref".to_owned(),
            Op::Call { callee, .. } => format!("call {callee}"),
            other => panic!("an instruction outside the shapes of these tests: {other:?}"),
        })
        .collect()
}

/// Whether `expected` is a subsequence of `shape`, in order.
fn holds(shape: &[String], expected: &[&str]) -> bool {
    let mut rest = shape;
    for item in expected {
        match rest.iter().position(|found| found == item) {
            Some(at) => rest = &rest[at + 1..],
            None => return false,
        }
    }
    true
}

fn assert_shape(source: &str, expected: &[&str], absent: &[&str]) {
    let shape = shape(source);
    assert!(holds(&shape, expected), "{source:?}: {shape:?}");
    for item in absent {
        assert!(
            !shape.iter().any(|found| found == item),
            "{source:?}: {shape:?}"
        );
    }
}

/// The types of the parameters of every block of the module body.
fn block_params(source: &str) -> Vec<Type> {
    function(&accepted(source), "module")
        .blocks
        .iter()
        .flat_map(|block: &Block| block.params.iter().map(|param| param.ty.clone()))
        .collect()
}

/// `source` is refused by the translation: its first diagnostic names
/// `construct` at `line`:`column`.
fn assert_refused(source: &str, construct: &str, line: u32, column: u32) {
    let mut diagnostics = translated(source).expect_err("the native entry refuses the file");
    assert!(!diagnostics.is_empty(), "{source:?}");
    let diagnostic = diagnostics.remove(0);
    assert!(
        diagnostic.message.contains(construct),
        "{source:?}: {diagnostic:?}"
    );
    assert_eq!(
        (diagnostic.line, diagnostic.column),
        (line, column),
        "{source:?}"
    );
}

const MAP_OF_A_LIST: [&str; 4] = ["list.new", "fn.ref", "list.map", "print"];

/// The four forms bind the names of `list` for the module body:
/// `list.map(xs, f)` under the name of the module, `l.filter(xs, f)` under
/// its alias, `sum(xs)` under the imported name and `m(xs, f)` under its
/// alias. A map and a filter are the forms of their method calls, and the
/// pipeline is the module call.
#[test]
fn the_four_import_forms_bind_the_names_of_list() {
    for source in [
        "import list\n? list.map([1], x => x)\n",
        "from list import map as m\n? m([1], x => x)\n",
        "import list\n? [1] |> list.map(x => x)\n",
    ] {
        assert_shape(source, &MAP_OF_A_LIST, &[]);
        assert_eq!(accepted(source).functions.len(), 2, "{source:?}");
    }
    assert_shape(
        "import list as l\n? l.filter([1], x => true)\n",
        &["list.new", "fn.ref", "list.filter", "print"],
        &[],
    );
    assert_shape(
        "from list import sum\n? sum([1])\n",
        &[
            "list.new",
            "list.len",
            "binary ilt",
            "list.get",
            "unbox",
            "binary iadd",
            "box",
            "print",
        ],
        &["kind.test", "binary fadd"],
    );
}

/// `list.map(xs, f)`, `xs.map(f)` and `xs |> list.map(f)` are one shape: the
/// instructions of the module body are the same, one by one.
#[test]
fn the_module_form_the_method_form_and_the_pipeline_are_one_shape() {
    let first = shape("import list\n? list.map([1], x => x)\n");
    assert_eq!(
        first,
        shape("import list\n? [1].map(x => x)\n"),
        "{first:?}"
    );
    assert_eq!(
        first,
        shape("import list\n? [1] |> list.map(x => x)\n"),
        "{first:?}"
    );
}

/// A callback that is not a function is boxed for the service, which refuses
/// it at run time with the error of a call of that value: the recording of
/// `list.map([1], 5)` is `` `int` is not callable ``.
#[test]
fn a_callback_that_is_not_a_function_is_boxed_for_the_service() {
    assert_shape(
        "import list\n? list.map([1], 5)\n",
        &["list.new", "const.int", "box", "list.map", "print"],
        &[],
    );
}

/// `list.sum` is a loop over the list: the count once, each element read
/// through `list.get`; an `int` list sums as `int`, a list with a `float`
/// element dispatches each element on its kind and sums as `float`, an
/// empty list gives the `int` `0`.
#[test]
fn the_sum_is_a_loop_over_the_list() {
    let ints = "import list\n? list.sum([1, 2, 3])\n";
    assert_shape(
        ints,
        &[
            "list.new",
            "list.len",
            "binary ilt",
            "list.get",
            "unbox",
            "binary iadd",
            "box",
            "print",
        ],
        &["kind.test", "unary i2f", "binary fadd", "const.float"],
    );
    assert!(!block_params(ints).contains(&Type::Float));

    let floats = "import list\n? list.sum([1, 2.5])\n";
    assert_shape(
        floats,
        &[
            "list.len",
            "binary ilt",
            "list.get",
            "kind.test AZVK_INT",
            "unbox",
            "unary i2f",
            "unbox",
            "binary fadd",
            "box",
            "print",
        ],
        &[],
    );
    let params = block_params(floats);
    assert_eq!(
        params.iter().filter(|ty| **ty == Type::Float).count(),
        3,
        "{params:?}"
    );
    assert_eq!(
        params.iter().filter(|ty| **ty == Type::Int).count(),
        1,
        "{params:?}"
    );

    // An empty list gives `0`: the loop runs no iteration.
    assert_shape(
        "import list\nxs = []\n? list.sum(xs)\n",
        &["list.new", "list.len", "binary ilt", "box", "print"],
        &[],
    );
    // An appended number joins the elements the sum knows.
    assert_shape(
        "import list\nxs = [1]\nxs.append(2)\n? list.sum(xs)\n",
        &[
            "list.append",
            "list.len",
            "list.get",
            "unbox",
            "binary iadd",
        ],
        &[],
    );
}

/// The refusals by name: a list whose elements the translation does not
/// know, an element that is not a number, another number of arguments, an
/// unknown name of `list`, and a right side that is no call.
#[test]
fn the_forms_the_slice_does_not_decide_are_refused_by_name() {
    assert_refused(
        "import list\nfn total(xs: list)\n    ? list.sum(xs)\n? total([1])\n",
        "on a list whose elements the translation does not know",
        3,
        16,
    );
    assert_refused(
        "import list\n? list.sum([1, \"a\"])\n",
        "on a list whose element is a `str`, where the sum takes numbers",
        2,
        12,
    );
    assert_refused(
        "import list\n? list.sum([1], [2])\n",
        "a call of `list.sum` with 2 arguments, where it takes one: the list",
        2,
        3,
    );
    assert_refused(
        "import list\n? list.map([1])\n",
        "a call of `list.map` with 1 argument, where it takes two",
        2,
        3,
    );
    assert_refused(
        "import list\n? list.append([1], 2)\n",
        "`append` is not a name of the module; `filter`, `map` and `sum` are",
        2,
        3,
    );
    // The bare right side is the call of the right side (AZ-0166): a
    // function of the file, a function value, a name of a module.
    accepted("fn double(x)\n    return x * 2\n\n? 5 |> double\n");
    accepted("double = x => x * 2\n? 5 |> double\n");
    accepted("import list\n? [1, 2] |> list.sum\n");
    assert_refused("? 5 |> 3\n", "a call whose callee is not a name", 1, 3);
    assert_refused(
        "? 5 |> double\n",
        "which is not a function of the file",
        1,
        3,
    );
    // An import of a module or of a name the native path does not know.
    assert_refused(
        "import dict\n",
        "the module `dict` is not known to the native path; `math` and `list` are",
        1,
        1,
    );
    assert_refused(
        "from list import append\n",
        "`append` is not a name of the module `list`; `filter`, `map` and `sum` are",
        1,
        1,
    );
}

/// A pipeline translates the call as it stands: a function of the file,
/// with its argument, and a chain of two pipelines.
#[test]
fn the_left_operand_becomes_the_first_argument_of_the_call() {
    let shape = shape("fn add(a, b)\n    a + b\n? 5 |> add(2)\n? 5 |> add(1) |> add(1)\n");
    let calls = shape.iter().filter(|op| op.starts_with("call ")).count();
    assert_eq!(calls, 3, "{shape:?}");
}

/// A store by a literal index replaces the element the sum reads: a `float`
/// stored makes the sum a `float`, an `int` stored over a `float` an `int`,
/// a number stored over a `str` admits the sum; the append and the store
/// agree on a list holding a `float` and an `int` in either order. Under a
/// condition or in a loop the store joins the element: the list may keep
/// the one it held.
#[test]
fn a_store_by_a_literal_index_follows_the_elements_the_sum_reads() {
    let float = [
        "list.new",
        "list.set",
        "list.len",
        "binary ilt",
        "list.get",
        "kind.test AZVK_INT",
        "unary i2f",
        "binary fadd",
        "box",
        "print",
    ];
    let int = [
        "list.new",
        "list.set",
        "list.len",
        "binary ilt",
        "list.get",
        "unbox",
        "binary iadd",
        "box",
        "print",
    ];
    assert_shape(
        "import list\nxs = [1, 2]\nxs[0] = 2.5\n? list.sum(xs)\n",
        &float,
        &[],
    );
    assert_shape(
        "import list\nxs = [1, 2.5]\nxs[1] = 7\n? list.sum(xs)\n",
        &int,
        &["kind.test", "binary fadd"],
    );
    assert_shape(
        "import list\nxs = [1, \"a\"]\nxs[1] = 7\n? list.sum(xs)\n",
        &int,
        &["kind.test", "binary fadd"],
    );
    // The two writers agree, whatever the order of the `float` and the `int`.
    assert_shape(
        "import list\nxs = [1, 2]\nxs[0] = 2.5\nxs.append(3)\n? list.sum(xs)\n",
        &float,
        &[],
    );
    assert_shape(
        "import list\nxs = [1, 2]\nxs.append(2.5)\nxs[0] = 3\n? list.sum(xs)\n",
        &float,
        &[],
    );
    assert_shape(
        "import list\nxs = [1, 2]\nxs.append(3)\nxs[1] = 2.5\n? list.sum(xs)\n",
        &float,
        &[],
    );
    // The program of the conditional append, verified as a whole.
    assert_shape(
        "import list\nxs = [1, 2]\nn = 0\nif n > 1\n    xs.append(2.5)\n? list.sum(xs)\n",
        &[
            "list.new",
            "list.append",
            "list.len",
            "binary ilt",
            "list.get",
            "kind.test AZVK_INT",
            "unary i2f",
            "binary fadd",
            "box",
            "print",
        ],
        &[],
    );
    // A store no path has to run keeps the `float` the list may still hold.
    assert_shape(
        "import list\nxs = [1, 2.5]\nn = 0\nif n > 1\n    xs[1] = 7\n? list.sum(xs)\n",
        &float,
        &[],
    );
    assert_shape(
        "import list\nxs = [1, 2]\nfor x in [1]\n    xs[1] = 2.5\n? list.sum(xs)\n",
        &float,
        &[],
    );
}

/// The stores the sum cannot follow are refused by name: a `str` stored by
/// a literal index (the element is no number), an index that is not a
/// literal, a literal that names no element, and a list a call or a lambda
/// receives, since the callee may change its elements. A call that receives
/// no list of the file changes nothing the sum reads.
#[test]
fn a_store_or_a_call_the_sum_cannot_follow_is_refused_by_name() {
    assert_refused(
        "import list\nxs = [1, 2]\nxs[0] = \"a\"\n? list.sum(xs)\n",
        "on a list whose element is a `str`, where the sum takes numbers",
        4,
        12,
    );
    assert_refused(
        "import list\nxs = [1, 2]\ni = 0\nxs[i] = 2.5\n? list.sum(xs)\n",
        "on a list whose elements the translation does not know",
        5,
        12,
    );
    assert_refused(
        "import list\nxs = [1, 2]\nxs[5] = 2.5\n? list.sum(xs)\n",
        "on a list whose elements the translation does not know",
        4,
        12,
    );
    assert_refused(
        "import list\nxs = [1, 2]\nxs[0] = 2.5\nxs[i] = 1\n? list.sum(xs)\n",
        "which is neither a parameter nor a local",
        4,
        4,
    );
    assert_refused(
        "import list\nfn f(ys: list)\n    ys.append(2.5)\nxs = [1, 2]\nf(xs)\n? list.sum(xs)\n",
        "on a list whose elements the translation does not know",
        6,
        12,
    );
    assert_refused(
        "import list\nfn f(zs: list)\n    zs.append(2.5)\nfn g()\n    ys = [1, 2]\n    ? list.map([1], x => f(ys))\n    ? list.sum(ys)\ng()\n",
        "on a list whose elements the translation does not know",
        7,
        16,
    );
    assert_refused(
        "import list\nxs = [1, \"a\"]\nn = 0\nif n > 1\n    xs[1] = 7\n? list.sum(xs)\n",
        "on a list whose elements the translation does not know",
        6,
        12,
    );
    assert_shape(
        "import list\nfn one()\n    return 1\nxs = [1, 2]\n? one()\n? list.sum(xs)\n",
        &["list.new", "call @one", "list.get", "unbox", "binary iadd"],
        &["kind.test"],
    );
    assert_shape(
        "import list\nxs = [1, 2]\n? list.map(xs, x => x * 2)\n? list.sum(xs)\n",
        &["list.map", "list.get", "unbox", "binary iadd"],
        &["kind.test"],
    );
}
