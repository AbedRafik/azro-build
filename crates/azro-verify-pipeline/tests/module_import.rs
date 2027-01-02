//! The import of a module at the top level of a file (AZ-0121, slice 1): the
//! four forms of a module the native path knows bind a name and reach no
//! instruction of the Typed IR; a call of a bound name is `fsqrt` on the
//! `float` of its argument, or the constant of `pi`; an unknown module, an
//! unknown name, a bound name as a value, a local that hides the import and
//! an import inside a function are refused by name, before LLVM. An import
//! never re-binds the name of a built-in, and an import inside a block of the
//! top level is refused with the text of the gate.

use azro_ir::verify::verify_module;
use azro_ir::{Function, Module, Op};
use azro_verify_pipeline::{TranslationDiagnostic, translate_module};

fn translated(source: &str) -> Result<Module, Vec<TranslationDiagnostic>> {
    translate_module(
        &azro_parser::parse(source).expect("the source parses"),
        "program",
        source,
    )
}

/// The function `name` of `module`.
fn function<'a>(module: &'a Module, name: &str) -> &'a Function {
    module
        .functions
        .iter()
        .find(|function| function.name.as_str() == name)
        .unwrap_or_else(|| panic!("no function `{name}`"))
}

/// One line per instruction of `function`, in the order of its blocks: its
/// operation without the names of its values.
fn shape(function: &Function) -> Vec<String> {
    function
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .map(|instruction| match &instruction.op {
            Op::ConstInt(n) => format!("const.int {n}"),
            Op::ConstFloat(x) => format!("const.float {x}"),
            Op::Unary { op, .. } => format!("unary {op}"),
            Op::Binary { op, .. } => format!("binary {op}"),
            Op::Box { .. } => "box".to_owned(),
            Op::Print { .. } => "print".to_owned(),
            Op::Call { callee, .. } => format!("call {callee}"),
            other => panic!("an instruction outside the shapes of these tests: {other:?}"),
        })
        .collect()
}

/// The first diagnostic of the refusal of `source`: the construct the file
/// is refused for. A refused function or import adds a diagnostic at each
/// use of its name, which the tests that count read with [`refusal_alone`].
fn refusal(source: &str) -> TranslationDiagnostic {
    let mut diagnostics = translated(source).expect_err("the native entry refuses the file");
    assert!(!diagnostics.is_empty(), "{source:?}");
    diagnostics.remove(0)
}

/// The one diagnostic of the refusal of `source`.
fn refusal_alone(source: &str) -> TranslationDiagnostic {
    let diagnostics = translated(source).expect_err("the native entry refuses the file");
    assert_eq!(diagnostics.len(), 1, "{source:?}: {diagnostics:?}");
    diagnostics.into_iter().next().expect("one diagnostic")
}

const SQRT_OF_AN_INT: [&str; 5] = ["const.int 16", "unary i2f", "unary fsqrt", "box", "print"];

/// The four forms bind their names for the module body: `math.sqrt(16)`
/// under the name of the module, `m.pi()` under its alias, `sqrt(25)` under
/// the imported name and `root(9)` under its alias. The import statements
/// are bindings of the translation: the module body holds the instructions
/// of the four prints alone, and no other function exists.
#[test]
fn the_four_import_forms_bind_their_names_and_reach_no_instruction() {
    for (source, expected) in [
        ("import math\n? math.sqrt(16)\n", SQRT_OF_AN_INT.to_vec()),
        (
            "import math as m\n? m.pi() > 3\n",
            vec![
                "const.float 3.141592653589793",
                "const.int 3",
                "unary i2f",
                "binary fgt",
                "box",
                "print",
            ],
        ),
        (
            "from math import sqrt\n? sqrt(25)\n",
            vec!["const.int 25", "unary i2f", "unary fsqrt", "box", "print"],
        ),
        (
            "from math import sqrt as root\n? root(9)\n",
            vec!["const.int 9", "unary i2f", "unary fsqrt", "box", "print"],
        ),
    ] {
        let module = translated(source).unwrap_or_else(|diagnostics| {
            panic!("{source:?}: refused: {diagnostics:?}");
        });
        verify_module(&module).unwrap_or_else(|report| panic!("{source:?}: {report}"));
        assert_eq!(
            module.functions.len(),
            1,
            "{source:?}: the module body alone"
        );
        assert_eq!(shape(function(&module, "module")), expected, "{source:?}");
    }
}

/// The corpus case `syntax_import.az`: its four prints, and nothing else.
#[test]
fn the_corpus_case_translates_to_its_four_prints() {
    let source = "import math\n? math.sqrt(16)\nimport math as m\n? m.pi() > 3\nfrom math import \
                  sqrt\n? sqrt(25)\nfrom math import sqrt as root\n? root(9)\n";
    let module = translated(source).expect("the native entry admits the case");
    verify_module(&module).expect("the verifier admits the case");
    assert_eq!(
        shape(function(&module, "module")),
        vec![
            "const.int 16",
            "unary i2f",
            "unary fsqrt",
            "box",
            "print",
            "const.float 3.141592653589793",
            "const.int 3",
            "unary i2f",
            "binary fgt",
            "box",
            "print",
            "const.int 25",
            "unary i2f",
            "unary fsqrt",
            "box",
            "print",
            "const.int 9",
            "unary i2f",
            "unary fsqrt",
            "box",
            "print",
        ]
    );
}

/// A `float` argument takes no conversion; an `int` parameter takes `i2f`
/// inside the function that calls the name.
#[test]
fn the_square_root_of_a_float_takes_no_conversion_and_one_of_a_parameter_is_taken_inside_a_function()
 {
    let module = translated("import math\n? math.sqrt(2.5)\n").expect("admitted");
    assert_eq!(
        shape(function(&module, "module")),
        vec!["const.float 2.5", "unary fsqrt", "box", "print"]
    );
    let module =
        translated("import math\nfn root(x)\n    math.sqrt(x)\n? root(16)\n").expect("admitted");
    verify_module(&module).expect("the verifier admits the module");
    assert_eq!(
        shape(function(&module, "root")),
        vec!["unary i2f", "unary fsqrt"]
    );
    assert_eq!(
        shape(function(&module, "module")),
        vec!["const.int 16", "call @root", "box", "print"]
    );
}

/// The names bind for the whole file, as every function of the file is a
/// callee for the whole file, and a name bound twice keeps its last binding.
#[test]
fn the_names_bind_for_the_whole_file_and_the_last_binding_of_a_name_wins() {
    let module = translated("fn root(x)\n    math.sqrt(x)\nimport math\n? root(9)\n")
        .expect("a function defined before the import uses it");
    assert_eq!(
        shape(function(&module, "root")),
        vec!["unary i2f", "unary fsqrt"]
    );
    let module = translated("import math as m\nfrom math import sqrt as m\n? m(4)\n")
        .expect("the last binding wins");
    assert_eq!(
        shape(function(&module, "module")),
        vec!["const.int 4", "unary i2f", "unary fsqrt", "box", "print",]
    );
}

/// A function of the file that carries the name of an imported function is
/// the callee, as it is for the built-in `len` and `float`.
#[test]
fn a_function_of_the_file_that_carries_an_imported_name_is_the_callee() {
    let module =
        translated("from math import sqrt\nfn sqrt(x)\n    x * 2\n? sqrt(4)\n").expect("admitted");
    assert_eq!(
        shape(function(&module, "sqrt")),
        vec!["const.int 2", "binary imul"]
    );
    assert_eq!(
        shape(function(&module, "module")),
        vec!["const.int 4", "call @sqrt", "box", "print"]
    );
}

/// An import of a module the native path does not know is refused by name
/// where it stands, with the list of what is known.
#[test]
fn an_import_of_a_module_the_native_path_does_not_know_is_refused_by_name() {
    for (source, module) in [
        ("import json\n", "json"),
        ("import dict\n? dict.sum([1])\n", "dict"),
        ("import a.b\n", "a.b"),
        ("from json import pi\n", "json"),
    ] {
        let diagnostic = refusal(source);
        assert_eq!(diagnostic.function, "module", "{source:?}");
        assert_eq!((diagnostic.line, diagnostic.column), (1, 1), "{source:?}");
        assert_eq!(
            diagnostic.message,
            format!(
                "an import: the module `{module}` is not known to the native path; `math` and `list` are"
            ),
            "{source:?}"
        );
    }
    let diagnostic = refusal("? 1\nimport math\nimport math\nimport json\n");
    assert_eq!((diagnostic.line, diagnostic.column), (4, 1));
}

/// An import of a name the module does not hold is refused by name, with
/// the names it holds.
#[test]
fn an_import_of_a_name_the_module_does_not_hold_is_refused_by_name() {
    let diagnostic = refusal_alone("from math import floor\n");
    assert_eq!(diagnostic.function, "module");
    assert_eq!((diagnostic.line, diagnostic.column), (1, 1));
    assert_eq!(
        diagnostic.message,
        "an import: `floor` is not a name of the module `math`; `pi` and `sqrt` are"
    );
}

/// An import inside a function stays refused, by name, at the import.
#[test]
fn an_import_inside_a_function_is_still_refused_by_name() {
    let diagnostic = refusal_alone("import math\nfn f(x)\n    import math\n    x\n");
    assert_eq!(diagnostic.function, "f");
    assert_eq!((diagnostic.line, diagnostic.column), (3, 5));
    assert_eq!(
        diagnostic.message,
        "an import or an export inside a function"
    );
}

/// An import inside a block of the top level is refused by the native entry
/// with the text of the gate (AZ-0121; V-3 of VERIFY-68): an import binds at
/// the top level of the file alone. An import the native path refuses keeps
/// the refusal of the import itself, in a block as at the top level.
#[test]
fn an_import_inside_a_block_of_the_top_level_is_refused_by_name() {
    const IN_A_BLOCK: &str = "an import inside a block of the top level: an import binds at the top \
                              level of the file alone";
    const UNKNOWN: &str =
        "an import: the module `json` is not known to the native path; `math` and `list` are";
    for (source, message, position) in [
        (
            "let c = 1\nif c != 0\n    import math\n",
            IN_A_BLOCK,
            (3, 5),
        ),
        ("let c = 1\nif c != 0\n    import json\n", UNKNOWN, (3, 5)),
        (
            "let c = 1\nif c != 0\n    from math import sqrt\n",
            IN_A_BLOCK,
            (3, 5),
        ),
        (
            "let c = 1\nif c != 0\n    from json import sqrt\n",
            UNKNOWN,
            (3, 5),
        ),
        (
            "let c = 1\nwhile c != 0\n    import math\n",
            IN_A_BLOCK,
            (3, 5),
        ),
        (
            "let c = 1\nwhile c != 0\n    import json\n",
            UNKNOWN,
            (3, 5),
        ),
        (
            "let c = 1\nwhile c != 0\n    from math import sqrt\n",
            IN_A_BLOCK,
            (3, 5),
        ),
        (
            "let c = 1\nunless c != 0\n    import math\n",
            IN_A_BLOCK,
            (3, 5),
        ),
        (
            "let c = 1\nunless c != 0\n    import json\n",
            UNKNOWN,
            (3, 5),
        ),
        (
            "let c = 1\nunless c != 0\n    from math import sqrt\n",
            IN_A_BLOCK,
            (3, 5),
        ),
        // The other branch of each conditional, and a block inside a block.
        (
            "let c = 1\nif c != 0\n    pass\nelif c == 2\n    import math\n",
            IN_A_BLOCK,
            (5, 5),
        ),
        (
            "let c = 1\nunless c == 0\n    pass\nelse\n    import math\n",
            IN_A_BLOCK,
            (5, 5),
        ),
        (
            "let c = 1\nif c != 0\n    if c != 0\n        import math\n",
            IN_A_BLOCK,
            (4, 9),
        ),
    ] {
        let diagnostic = refusal_alone(source);
        assert_eq!(diagnostic.function, "module", "{source:?}");
        assert_eq!((diagnostic.line, diagnostic.column), position, "{source:?}");
        assert_eq!(diagnostic.message, message, "{source:?}");
    }
}

/// A name of the module outside `sqrt` and `pi` is refused by name, never
/// lowered wrongly.
#[test]
fn a_name_of_the_module_outside_the_two_is_refused_by_name() {
    let diagnostic = refusal_alone("import math\n? math.floor(1.5)\n");
    assert_eq!((diagnostic.line, diagnostic.column), (2, 3));
    assert_eq!(
        diagnostic.message,
        "a call of `floor` of the module `math`: `floor` is not a name of the module; `pi` and \
         `sqrt` are"
    );
}

/// Another number of arguments, a keyword argument and an operand of another
/// type are refused by name.
#[test]
fn another_number_of_arguments_or_another_type_is_refused_by_name() {
    for (source, message, position) in [
        (
            "import math\n? math.sqrt()\n",
            "a call of `math.sqrt` with 0 arguments, where the square root takes one",
            (2, 3),
        ),
        (
            "import math\n? math.sqrt(1, 2)\n",
            "a call of `math.sqrt` with 2 arguments, where the square root takes one",
            (2, 3),
        ),
        (
            "import math as m\n? m.pi(1)\n",
            "a call of `math.pi` with 1 argument, where it takes none",
            (2, 3),
        ),
        (
            "import math\n? math.sqrt(\"a\")\n",
            "`math.sqrt` of a `str`, where it takes an `int` or a `float`",
            (2, 13),
        ),
        (
            "from math import sqrt\n? sqrt(x = 4)\n",
            "a call with keyword arguments",
            (2, 3),
        ),
    ] {
        let diagnostic = refusal_alone(source);
        assert_eq!((diagnostic.line, diagnostic.column), position, "{source:?}");
        assert_eq!(diagnostic.message, message, "{source:?}");
    }
}

/// A bound name as a value is refused by name: the native path calls the
/// names of a module and binds no value to them.
#[test]
fn a_bound_name_as_a_value_is_refused_by_name() {
    for (source, message) in [
        (
            "import math\n? math\n",
            "`math`, which an import binds to the module `math`: the native path calls its \
             functions (`math.pi()` and `math.sqrt(x)`) and gives no value to a module",
        ),
        (
            "import list\n? list\n",
            "`list`, which an import binds to the module `list`: the native path calls its \
             functions (`list.filter(xs, f)`, `list.map(xs, f)` and `list.sum(xs)`) and gives no \
             value to a module",
        ),
        (
            "import math\n? math.sqrt\n",
            "`math.sqrt`, an attribute of the module `math`: the native path calls its names \
             (`math.pi()` and `math.sqrt(x)`) and gives no value to a module or to its functions",
        ),
        (
            "import list\n? list.sqrt\n",
            "`list.sqrt`, an attribute of the module `list`: the native path calls its names \
             (`list.filter(xs, f)`, `list.map(xs, f)` and `list.sum(xs)`) and gives no value to a \
             module or to its functions",
        ),
        (
            "from math import sqrt\n? sqrt\n",
            "`sqrt`, which an import binds to `sqrt` of the module `math`: the native path calls \
             it (`sqrt(x)`) and gives no value to a function",
        ),
    ] {
        let diagnostic = refusal_alone(source);
        assert_eq!(diagnostic.message, message, "{source:?}");
    }
}

/// A parameter or a local that carries a bound name hides the import, as it
/// hides `print`, `len` and `float`.
#[test]
fn a_local_that_carries_a_bound_name_hides_the_import() {
    for (source, function_name, message) in [
        (
            "from math import sqrt\nsqrt = 5\n? sqrt(4)\n",
            "module",
            "a call of `sqrt`, which is a local of the function",
        ),
        (
            "import math as m\nfn f(m)\n    m.sqrt(4)\n? f(1)\n",
            "f",
            "a call whose callee is not a name",
        ),
    ] {
        let diagnostic = refusal(source);
        assert_eq!(diagnostic.function, function_name, "{source:?}");
        assert_eq!(diagnostic.message, message, "{source:?}");
    }
}

/// The local hides the import (AZ-0353): `math.sqrt(16)` on a local that
/// holds an `int` is a call through R50 on the boxed local, never the
/// function of the module; the error 19 is raised at run time.
#[test]
fn a_local_that_hides_the_import_is_the_receiver_of_the_call() {
    let module = translated("import math\nmath = 5\n? math.sqrt(16)\n").expect("accepted");
    let text = azro_ir::printer::print_module(&module);
    assert!(text.contains("= instance.call %t2, \"sqrt\""), "{text}");
    assert!(!text.contains("dyn.call"), "{text}");
}

/// An import never re-binds the name of a built-in (AZ-0121; V-2 of
/// VERIFY-68): one name has one binding, so an import that binds `print`,
/// `len`, `float` or `release` is refused at the import, by name, before
/// anything translates. The statement `print(1)` and the expression
/// `print(1)` no longer resolve two ways: the built-in keeps its name.
#[test]
fn an_import_that_binds_the_name_of_a_built_in_is_refused_at_the_import() {
    for (source, name) in [
        ("from math import sqrt as print\nprint(1)\n", "print"),
        ("import math as print\nprint(1)\n", "print"),
        ("from math import pi as len\n? len([1])\n", "len"),
        ("import math as len\n", "len"),
        ("from math import pi as float\n? float(1)\n", "float"),
        ("import math as float\n", "float"),
        ("from math import sqrt as release\n", "release"),
        ("import math as release\n", "release"),
    ] {
        // The file is refused on the import alone: the name stays that of
        // the built-in for the rest of the file.
        let diagnostic = refusal_alone(source);
        assert_eq!(diagnostic.function, "module", "{source:?}");
        assert_eq!((diagnostic.line, diagnostic.column), (1, 1), "{source:?}");
        assert_eq!(
            diagnostic.message,
            format!(
                "an import: `{name}` is a name of the built-ins; the native path does not re-bind it"
            ),
            "{source:?}"
        );
    }
    // The module and the name come first: the statement is refused for what
    // is wrong with it, in the order it is written.
    for (source, message) in [
        (
            "import json as print\n",
            "an import: the module `json` is not known to the native path; `math` and `list` are",
        ),
        (
            "from math import floor as print\n",
            "an import: `floor` is not a name of the module `math`; `pi` and `sqrt` are",
        ),
    ] {
        assert_eq!(refusal_alone(source).message, message, "{source:?}");
    }
    // In a block of the top level, the import keeps its own refusal.
    let diagnostic = refusal_alone("let c = 1\nif c != 0\n    import math as print\n");
    assert_eq!(diagnostic.function, "module");
    assert_eq!((diagnostic.line, diagnostic.column), (3, 5));
    assert_eq!(
        diagnostic.message,
        "an import: `print` is a name of the built-ins; the native path does not re-bind it"
    );
}

/// The hiding of an import is positional (AZ-0121): a local hides the import
/// from its assignment on, so a use before the assignment is the import, and
/// an import never re-binds a local. An attribute call through an alias goes
/// to the module even if a function of the file carries the alias, and a
/// function of the file that carries an imported name is the callee of a
/// call by that name, whatever the order of the import and of the function.
#[test]
fn a_local_hides_the_import_from_its_assignment_on_and_an_alias_goes_to_the_module() {
    let module = translated("from math import sqrt\n? sqrt(4)\nsqrt = 5\n").expect("admitted");
    assert_eq!(
        shape(function(&module, "module")),
        vec![
            "const.int 4",
            "unary i2f",
            "unary fsqrt",
            "box",
            "print",
            "const.int 5"
        ]
    );
    let diagnostic = refusal_alone("sqrt = 5\nfrom math import sqrt\n? sqrt(4)\n");
    assert_eq!(
        diagnostic.message,
        "a call of `sqrt`, which is a local of the function"
    );
    let module = translated("import math as m\nfn m()\n    1\n? m.sqrt(4)\n").expect("admitted");
    assert_eq!(
        shape(function(&module, "module")),
        vec!["const.int 4", "unary i2f", "unary fsqrt", "box", "print"]
    );
    let module =
        translated("fn sqrt(x)\n    x * 2\nfrom math import sqrt\n? sqrt(4)\n").expect("admitted");
    assert_eq!(
        shape(function(&module, "module")),
        vec!["const.int 4", "call @sqrt", "box", "print"]
    );
}
