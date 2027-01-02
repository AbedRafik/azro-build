//! The translation of a class (AZ-0158): a class declared at the top level
//! of the file becomes a descriptor of the module, its methods functions of
//! the module with `self` a box, and the statements of the body the five
//! forms of the class — `class.new` at the declaration, `instance.new` at a
//! call of the class, `instance.get`, `instance.set` and `instance.call` on
//! an instance. Every module the translation gives passes the verifier of
//! the Typed IR, and every refusal of the design is named where it stands.
//! Runs without LLVM.

use azro_ir::{Op, Type};
use azro_verify_pipeline::{TranslationDiagnostic, translate_module};

fn translated(source: &str) -> Result<azro_ir::Module, Vec<TranslationDiagnostic>> {
    let module = azro_parser::parse(source).expect("the source parses");
    translate_module(&module, "program", source)
}

fn module_of(source: &str) -> azro_ir::Module {
    let module = translated(source).unwrap_or_else(|diagnostics| {
        panic!("refused: {diagnostics:?}");
    });
    azro_ir::verify::verify_module(&module).expect("the verifier accepts the module");
    module
}

fn refusal(source: &str) -> TranslationDiagnostic {
    let mut diagnostics = translated(source).expect_err("the source is refused");
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    diagnostics.remove(0)
}

/// The function `name` of the module.
fn function<'m>(module: &'m azro_ir::Module, name: &str) -> &'m azro_ir::Function {
    module
        .functions
        .iter()
        .find(|function| function.name.as_str() == name)
        .unwrap_or_else(|| panic!("no function {name}"))
}

/// The module body `@module`.
fn body(module: &azro_ir::Module) -> &azro_ir::Function {
    function(module, "module")
}

/// The operations of `function`, in order.
fn ops(function: &azro_ir::Function) -> Vec<&Op> {
    function
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .map(|instruction| &instruction.op)
        .collect()
}

const POINT: &str = "class Point\n    fn __init__(self, x, y)\n        self.x = x\n        self.y = y\n    \
                     fn sum(self)\n        return self.x + self.y\nlet p = Point(1, 2)\n? p.x\n? p.sum()\n\
                     p.x = 10\n? p.sum()\n";

#[test]
fn a_class_of_the_top_level_is_a_descriptor_of_the_module() {
    let module = module_of(POINT);
    assert_eq!(module.classes.len(), 1);
    let class = &module.classes[0];
    assert_eq!(class.name.as_str(), "Point");
    assert!(class.base.is_none());
    // The shape: what the methods assign through `self`, in source order.
    assert_eq!(class.fields, ["x", "y"]);
    let methods: Vec<(&str, &str)> = class
        .methods
        .iter()
        .map(|(name, function)| (name.as_str(), function.as_str()))
        .collect();
    assert_eq!(
        methods,
        [
            ("__init__", "<class Point>.__init__"),
            ("sum", "<class Point>.sum")
        ]
    );
}

#[test]
fn every_method_is_a_function_of_the_module_whose_first_parameter_is_a_box() {
    let module = module_of(POINT);
    let init = function(&module, "<class Point>.__init__");
    let params: Vec<(&str, Type)> = init
        .params
        .iter()
        .map(|param| (param.name.as_str(), param.ty.clone()))
        .collect();
    assert_eq!(
        params,
        [
            ("self.p", Type::Dynamic),
            // The parameters of the constructor are boxes of any kind
            // (TYPES-23): the arguments reach it at run time.
            ("x.p", Type::Dynamic),
            ("y.p", Type::Dynamic)
        ]
    );
    // The constructor returns nothing; `sum` returns the box of its sum (the
    // arithmetic on two fields is a dynamic operation since AZ-0354).
    assert_eq!(init.result, Type::None);
    let sum = function(&module, "<class Point>.sum");
    assert_eq!(sum.params[0].name.as_str(), "self.p");
    assert_eq!(sum.params[0].ty, Type::Dynamic);
    assert_eq!(sum.result, Type::Dynamic);
    // No function of the file carries the bare name of a method.
    assert!(module.functions.iter().all(|f| f.name.as_str() != "sum"));
}

#[test]
fn the_methods_read_assign_and_call_through_the_instance_forms() {
    let module = module_of(POINT);
    let init = ops(function(&module, "<class Point>.__init__"));
    assert!(
        matches!(
            init.as_slice(),
            [
                Op::InstanceSet { name: first, .. },
                Op::InstanceSet { name, .. }
            ] if first == "x" && name == "y"
        ),
        "{init:?}"
    );
    // `self.x + self.y`: two reads and one dynamic addition on the two
    // boxes (AZ-0354: no unboxing, R12 decides at run time).
    let sum = ops(function(&module, "<class Point>.sum"));
    assert!(
        matches!(
            sum.as_slice(),
            [
                Op::InstanceGet { name, .. },
                Op::InstanceGet { name: second, .. },
                Op::DynBinop { op: azro_ir::OperatorCode::Add, .. }
            ] if name == "x" && second == "y"
        ),
        "{sum:?}"
    );
}

#[test]
fn the_module_body_declares_constructs_reads_calls_and_stores() {
    let module = module_of(POINT);
    let ops = ops(body(&module));
    let forms: Vec<&str> = ops
        .iter()
        .map(|op| match op {
            Op::ClassNew { .. } => "class.new",
            Op::InstanceNew { .. } => "instance.new",
            Op::InstanceGet { .. } => "instance.get",
            Op::InstanceSet { .. } => "instance.set",
            Op::InstanceCall { .. } => "instance.call",
            _ => "-",
        })
        .filter(|form| *form != "-")
        .collect();
    assert_eq!(
        forms,
        [
            "class.new",
            "instance.new",
            "instance.get",
            "instance.call",
            "instance.set",
            "instance.call"
        ]
    );
    // The constructor takes the two boxed arguments.
    let Some(Op::InstanceNew { class, args }) =
        ops.iter().find(|op| matches!(op, Op::InstanceNew { .. }))
    else {
        unreachable!("the body constructs");
    };
    assert_eq!(class.as_str(), "c1");
    assert_eq!(args.len(), 2);
}

#[test]
fn a_subclass_takes_the_shape_and_the_table_of_its_base() {
    let module = module_of(
        "class Animal\n    fn __init__(self, name)\n        self.name = name\n    fn speak(self)\n        \
         return self.name\nclass Dog(Animal)\n    fn speak(self)\n        return self.name\n    fn \
         fetch(self, toy)\n        self.toy = toy\n        return self.toy\nlet d = Dog(\"Rex\")\n? d.speak()\n",
    );
    let dog = &module.classes[1];
    assert_eq!(dog.name.as_str(), "Dog");
    assert_eq!(dog.base.as_ref().map(|base| base.as_str()), Some("Animal"));
    // The shape of the base first, then the names the subclass adds.
    assert_eq!(dog.fields, ["name", "toy"]);
    // The table of the base with the method of the class replacing the one
    // of the same name, and the others appended.
    let methods: Vec<(&str, &str)> = dog
        .methods
        .iter()
        .map(|(name, function)| (name.as_str(), function.as_str()))
        .collect();
    assert_eq!(
        methods,
        [
            ("__init__", "<class Animal>.__init__"),
            ("speak", "<class Dog>.speak"),
            ("fetch", "<class Dog>.fetch")
        ]
    );
    // The declaration names its base: the class box of the base, read as
    // the local of the body.
    let ops = ops(body(&module));
    assert!(matches!(
        ops.as_slice(),
        [Op::ClassNew { class: animal, base: None }, Op::ClassNew { class: dog, base: Some(base) }, ..]
            if animal.as_str() == "Animal" && dog.as_str() == "Dog" && base.as_str() == "c1"
    ));
}

#[test]
fn the_method_of_a_base_is_applied_through_the_name_of_its_class() {
    let module = module_of(
        "class Animal\n    fn __init__(self, name)\n        self.name = name\n    fn speak(self)\n        \
         return self.name\nclass Dog(Animal)\n    fn speak(self)\n        return self.name\nlet a = \
         Animal(\"Rex\")\nlet d = Dog(\"Rex\")\n? Animal.speak(d)\n? Dog.speak(a)\n",
    );
    let ops = ops(body(&module));
    // `fn.ref` of the method, then a call through its value with the
    // argument as written.
    let pairs: Vec<(&str, String)> = ops
        .iter()
        .filter_map(|op| match op {
            Op::FnRef { callee } => Some(("fn.ref", callee.as_str().to_owned())),
            Op::DynCall { args, .. } => Some(("dyn.call", args.len().to_string())),
            _ => None,
        })
        .collect();
    assert_eq!(
        pairs,
        [
            ("fn.ref", "<class Animal>".to_owned() + ".speak"),
            ("dyn.call", "1".to_owned()),
            ("fn.ref", "<class Dog>".to_owned() + ".speak"),
            ("dyn.call", "1".to_owned())
        ]
    );
    // No `instance.call`: the receiver is a class, not an instance.
    assert!(!ops.iter().any(|op| matches!(op, Op::InstanceCall { .. })));
}

#[test]
fn a_function_constructs_through_a_class_binding_and_reads_an_instance_binding() {
    let module = module_of(
        "class Point\n    fn __init__(self, x)\n        self.x = x\n    fn get(self)\n        return \
         self.x\nlet p = Point(7)\nfn read()\n    return p.x\nfn make(x)\n    let q = Point(x)\n    return \
         q.get()\n? read()\n? make(3)\np.x = 9\n? read()\n",
    );
    let read = ops(function(&module, "read"));
    assert!(matches!(
        read.as_slice(),
        [
            Op::LoadGlobal { slot },
            Op::InstanceGet { name, .. }
        ] if slot.as_str() == "global.p" && name == "x"
    ));
    let make = ops(function(&module, "make"));
    // The class box comes from the slot of the binding of the module.
    assert!(matches!(
        make.as_slice(),
        [
            Op::LoadGlobal { slot },
            Op::Box { .. },
            Op::InstanceNew { .. },
            Op::InstanceCall { name, .. }
        ] if slot.as_str() == "global.Point" && name == "get"
    ));
    // The body gives both bindings to their module-level slot, and the store
    // made at the top level is an `instance.set` on the instance of a known
    // class.
    let ops = ops(body(&module));
    assert_eq!(
        ops.iter()
            .filter(|op| matches!(op, Op::StoreBox { .. }))
            .count(),
        2
    );
    assert!(ops.iter().any(|op| matches!(
        op,
        Op::InstanceSet { name, .. } if name == "x"
    )));
}

#[test]
fn a_class_without_methods_and_a_method_without_parameters_after_self_translate() {
    let module = module_of("class Empty\n    pass\nlet e = Empty()\n? e\n");
    assert_eq!(module.classes[0].fields, Vec::<String>::new());
    assert!(module.classes[0].methods.is_empty());
    // Printing an instance is a print of its box.
    assert!(
        matches!(ops(body(&module)).as_slice(), [Op::ClassNew { .. }, Op::InstanceNew { args, .. }, Op::Print { .. }] if args.is_empty())
    );
}

#[test]
fn a_class_declared_twice_is_refused_by_name() {
    let diagnostic = refusal("class Point\n    pass\nclass Point\n    pass\n");
    assert_eq!(diagnostic.function, "module");
    assert_eq!(
        diagnostic.message,
        "a class `Point`, declared twice in the file"
    );
    assert_eq!((diagnostic.line, diagnostic.column), (3, 1));
}

#[test]
fn a_method_declared_twice_is_refused_by_name() {
    let diagnostic = refusal(
        "class Point\n    fn get(self)\n        return 1\n    fn get(self)\n        return 2\n",
    );
    assert_eq!(
        diagnostic.message,
        "the method `get` of the class `Point`, declared twice"
    );
    assert_eq!((diagnostic.line, diagnostic.column), (4, 5));
}

#[test]
fn a_parameter_of_a_method_follows_the_signature_of_a_function_of_the_file() {
    // The annotation `str` is admitted, and a default value is admitted as
    // it is for a function (AZ-0167): the method has its helper of default,
    // and a call that omits the argument binds it through R50.
    let module = module_of(
        "class Point\n    fn get(self, x = 1)\n        return x\nlet p = Point()\n? p.get()\n",
    );
    assert!(
        function(&module, "<default of x in <class Point>.get>")
            .params
            .is_empty()
    );
    let calls: Vec<&str> = ops(body(&module))
        .iter()
        .filter_map(|op| match op {
            Op::Call { callee, .. } => Some(callee.as_str()),
            _ => None,
        })
        .collect();
    assert_eq!(calls, ["<default of x in <class Point>.get>"]);
    assert!(
        ops(body(&module)).iter().any(|op| matches!(
            op,
            Op::InstanceCall { name, args, .. } if name == "get" && args.len() == 1
        )),
        "{:?}",
        ops(body(&module))
    );
    let module = module_of(
        "class Point\n    fn get(self, s: str)\n        return s\nlet p = Point()\n? p.get(\"a\")\n",
    );
    let params: Vec<Type> = function(&module, "<class Point>.get")
        .params
        .iter()
        .map(|param| param.ty.clone())
        .collect();
    assert_eq!(params, [Type::Dynamic, Type::Str]);
}

#[test]
fn an_attribute_of_a_class_box_is_outside_the_slice() {
    // `Point.sum` as a value: the attribute of a class box stays a field
    // access; the method is reached through an instance or through a call.
    let diagnostic =
        refusal("class Point\n    fn get(self)\n        return 1\nlet f = Point.get\n");
    assert_eq!(diagnostic.message, "a field access");
    assert_eq!((diagnostic.line, diagnostic.column), (4, 9));
}

#[test]
fn an_instance_is_compared_by_identity_and_by_equality_through_the_runtime() {
    let module =
        module_of("class Point\n    pass\nlet p = Point()\nlet q = Point()\n? p is q\n? p == q\n");
    let ops = ops(body(&module));
    assert_eq!(
        ops.iter()
            .filter(|op| matches!(op, Op::DynBinop { .. }))
            .count(),
        2
    );
}

#[test]
fn the_verification_still_refuses_a_class_by_name() {
    // The gate of a verified file admits no class: the module body is
    // refused as the top level names it.
    let source = "@verify all\nfn small(n)\n    return n + 1\nclass Point:\n    pass\n? small(3)\n";
    let module = azro_parser::parse(source).expect("the source parses");
    let report = azro_verify_pipeline::verify_module(
        &module,
        &azro_analysis::edition::Edition::default(),
        source,
    );
    assert!(!report.artifact_permitted);
    assert!(
        report
            .diagnostics
            .iter()
            .any(|diagnostic| diagnostic.message == "a class definition"
                && diagnostic.function == "module"),
        "{:?}",
        report.diagnostics
    );
}

/// The attribute of a lambda parameter (C1 of VERIFY-80): the translation
/// knows no class for it, so the read is an `instance.get` on the box of the
/// parameter, and the lowering dispatches on the kind at run time (a dict by
/// its key through R30, anything else through R48). `d => d.a` on dicts and
/// `d => d.x` on instances translate alike.
#[test]
fn an_attribute_of_a_lambda_parameter_is_read_through_the_instance_form() {
    for (element, name) in [("[{\"a\": 7}]", "a"), ("[Point(3)]", "x")] {
        let source = format!(
            "import list\nclass Point\n    fn __init__(self, x)\n        self.x = x\n? \
             list.map({element}, d => d.{name})\n"
        );
        let module = module_of(&source);
        let lambda = module
            .functions
            .iter()
            .find(|function| function.name.as_str().starts_with("<lambda "))
            .unwrap_or_else(|| panic!("no lambda in {source}"));
        let ops = ops(lambda);
        assert!(
            matches!(
                ops.as_slice(),
                [Op::InstanceGet { instance, name: read }] if *instance == lambda.params[0].name
                    && read == name
            ),
            "{ops:?}"
        );
    }
}

/// The refusal of a store of a name outside the shape of a class (C4 of
/// VERIFY-80): the text names the class when the translation knows it, and
/// says the class is not known otherwise.
#[test]
fn a_store_outside_the_shape_is_refused_by_the_name_of_the_class() {
    let diagnostic =
        refusal("class Point\n    fn __init__(self)\n        pass\nlet p = Point()\np.z = 1\n");
    assert_eq!((diagnostic.line, diagnostic.column), (5, 1));
    assert_eq!(
        diagnostic.message,
        "an instance of `Point` holds the attributes its methods assign through `self`: `z` \
         is not one"
    );
    let diagnostic = refusal("fn store(x)\n    x.z = 1\n");
    assert_eq!(
        diagnostic.message,
        "a store of an attribute into a value whose class is not known: an instance holds the \
         attributes its methods assign through `self`"
    );
}

/// A class whose methods assign `int` literals to its fields (AZ-0366).
const INT_FIELDS: &str = "class Point\n    fn __init__(self)\n        self.a = 1\n        self.b = \
                          2\n    fn sum(self) -> int\n        return self.a + self.b\n    fn \
                          twice_a(self) -> int\n        return self.a * 2\n    fn get(self) -> \
                          int\n        return self.a\nlet p = Point()\n? p.sum()\n";

/// A field the class states to hold an `int` — every assignment through
/// `self.f = ...` in the methods of the class is an `int` literal — is read
/// as an `int` (AZ-0366): `instance.get` then `unbox` to `int` through R16,
/// whose kind test keeps the read sound. The arithmetic on such reads is the
/// static row, so a method annotated `-> int` whose `return` is an arithmetic
/// on two fields keeps its result `int` (since AZ-0354 the arithmetic was a
/// `dyn.binop`, a box, and the annotation labelled a `dynamic` result).
#[test]
fn a_field_the_class_states_to_hold_an_int_is_read_as_an_int_and_the_sum_is_static() {
    let module = module_of(INT_FIELDS);
    let sum = function(&module, "<class Point>.sum");
    assert_eq!(sum.result, Type::Int);
    assert!(
        matches!(
            ops(sum).as_slice(),
            [
                Op::InstanceGet { name, .. },
                Op::Unbox { .. },
                Op::InstanceGet { name: second, .. },
                Op::Unbox { .. },
                Op::Binary {
                    op: azro_ir::BinaryOp::IAdd,
                    ..
                }
            ] if name == "a" && second == "b"
        ),
        "{sum:?}"
    );
    // A stated field beside a scalar, and a stated field returned alone.
    let twice = ops(function(&module, "<class Point>.twice_a"));
    assert_eq!(
        (
            twice
                .iter()
                .filter(|op| matches!(op, Op::Unbox { .. }))
                .count(),
            twice
                .iter()
                .filter(|op| matches!(
                    op,
                    Op::Binary {
                        op: azro_ir::BinaryOp::IMul,
                        ..
                    }
                ))
                .count(),
            twice
                .iter()
                .filter(|op| matches!(op, Op::DynBinop { .. }))
                .count()
        ),
        (1, 1, 0),
        "{twice:?}"
    );
    let get = function(&module, "<class Point>.get");
    assert_eq!(get.result, Type::Int);
    assert!(
        matches!(
            ops(get).as_slice(),
            [Op::InstanceGet { .. }, Op::Unbox { .. }]
        ),
        "{get:?}"
    );
    // The same read on an instance the module body knows.
    let module = module_of(
        "class Point\n    fn __init__(self)\n        self.a = 1\n        self.b = 2\nlet p = \
         Point()\n? p.a + p.b\n",
    );
    let lines: Vec<String> = azro_ir::printer::print_module(&module)
        .lines()
        .filter(|line| line.contains("dyn.binop") || line.contains("iadd"))
        .map(str::to_owned)
        .collect();
    assert_eq!(lines.len(), 1, "{lines:?}");
    assert!(lines[0].contains("iadd"), "{lines:?}");
}

/// A field the class does not state to hold an `int` — assigned from a
/// parameter, a box of any kind — is a box the translation does not prove,
/// and the arithmetic on two such reads stays the dynamic operation.
/// At the `return` of a method annotated `-> int` its box gives an
/// `int` through one `unbox -> int`: the kind
/// test R16 raises at run time on a box of another kind, where the base
/// refused the method by name. The result of the method is `int`.
#[test]
fn a_box_at_the_return_of_a_method_annotated_int_is_unboxed_through_r16() {
    const UNSTATED: &str = "class Point\n    fn __init__(self, a, b)\n        self.a = a\n        \
                            self.b = b\n    fn ";
    for (body, expected) in [
        (
            "sum(self) -> int\n        return self.a + self.b\n",
            vec!["instance.get", "instance.get", "dyn.binop", "unbox"],
        ),
        (
            "sum(self) -> int\n        return self.a\n",
            vec!["instance.get", "unbox"],
        ),
    ] {
        let source = format!("{UNSTATED}{body}let p = Point(1, 2)\n? p.sum()\n");
        let module = module_of(&source);
        let sum = function(&module, "<class Point>.sum");
        assert_eq!(sum.result, Type::Int, "{source}");
        let printed = azro_ir::printer::print_function(sum);
        let lines: Vec<&str> = printed
            .lines()
            .filter(|line| line.contains(" = "))
            .collect();
        let names: Vec<&str> = lines
            .iter()
            .map(|line| line.trim_start().split(' ').nth(2).unwrap_or(""))
            .collect();
        assert!(names.ends_with(&expected), "{source}:\n{printed}");
        let unboxed = printed
            .lines()
            .find(|line| line.contains("unbox"))
            .expect("the `unbox` of the return");
        assert!(unboxed.contains("-> int"), "{unboxed}");
    }
    // Without the annotation the method is the one AZ-0354 admits.
    module_of(&format!(
        "{UNSTATED}sum(self)\n        return self.a + self.b\nlet p = Point(1, 2)\n? p.sum()\n"
    ));
}

/// A subclass that assigns another kind to a field withdraws the statement
/// of its base (AZ-0366): the method of the base runs on the instances of the
/// subclass, so its read of the field is a box again and its arithmetic takes
/// the dynamic operation of AZ-0354. A subclass that assigns `int` literals
/// keeps the statement of its base.
#[test]
fn a_subclass_that_assigns_another_kind_withdraws_the_statement_of_its_base() {
    const BASE: &str = "class Base\n    fn __init__(self)\n        self.a = 1\n        self.b = \
                        2\n    fn sum(self)\n        return self.a + self.b\n";
    let module = module_of(&format!(
        "{BASE}class Derived(Base)\n    fn __init__(self)\n        self.a = \"x\"\n        \
         self.b = 2\nlet d = Derived()\n? d.sum()\n"
    ));
    let sum = function(&module, "<class Base>.sum");
    assert_eq!(sum.result, Type::Dynamic);
    let ops = ops(sum);
    assert_eq!(
        ops.iter()
            .filter(|op| matches!(op, Op::DynBinop { .. }))
            .count(),
        1,
        "{ops:?}"
    );
    assert!(
        ops.iter().all(|op| !matches!(op, Op::Binary { .. })),
        "{ops:?}"
    );
    let module = module_of(&format!(
        "{BASE}class Derived(Base)\n    fn __init__(self)\n        self.a = 3\n        \
         self.b = 4\nlet d = Derived()\n? d.sum()\n"
    ));
    assert_eq!(function(&module, "<class Base>.sum").result, Type::Int);
}
