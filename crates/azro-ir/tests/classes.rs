//! The class forms (AZ-0158; the decisions (448) to (457)): the five forms
//! `class.new`, `instance.new`, `instance.get`, `instance.set` and
//! `instance.call` print as written, the classes of a module print before its
//! functions, the results of a `class.new` and of an `instance.new` state
//! their kind, the five forms are managed instructions whose results may
//! carry a handle, and the rule V16 refuses by name, with one failing and one
//! passing program per clause: a class declared twice, a base that is no
//! class of the module or one declared after, a class its own base; a method
//! that names no function, the module body or a function whose first
//! parameter is not `dynamic`, a method or a field declared twice; a
//! `class.new` that names no class of the module or takes a base that is no
//! box; an instance form on a value that is no box, with an argument or a
//! stored value that is no box, or with an empty name; a get and a set on a
//! box the IR states to be of another managed kind (V14), a call alone being
//! admitted on such a box (AZ-0358); a written result type other than
//! `dynamic` (R1); and one of the forms without an `err` block (V6).

use azro_ir::kinds;
use azro_ir::managed::{is_managed_instruction, managed_functions};
use azro_ir::printer::{print_instruction, print_module};
use azro_ir::strings::ModuleStrings;
use azro_ir::verify::{VerifierError, verify_module};
use azro_ir::{
    Block, ClassDesc, ClassName, ErrorCode, FnName, Function, Instruction, Kind, Label, Module, Op,
    Param, SourceLoc, Terminator, Type, ValueId,
};

fn v(name: &str) -> ValueId {
    ValueId::from(name)
}

fn ins(result: Option<&str>, ty: Option<Type>, op: Op) -> Instruction {
    Instruction {
        result: result.map(v),
        ty,
        op,
        loc: SourceLoc::new(1, 1),
    }
}

fn loc() -> SourceLoc {
    SourceLoc::new(1, 1)
}

fn function(
    name: &str,
    params: Vec<(&str, Type)>,
    result: Type,
    instrs: Vec<Instruction>,
) -> Function {
    // The `err` block exists when an instruction raises (V6).
    let raises = instrs.iter().any(|instruction| {
        matches!(
            instruction.op,
            Op::Print { .. } | Op::InstanceGet { .. } | Op::InstanceCall { .. }
        )
    });

    // A function whose result is a box returns the last box it defines.
    let returned = (result != Type::None).then(|| {
        instrs
            .iter()
            .rev()
            .find(|instruction| instruction.ty.is_some())
            .and_then(|instruction| instruction.result.clone())
    });
    let mut blocks = vec![Block {
        label: Label::from("entry"),
        params: Vec::new(),
        instrs,
        term: Terminator::Ret {
            value: returned.flatten(),
            loc: loc(),
        },
    }];
    if raises {
        blocks.push(Block {
            label: Label::from("err"),
            params: Vec::new(),
            instrs: Vec::new(),
            term: Terminator::RetErr,
        });
    }
    Function {
        name: FnName::from(name),
        params: params
            .into_iter()
            .map(|(name, ty)| Param { name: v(name), ty })
            .collect(),
        result,
        loc: None,
        slots: Vec::new(),
        blocks,
    }
}

/// The method `@<class Point>.m`: `self` as a `dynamic` first parameter.
fn method(name: &str, first: Type) -> Function {
    function(
        name,
        vec![("self.p", first)],
        Type::Dynamic,
        vec![
            ins(Some("x"), None, Op::ConstInt(1)),
            ins(Some("b"), Some(Type::Dynamic), Op::Box { operand: v("x") }),
        ],
    )
}

fn class(
    name: &str,
    base: Option<&str>,
    fields: Vec<&str>,
    methods: Vec<(&str, &str)>,
) -> ClassDesc {
    ClassDesc {
        name: ClassName::from(name),
        base: base.map(ClassName::from),
        fields: fields.into_iter().map(str::to_owned).collect(),
        methods: methods
            .into_iter()
            .map(|(m, f)| (m.to_owned(), FnName::from(f)))
            .collect(),
    }
}

fn module_of(classes: Vec<ClassDesc>, functions: Vec<Function>) -> Module {
    Module {
        classes,
        name: "classes".to_owned(),
        slots: Vec::new(),
        functions,
    }
}

/// The module body holding `instrs`, with an `err` block when `with_err`.
fn body(instrs: Vec<Instruction>, with_err: bool) -> Function {
    let mut blocks = vec![Block {
        label: Label::from("entry"),
        params: Vec::new(),
        instrs,
        term: Terminator::Ret {
            value: None,
            loc: loc(),
        },
    }];
    if with_err {
        blocks.push(Block {
            label: Label::from("err"),
            params: Vec::new(),
            instrs: Vec::new(),
            term: Terminator::RetErr,
        });
    }
    Function {
        name: FnName::from("module"),
        params: Vec::new(),
        result: Type::None,
        loc: None,
        slots: Vec::new(),
        blocks,
    }
}

/// An int box `%kb`: the constant and its box.
fn int_box(prefix: &str, value: i64) -> Vec<Instruction> {
    vec![
        ins(Some(prefix), None, Op::ConstInt(value)),
        ins(
            Some(&format!("{prefix}b")),
            Some(Type::Dynamic),
            Op::Box { operand: v(prefix) },
        ),
    ]
}

/// The five forms over the class `Point` of shape `[x, y]`: `%c = class.new
/// @Point`, `%p = instance.new %c, [%kb]`, `%x = instance.get %p, "x"`,
/// `instance.set %p, "y", %kb` and `%r = instance.call %p, "sum", [%kb]`.
fn the_five_forms() -> Vec<Instruction> {
    let mut instrs = int_box("k", 7);
    instrs.push(ins(
        Some("c"),
        Some(Type::Dynamic),
        Op::ClassNew {
            class: ClassName::from("Point"),
            base: None,
        },
    ));
    instrs.push(ins(
        Some("p"),
        Some(Type::Dynamic),
        Op::InstanceNew {
            class: v("c"),
            args: vec![v("kb")],
        },
    ));
    instrs.push(ins(
        Some("x"),
        Some(Type::Dynamic),
        Op::InstanceGet {
            instance: v("p"),
            name: "x".to_owned(),
        },
    ));
    instrs.push(ins(
        None,
        None,
        Op::InstanceSet {
            instance: v("p"),
            name: "y".to_owned(),
            value: v("kb"),
        },
    ));
    instrs.push(ins(
        Some("r"),
        Some(Type::Dynamic),
        Op::InstanceCall {
            instance: v("p"),
            name: "sum".to_owned(),
            args: vec![v("kb")],
        },
    ));
    instrs
}

/// The module of the slice: the class `Point`, its two methods and the five
/// forms in the module body.
fn accepted() -> Module {
    module_of(
        vec![class(
            "Point",
            None,
            vec!["x", "y"],
            vec![
                ("__init__", "<class Point>.__init__"),
                ("sum", "<class Point>.sum"),
            ],
        )],
        vec![
            method("<class Point>.__init__", Type::Dynamic),
            method("<class Point>.sum", Type::Dynamic),
            body(the_five_forms(), true),
        ],
    )
}

fn error_of(module: &Module) -> VerifierError {
    verify_module(module).expect_err("the verifier refuses the module")
}

/// The int box of `value`, printed: a body that raises, so its `err` block
/// is admitted (V6).
fn print_of(value: i64) -> Vec<Instruction> {
    let mut instrs = int_box("k", value);
    instrs.push(ins(None, None, Op::Print { operand: v("kb") }));
    instrs
}

/// The module with the module body holding `instrs` and the class `Point`.
fn with_body(instrs: Vec<Instruction>, with_err: bool) -> Module {
    let mut module = accepted();
    let last = module.functions.len() - 1;
    module.functions[last] = body(instrs, with_err);
    module
}

#[test]
fn the_five_forms_print_as_written() {
    let forms = the_five_forms();
    let printed: Vec<String> = forms
        .iter()
        .skip(2)
        .map(|instruction| print_instruction(instruction).trim().to_owned())
        .collect();
    assert_eq!(
        printed,
        [
            "%c = class.new @Point -> dynamic @1:1",
            "%p = instance.new %c, [%kb] -> dynamic @1:1",
            "%x = instance.get %p, \"x\" -> dynamic @1:1",
            "instance.set %p, \"y\", %kb @1:1",
            "%r = instance.call %p, \"sum\", [%kb] -> dynamic @1:1",
        ]
    );
    let based = ins(
        Some("d"),
        Some(Type::Dynamic),
        Op::ClassNew {
            class: ClassName::from("Dog"),
            base: Some(v("c")),
        },
    );
    assert_eq!(
        print_instruction(&based).trim(),
        "%d = class.new @Dog, [%c] -> dynamic @1:1"
    );
    assert_eq!(
        print_instruction(&ins(
            Some("r"),
            Some(Type::Dynamic),
            Op::InstanceCall {
                instance: v("p"),
                name: "sum".to_owned(),
                args: Vec::new(),
            }
        ))
        .trim(),
        "%r = instance.call %p, \"sum\", [] -> dynamic @1:1"
    );
}

#[test]
fn the_classes_print_before_the_functions() {
    let text = print_module(&accepted());
    assert!(
        text.contains(
            "\nclass @Point: fields [x, y], methods [__init__ = @<class Point>.__init__, \
                       sum = @<class Point>.sum]\n"
        ),
        "{text}"
    );
    let class_line = text.find("\nclass @Point").expect("the class line");
    let first_fn = text.find("\nfn @").expect("a function");
    assert!(
        class_line < first_fn,
        "the classes come before the functions"
    );
    // A class with a base names it in parentheses, as the source does.
    let module = module_of(
        vec![
            class(
                "Animal",
                None,
                vec!["name"],
                vec![("speak", "<class Animal>.speak")],
            ),
            class(
                "Dog",
                Some("Animal"),
                vec!["name"],
                vec![("speak", "<class Dog>.speak")],
            ),
        ],
        vec![
            method("<class Animal>.speak", Type::Dynamic),
            method("<class Dog>.speak", Type::Dynamic),
        ],
    );
    let text = print_module(&module);
    assert!(
        text.contains("class @Animal: fields [name], methods [speak = @<class Animal>.speak]\n")
    );
    assert!(
        text.contains("class @Dog(@Animal): fields [name], methods [speak = @<class Dog>.speak]\n")
    );
    // A class without fields or methods writes the empty lists.
    let empty = print_module(&module_of(vec![class("E", None, vec![], vec![])], vec![]));
    assert!(empty.contains("class @E: fields [], methods []\n"));
}

#[test]
fn the_module_of_the_slice_verifies() {
    assert!(verify_module(&accepted()).is_ok());
    // The base of a class declared before it is admitted, and a `class.new`
    // with a base box of a kind the IR does not state.
    let mut module = module_of(
        vec![
            class(
                "Animal",
                None,
                vec!["name"],
                vec![("__init__", "<class Animal>.__init__")],
            ),
            class("Dog", Some("Animal"), vec!["name"], vec![]),
        ],
        vec![method("<class Animal>.__init__", Type::Dynamic)],
    );
    let mut instrs = int_box("k", 1);
    instrs.push(ins(
        Some("a"),
        Some(Type::Dynamic),
        Op::ClassNew {
            class: ClassName::from("Animal"),
            base: None,
        },
    ));
    instrs.push(ins(
        Some("d"),
        Some(Type::Dynamic),
        Op::ClassNew {
            class: ClassName::from("Dog"),
            base: Some(v("a")),
        },
    ));
    module.functions.push(body(instrs, true));
    assert!(
        verify_module(&module).is_ok(),
        "{:?}",
        verify_module(&module)
    );
}

#[test]
fn the_two_creations_state_their_kind_and_the_five_forms_are_managed() {
    let forms = the_five_forms();
    assert_eq!(kinds::produced_kind(&forms[2].op), Some(Kind::Class));
    assert_eq!(kinds::produced_kind(&forms[3].op), Some(Kind::Instance));
    for instruction in &forms[2..] {
        assert!(is_managed_instruction(instruction), "{instruction:?}");
    }
    assert_eq!(kinds::kind_name(Kind::Class), "class");
    assert_eq!(kinds::kind_name(Kind::Instance), "instance");
    assert!(
        !kinds::is_managed(Kind::Instance),
        "the collection forms alone"
    );
    let module = accepted();
    let managed = managed_functions(&module.functions);
    assert!(
        managed.contains("module"),
        "the module body holds the forms"
    );
    assert!(
        !managed.contains("<class Point>.sum"),
        "a method that holds none"
    );
    assert_eq!(ErrorCode::Attribute.to_string(), "AZ_ERR_ATTRIBUTE");
}

#[test]
fn the_four_results_may_carry_a_handle() {
    let module = accepted();
    let strings = ModuleStrings::new(&module);
    let plan = strings.plan(module.functions.last().expect("the module body"));
    for id in ["c", "p", "x", "r"] {
        assert!(plan.managed.contains(id), "{id} may carry a handle");
        assert!(!plan.strings.contains(id), "{id} is no string box");
    }
}

// (a) The classes of the module.

#[test]
fn a_class_declared_twice_is_refused() {
    let module = module_of(
        vec![
            class("P", None, vec![], vec![]),
            class("P", None, vec![], vec![]),
        ],
        vec![],
    );
    let error = error_of(&module);
    assert_eq!((error.id, error.position.as_str()), ("V16", "@P"));
    assert!(
        error.message.contains("the class @P is declared twice"),
        "{error}"
    );
}

#[test]
fn a_base_that_is_no_class_of_the_module_is_refused() {
    let module = module_of(vec![class("Dog", Some("Animal"), vec![], vec![])], vec![]);
    let error = error_of(&module);
    assert_eq!((error.id, error.position.as_str()), ("V16", "@Dog"));
    assert!(
        error.message.contains(
            "the base @Animal of the class @Dog is not a class of the module declared before it"
        ),
        "{error}"
    );
}

#[test]
fn a_base_declared_after_the_class_is_refused() {
    let module = module_of(
        vec![
            class("Dog", Some("Animal"), vec![], vec![]),
            class("Animal", None, vec![], vec![]),
        ],
        vec![],
    );
    let error = error_of(&module);
    assert_eq!(error.id, "V16");
    assert!(error.message.contains("declared before it"), "{error}");
}

#[test]
fn a_class_its_own_base_is_refused() {
    let module = module_of(vec![class("P", Some("P"), vec![], vec![])], vec![]);
    let error = error_of(&module);
    assert_eq!((error.id, error.position.as_str()), ("V16", "@P"));
    assert!(
        error.message.contains("names itself as its base"),
        "{error}"
    );
}

// (b) The methods and the fields of a class.

#[test]
fn a_method_that_names_no_function_is_refused() {
    let module = module_of(vec![class("P", None, vec![], vec![("m", "nope")])], vec![]);
    let error = error_of(&module);
    assert_eq!((error.id, error.position.as_str()), ("V16", "@P"));
    assert!(
        error
            .message
            .contains("names @nope, which is not a function of the module"),
        "{error}"
    );
}

#[test]
fn a_method_that_names_the_module_body_is_refused() {
    let module = module_of(
        vec![class("P", None, vec![], vec![("m", "module")])],
        vec![body(print_of(1), true)],
    );
    let error = error_of(&module);
    assert_eq!(error.id, "V16");
    assert!(
        error.message.contains("names @module, the module body"),
        "{error}"
    );
}

#[test]
fn a_method_whose_first_parameter_is_not_dynamic_is_refused() {
    let module = module_of(
        vec![class("P", None, vec![], vec![("m", "<class P>.m")])],
        vec![method("<class P>.m", Type::Int)],
    );
    let error = error_of(&module);
    assert_eq!(error.id, "V16");
    assert!(
        error
            .message
            .contains("whose first parameter %self.p is int and not the instance of type dynamic"),
        "{error}"
    );
    // A method without a parameter is refused the same way.
    let module = module_of(
        vec![class("P", None, vec![], vec![("m", "<class P>.m")])],
        vec![function("<class P>.m", vec![], Type::None, vec![])],
    );
    let error = error_of(&module);
    assert!(
        error.message.contains("has no parameter for its instance"),
        "{error}"
    );
}

#[test]
fn a_method_or_a_field_declared_twice_is_refused() {
    let twice = |fields: Vec<&str>, methods: Vec<(&str, &str)>| {
        error_of(&module_of(vec![class("P", None, fields, methods)], vec![]))
    };
    let error = twice(vec!["x", "x"], vec![]);
    assert_eq!(error.id, "V16");
    assert!(
        error
            .message
            .contains("the field x of the class @P is declared twice"),
        "{error}"
    );
    let module = module_of(
        vec![class(
            "P",
            None,
            vec![],
            vec![("m", "<class P>.m"), ("m", "<class P>.m")],
        )],
        vec![method("<class P>.m", Type::Dynamic)],
    );
    let error = error_of(&module);
    assert_eq!(error.id, "V16");
    assert!(
        error
            .message
            .contains("the method m of the class @P is declared twice"),
        "{error}"
    );
}

// (c) The `class.new` forms.

#[test]
fn a_class_new_that_names_no_class_is_refused() {
    let module = with_body(
        vec![ins(
            Some("c"),
            Some(Type::Dynamic),
            Op::ClassNew {
                class: ClassName::from("Nope"),
                base: None,
            },
        )],
        true,
    );
    let error = error_of(&module);
    assert_eq!(
        (error.id, error.position.as_str()),
        ("V16", "@module/entry/0")
    );
    assert!(
        error
            .message
            .contains("class.new names @Nope, which is not a class of the module"),
        "{error}"
    );
}

#[test]
fn a_class_new_whose_base_is_no_box_is_refused() {
    let module = with_body(
        vec![
            ins(Some("k"), None, Op::ConstInt(1)),
            ins(
                Some("c"),
                Some(Type::Dynamic),
                Op::ClassNew {
                    class: ClassName::from("Point"),
                    base: Some(v("k")),
                },
            ),
        ],
        true,
    );
    let error = error_of(&module);
    assert_eq!(error.id, "V16");
    assert!(
        error
            .message
            .contains("class.new takes a box for the base and got int"),
        "{error}"
    );
}

// (d) The operands of the instance forms.

#[test]
fn an_instance_form_on_a_value_that_is_no_box_is_refused() {
    let int = vec![
        ins(Some("k"), None, Op::ConstInt(1)),
        ins(Some("n"), None, Op::ConstInt(2)),
    ];
    let cases: Vec<Op> = vec![
        Op::InstanceNew {
            class: v("k"),
            args: vec![],
        },
        Op::InstanceGet {
            instance: v("k"),
            name: "x".to_owned(),
        },
        Op::InstanceSet {
            instance: v("k"),
            name: "x".to_owned(),
            value: v("b"),
        },
        Op::InstanceCall {
            instance: v("k"),
            name: "sum".to_owned(),
            args: vec![],
        },
    ];
    for op in cases {
        let mut instrs = int.clone();
        instrs.push(ins(
            Some("b"),
            Some(Type::Dynamic),
            Op::Box { operand: v("n") },
        ));
        let with_result = !matches!(op, Op::InstanceSet { .. });
        let creation = matches!(op, Op::InstanceNew { .. });
        instrs.push(ins(
            with_result.then_some("r"),
            with_result.then_some(Type::Dynamic),
            op,
        ));
        let error = error_of(&with_body(instrs, true));
        assert_eq!(error.id, "V16", "{error}");
        let role = if creation {
            "the class"
        } else {
            "the instance"
        };
        assert!(
            error
                .message
                .contains(&format!("takes a box for {role} and got int")),
            "{error}"
        );
    }
    // A creation on a box: the class is a box.
    let mut instrs = vec![ins(Some("k"), None, Op::ConstInt(1))];
    instrs.push(ins(
        Some("p"),
        Some(Type::Dynamic),
        Op::InstanceNew {
            class: v("k"),
            args: vec![],
        },
    ));
    let error = error_of(&with_body(instrs, true));
    assert!(
        error
            .message
            .contains("instance.new takes a box for the class and got int"),
        "{error}"
    );
}

#[test]
fn an_argument_or_a_stored_value_that_is_no_box_is_refused() {
    let mut instrs = int_box("k", 1);
    instrs.push(ins(Some("k2"), None, Op::ConstInt(2)));
    instrs.push(ins(
        Some("p"),
        Some(Type::Dynamic),
        Op::InstanceNew {
            class: v("kb"),
            args: vec![v("k2")],
        },
    ));
    let error = error_of(&with_body(instrs, true));
    assert_eq!(error.id, "V16");
    assert!(
        error
            .message
            .contains("instance.new takes a box for argument 1 and got int"),
        "{error}"
    );
    let mut instrs = int_box("k", 1);
    instrs.push(ins(Some("k2"), None, Op::ConstInt(2)));
    instrs.push(ins(
        None,
        None,
        Op::InstanceSet {
            instance: v("kb"),
            name: "x".to_owned(),
            value: v("k2"),
        },
    ));
    let error = error_of(&with_body(instrs, true));
    assert!(
        error
            .message
            .contains("instance.set takes a box for operand 2 and got int"),
        "{error}"
    );
    let mut instrs = int_box("k", 1);
    instrs.push(ins(Some("k2"), None, Op::ConstInt(2)));
    instrs.push(ins(
        Some("r"),
        Some(Type::Dynamic),
        Op::InstanceCall {
            instance: v("kb"),
            name: "sum".to_owned(),
            args: vec![v("k2")],
        },
    ));
    let error = error_of(&with_body(instrs, true));
    assert!(
        error
            .message
            .contains("instance.call takes a box for argument 1 and got int"),
        "{error}"
    );
}

#[test]
fn an_empty_name_is_refused() {
    for op in [
        Op::InstanceGet {
            instance: v("kb"),
            name: String::new(),
        },
        Op::InstanceSet {
            instance: v("kb"),
            name: String::new(),
            value: v("kb"),
        },
        Op::InstanceCall {
            instance: v("kb"),
            name: String::new(),
            args: vec![],
        },
    ] {
        let mut instrs = int_box("k", 1);
        let with_result = !matches!(op, Op::InstanceSet { .. });
        instrs.push(ins(
            with_result.then_some("r"),
            with_result.then_some(Type::Dynamic),
            op,
        ));
        let error = error_of(&with_body(instrs, true));
        assert_eq!(error.id, "V16", "{error}");
        assert!(
            error.message.contains("takes a name that is not empty"),
            "{error}"
        );
    }
}

// (e) The managed kind of the object (V14).

#[test]
fn an_instance_form_on_a_box_of_another_managed_kind_is_refused() {
    let list = |instrs: &mut Vec<Instruction>, name: &str| {
        instrs.push(ins(
            Some(name),
            Some(Type::Dynamic),
            Op::ListNew { elements: vec![] },
        ));
    };
    let mut instrs = Vec::new();
    list(&mut instrs, "l");
    instrs.push(ins(
        Some("p"),
        Some(Type::Dynamic),
        Op::InstanceNew {
            class: v("l"),
            args: vec![],
        },
    ));
    let error = error_of(&with_body(instrs, true));
    assert_eq!(
        (error.id, error.position.as_str()),
        ("V14", "@module/entry/1")
    );
    assert!(
        error.message.contains(
            "instance.new takes a class for the class and got a list box: %l is defined by list.new"
        ),
        "{error}"
    );
    // An instance is no class either.
    let mut instrs = the_five_forms()[..4].to_vec();
    instrs.push(ins(
        Some("q"),
        Some(Type::Dynamic),
        Op::InstanceNew {
            class: v("p"),
            args: vec![],
        },
    ));
    let error = error_of(&with_body(instrs, true));
    assert!(
        error
            .message
            .contains("instance.new takes a class for the class and got an instance box"),
        "{error}"
    );
    // A class box is no instance.
    let mut instrs = the_five_forms()[..3].to_vec();
    instrs.push(ins(
        Some("x"),
        Some(Type::Dynamic),
        Op::InstanceGet {
            instance: v("c"),
            name: "x".to_owned(),
        },
    ));
    let error = error_of(&with_body(instrs, true));
    assert_eq!(error.id, "V14");
    assert!(
        error
            .message
            .contains("instance.get takes an instance for the instance and got a class box"),
        "{error}"
    );
    // The collection forms take no class or instance box.
    let mut instrs = the_five_forms()[..3].to_vec();
    instrs.push(ins(Some("n"), None, Op::ListLen { list: v("c") }));
    let error = error_of(&with_body(instrs, true));
    assert!(
        error
            .message
            .contains("list.len takes a list for the list and got a class box"),
        "{error}"
    );
    let mut instrs = the_five_forms()[..4].to_vec();
    instrs.push(ins(Some("n"), None, Op::DictLen { dict: v("p") }));
    let error = error_of(&with_body(instrs, true));
    assert!(
        error
            .message
            .contains("dict.len takes a dict for the dict and got an instance box"),
        "{error}"
    );
}

/// A call alone is admitted on a box of another stated managed kind (AZ-0358;
/// the decision (B-69)): the result of `instance.call` is `dynamic` and no
/// rule types it, so the call reaches R50, which raises the error 19 at run
/// time for a kind that holds no such method. A get and a set on the same box
/// keep the refusal of V14 with their text.
#[test]
fn a_call_alone_is_admitted_on_a_box_of_another_managed_kind() {
    let dict = || {
        ins(
            Some("b"),
            Some(Type::Dynamic),
            Op::DictNew {
                keys: vec![],
                values: vec![],
            },
        )
    };
    let call = |instrs: &mut Vec<Instruction>| {
        instrs.push(ins(
            Some("r"),
            Some(Type::Dynamic),
            Op::InstanceCall {
                instance: v("b"),
                name: "upper".to_owned(),
                args: vec![v("kb")],
            },
        ));
    };
    // The call on a dict box verifies, with an err block (V6: the call raises).
    let mut instrs = vec![dict()];
    instrs.extend(int_box("k", 1));
    call(&mut instrs);
    verify_module(&with_body(instrs, true))
        .unwrap_or_else(|error| panic!("a call on a dict box verifies: {error}"));
    // Every other stated managed kind too: a list, a tuple, a class box and a
    // built string (the text of the int box).
    for producer in [
        Op::ListNew { elements: vec![] },
        Op::TupleNew { elements: vec![] },
        Op::ClassNew {
            class: ClassName::from("Point"),
            base: None,
        },
    ] {
        let mut instrs = vec![ins(Some("b"), Some(Type::Dynamic), producer)];
        instrs.extend(int_box("k", 1));
        call(&mut instrs);
        verify_module(&with_body(instrs, true)).unwrap_or_else(|error| {
            panic!("a call on a box of another stated managed kind verifies: {error}")
        });
    }
    let mut instrs = int_box("k", 1);
    instrs.push(ins(
        Some("b"),
        Some(Type::Dynamic),
        Op::ValueText { operand: v("kb") },
    ));
    call(&mut instrs);
    verify_module(&with_body(instrs, true))
        .unwrap_or_else(|error| panic!("a call on a built string verifies: {error}"));
    // A get on the same dict box is still refused, with its text.
    let mut instrs = vec![dict()];
    instrs.push(ins(
        Some("r"),
        Some(Type::Dynamic),
        Op::InstanceGet {
            instance: v("b"),
            name: "upper".to_owned(),
        },
    ));
    let error = error_of(&with_body(instrs, true));
    assert_eq!(error.id, "V14", "{error}");
    assert!(
        error.message.contains(
            "instance.get takes an instance for the instance and got a dict box: %b is defined by \
             dict.new"
        ),
        "{error}"
    );
    // A set too.
    let mut instrs = vec![dict()];
    instrs.extend(int_box("k", 1));
    instrs.push(ins(
        None,
        None,
        Op::InstanceSet {
            instance: v("b"),
            name: "upper".to_owned(),
            value: v("kb"),
        },
    ));
    let error = error_of(&with_body(instrs, true));
    assert_eq!(error.id, "V14", "{error}");
    assert!(
        error.message.contains(
            "instance.set takes an instance for the instance and got a dict box: %b is defined by \
             dict.new"
        ),
        "{error}"
    );
}

// (f) The result types (R1) and the error block (V6).

#[test]
fn a_written_result_type_other_than_dynamic_is_refused() {
    let mut instrs = int_box("k", 1);
    instrs.push(ins(
        Some("x"),
        Some(Type::Int),
        Op::InstanceGet {
            instance: v("kb"),
            name: "x".to_owned(),
        },
    ));
    let error = error_of(&with_body(instrs, true));
    assert_eq!(error.id, "R1", "{error}");
    let mut instrs = int_box("k", 1);
    instrs.push(ins(
        Some("x"),
        None,
        Op::InstanceSet {
            instance: v("kb"),
            name: "x".to_owned(),
            value: v("kb"),
        },
    ));
    let error = error_of(&with_body(instrs, true));
    assert_eq!(error.id, "R1", "{error}");
    assert!(
        error
            .message
            .contains("instance.set defines %x and its row has no result"),
        "{error}"
    );
}

#[test]
fn a_class_form_without_an_err_block_is_refused() {
    for op in [
        Op::ClassNew {
            class: ClassName::from("Point"),
            base: None,
        },
        Op::InstanceNew {
            class: v("kb"),
            args: vec![],
        },
        Op::InstanceGet {
            instance: v("kb"),
            name: "x".to_owned(),
        },
        Op::InstanceSet {
            instance: v("kb"),
            name: "x".to_owned(),
            value: v("kb"),
        },
        Op::InstanceCall {
            instance: v("kb"),
            name: "sum".to_owned(),
            args: vec![],
        },
    ] {
        let mut instrs = int_box("k", 1);
        instrs.push(ins(Some("r"), Some(Type::Dynamic), op));
        let error = error_of(&with_body(instrs, false));
        assert_eq!(error.id, "V6", "{error}");
    }
}
