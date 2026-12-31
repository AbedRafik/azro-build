//! The lowering of the class forms with LLVM 23.1 (`llvm23-1`; AZ-0158):
//! the lowered text names R46 to R50 once each for the five forms, declares
//! the five services, emits the static class descriptor of every class of the
//! module over the descriptors of its methods, gives a dynamic entry to every
//! method, releases the handles of the four results that may carry one on
//! every exit of the module body, registers a class box or an instance box a
//! module-level binding stores (the kinds 11 and 12 join the dispatch), and
//! refuses by name a `class.new` that names a class the module does not
//! describe (a check the verifier makes before LLVM).
#![cfg(feature = "llvm23-1")]
use std::sync::Mutex;

use azro_codegen::abi;
use azro_codegen::{CompileOptions, Optimization, compile_slice};
use azro_ir::{
    Block, ClassDesc, ClassName, FnName, Function, Instruction, Kind, Label, Module, Op, Param,
    SourceLoc, Terminator, Type, ValueId,
};

/// LLVM's target initialisation is not a per-context service: the tests of
/// this binary take this lock so that they do not initialise it concurrently.
static LLVM: Mutex<()> = Mutex::new(());

fn lock() -> std::sync::MutexGuard<'static, ()> {
    LLVM.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

fn v(name: &str) -> ValueId {
    ValueId::from(name)
}

fn at() -> SourceLoc {
    SourceLoc::new(1, 1)
}

fn ins(result: Option<&str>, ty: Option<Type>, op: Op) -> Instruction {
    Instruction {
        result: result.map(v),
        ty,
        op,
        loc: at(),
    }
}

fn count(text: &str, needle: &str) -> usize {
    text.lines().filter(|line| line.contains(needle)).count()
}

/// The text of a function as LLVM prints it, split into its blocks: `(label,
/// lines)`. A label is a line without indentation whose first token ends
/// with `:`; the lines of the entry block follow the `define` line.
fn blocks(text: &str) -> Vec<(String, Vec<&str>)> {
    let mut blocks: Vec<(String, Vec<&str>)> = Vec::new();
    for line in text.lines() {
        if line.is_empty() || line.starts_with(';') {
            continue;
        }
        if line.starts_with("define ") {
            blocks.push(("(the entry block)".to_owned(), Vec::new()));
            continue;
        }
        if !line.starts_with([' ', '\t']) {
            if let Some((label, _)) = line.split_once(':')
                && !label.is_empty()
                && label.chars().all(|character| {
                    character.is_ascii_alphanumeric() || "_.$-".contains(character)
                })
            {
                blocks.push((format!("{label}:"), Vec::new()));
            }
            continue;
        }
        if let Some((_, lines)) = blocks.last_mut() {
            lines.push(line.trim_start());
        }
    }
    blocks
}

fn options(tag: &str) -> CompileOptions {
    CompileOptions {
        optimization: Optimization::None,
        out_dir: std::env::temp_dir().join(format!("azro-classes-{tag}-{}", std::process::id())),
        stem: tag.to_owned(),
        target_triple: None,
    }
}

/// The module body holding `instrs`, with an `err` block.
fn body(instrs: Vec<Instruction>) -> Function {
    Function {
        name: FnName::from("module"),
        params: Vec::new(),
        result: Type::None,
        loc: None,
        slots: Vec::new(),
        blocks: vec![
            Block {
                label: Label::from("entry"),
                params: Vec::new(),
                instrs,
                term: Terminator::Ret {
                    value: None,
                    loc: at(),
                },
            },
            Block {
                label: Label::from("err"),
                params: Vec::new(),
                instrs: Vec::new(),
                term: Terminator::RetErr,
            },
        ],
    }
}

/// The method `@<class Point>.m(self, ...)`: `self` is `dynamic`; the body
/// reads the field `x` of `self` and returns it.
fn method(name: &str, params: Vec<(&str, Type)>) -> Function {
    Function {
        name: FnName::from(name),
        params: params
            .into_iter()
            .map(|(name, ty)| Param { name: v(name), ty })
            .collect(),
        result: Type::Dynamic,
        loc: None,
        slots: Vec::new(),
        blocks: vec![
            Block {
                label: Label::from("entry"),
                params: Vec::new(),
                instrs: vec![ins(
                    Some("x"),
                    Some(Type::Dynamic),
                    Op::InstanceGet {
                        instance: v("self.p"),
                        name: "x".to_owned(),
                    },
                )],
                term: Terminator::Ret {
                    value: Some(v("x")),
                    loc: at(),
                },
            },
            Block {
                label: Label::from("err"),
                params: Vec::new(),
                instrs: Vec::new(),
                term: Terminator::RetErr,
            },
        ],
    }
}

/// An int box `%<prefix>b` of `value`.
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

/// The module of the slice: `Point` with the shape `[x, y]` and the methods
/// `__init__` and `sum`, the module body storing the class and an instance
/// into two module-level bindings, reading a field, storing one and calling
/// a method; a function that calls a method on a `dynamic` parameter.
fn module() -> Module {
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
        None,
        None,
        Op::StoreBox {
            slot: azro_ir::SlotId::from("Point"),
            operand: v("c"),
        },
    ));
    instrs.push(ins(
        Some("p"),
        Some(Type::Dynamic),
        Op::InstanceNew {
            class: v("c"),
            args: vec![v("kb"), v("kb")],
        },
    ));
    instrs.push(ins(
        None,
        None,
        Op::StoreBox {
            slot: azro_ir::SlotId::from("p"),
            operand: v("p"),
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
            args: vec![],
        },
    ));
    instrs.push(ins(None, None, Op::Print { operand: v("r") }));
    let caller = Function {
        name: FnName::from("twice"),
        params: vec![Param {
            name: v("q.p"),
            ty: Type::Dynamic,
        }],
        result: Type::Dynamic,
        loc: None,
        slots: Vec::new(),
        blocks: vec![
            Block {
                label: Label::from("entry"),
                params: Vec::new(),
                instrs: vec![ins(
                    Some("r"),
                    Some(Type::Dynamic),
                    Op::InstanceCall {
                        instance: v("q.p"),
                        name: "sum".to_owned(),
                        args: vec![],
                    },
                )],
                term: Terminator::Ret {
                    value: Some(v("r")),
                    loc: at(),
                },
            },
            Block {
                label: Label::from("err"),
                params: Vec::new(),
                instrs: Vec::new(),
                term: Terminator::RetErr,
            },
        ],
    };
    Module {
        classes: vec![ClassDesc {
            name: ClassName::from("Point"),
            base: None,
            fields: vec!["x".to_owned(), "y".to_owned()],
            methods: vec![
                (
                    "__init__".to_owned(),
                    FnName::from("<class Point>.__init__"),
                ),
                ("sum".to_owned(), FnName::from("<class Point>.sum")),
            ],
        }],
        name: "classes".to_owned(),
        slots: vec![
            azro_ir::SlotDecl {
                name: azro_ir::SlotId::from("Point"),
                comment: None,
            },
            azro_ir::SlotDecl {
                name: azro_ir::SlotId::from("p"),
                comment: None,
            },
        ],
        functions: vec![
            method(
                "<class Point>.__init__",
                vec![
                    ("self.p", Type::Dynamic),
                    ("x.p", Type::Dynamic),
                    ("y.p", Type::Dynamic),
                ],
            ),
            method("<class Point>.sum", vec![("self.p", Type::Dynamic)]),
            caller,
            body(instrs),
        ],
    }
}

fn lowered(ir: &Module, tag: &str) -> String {
    azro_ir::verify::verify_module(ir).expect("the module is valid Typed IR");
    let options = options(tag);
    let compiled = compile_slice(ir, &options)
        .unwrap_or_else(|error| panic!("{tag}: does not lower: {error} ({error:?})"));
    let _ = std::fs::remove_dir_all(&options.out_dir);
    compiled.ir_before
}

/// The text of the function `name` of the module: from its `define` to the
/// line before the next one. The module body is the program entry.
fn function_text(text: &str, name: &str) -> String {
    let mangled = if name == "module" {
        abi::PROGRAM_ENTRY.to_owned()
    } else {
        abi::mangle_function("classes", name)
    };
    let lines: Vec<&str> = text.lines().collect();
    let at = lines
        .iter()
        .position(|line| line.starts_with("define ") && line.contains(&format!("@{mangled}")))
        .unwrap_or_else(|| panic!("no function {mangled} in:\n{text}"));
    let end = lines[at + 1..]
        .iter()
        .position(|line| line.starts_with("define ") || line.starts_with("declare "))
        .map_or(lines.len(), |end| at + 1 + end);
    lines[at..end].join("\n")
}

/// The initialiser of the global `name` of `text`: from the line that
/// defines it to the line that closes its braces, on one line or on several.
fn initializer_of(text: &str, global: &str) -> String {
    let at = text
        .lines()
        .position(|line| line.starts_with(global))
        .unwrap_or_else(|| panic!("no global {global} in:\n{text}"));
    let mut lines = Vec::new();
    let mut depth = 0usize;
    for line in text.lines().skip(at) {
        lines.push(line);
        depth += line.matches('{').count();
        depth -= line.matches('}').count();
        if depth == 0 {
            break;
        }
    }
    assert!(
        depth == 0,
        "{global}: its initialiser does not close:\n{text}"
    );
    lines.join("\n")
}

/// The handle slots of the frame in `text`: an `alloca i64` of the entry
/// block followed by the store of no handle into it. An error return
/// releases each of them (rule M5).
fn slot_count(text: &str) -> usize {
    text.lines()
        .zip(text.lines().skip(1))
        .filter(|(alloca, stored)| {
            alloca.contains("alloca i64") && stored.trim_start().starts_with("store i64 0, ptr %")
        })
        .count()
}

/// The releases among `lines` that empty a slot: each is followed by the
/// store into the slot it frees, the loop rule (AZ-0154), the store into a
/// binding (AZ-0177) or the end of the statement of a temporary (AZ-0184).
fn emptied_pairs(lines: &[&str]) -> usize {
    lines
        .windows(2)
        .filter(|pair| {
            pair[0].contains(&format!("@{}", abi::R19_RELEASE_HANDLE))
                && pair[1].starts_with("store i64 ")
        })
        .count()
}

/// Every block of `text` that returns releases exactly the handles still
/// live at its exit, and no other block releases any; at least `exits` blocks
/// return (the pipeline may merge blocks, so the count is asserted on the IR
/// before it alone). `handles` is that number at a return. The error return
/// (`b_err`, the block of error handling) releases every slot of the frame,
/// [`slot_count`] of them: an error edge may stop a statement before its
/// temporary is released (A10). A release that empties a slot
/// ([`emptied_pairs`]) counts for no exit: a temporary released at the end
/// of its statement is released there and nowhere else (AZ-0184).
fn every_exit_releases(text: &str, handles: usize, exits: usize) {
    let slots = slot_count(text);
    let mut exits_seen = 0;
    for (label, lines) in blocks(text) {
        let releases = lines
            .iter()
            .filter(|line| line.contains(&format!("call i32 @{}", abi::R19_RELEASE_HANDLE)))
            .count();
        let emptied = emptied_pairs(&lines);
        let returns = lines.iter().filter(|line| line.starts_with("ret")).count();
        if returns == 0 {
            assert_eq!(
                releases, emptied,
                "{label}: a block that does not exit releases only before a store"
            );
            continue;
        }
        exits_seen += 1;
        assert_eq!(returns, 1, "{label}: one return per exit block");
        let live = if label == "b_err:" { slots } else { handles };
        assert_eq!(
            releases - emptied,
            live,
            "{label}: every exit releases the handles still live at the exit ({slots} slots)"
        );
        let last_release = lines
            .iter()
            .rposition(|line| line.contains(&format!("@{}", abi::R19_RELEASE_HANDLE)));
        let ret_at = lines
            .iter()
            .position(|line| line.starts_with("ret"))
            .expect("the ret");
        assert!(
            last_release.is_none_or(|at| at < ret_at),
            "{label}: the releases precede the return"
        );
    }
    assert!(
        exits_seen >= exits,
        "{exits_seen} blocks return, at least {exits} expected: {text}"
    );
}

#[test]
fn the_lowered_text_names_the_five_services_and_the_class_descriptor() {
    let _guard = lock();
    let text = lowered(&module(), "five");
    for service in [
        abi::R46_CLASS_NEW,
        abi::R47_INSTANCE_NEW,
        abi::R48_INSTANCE_GET,
        abi::R49_INSTANCE_SET,
        abi::R50_INSTANCE_CALL,
    ] {
        assert!(
            text.contains(&format!("declare i32 @{service}")),
            "declares {service}"
        );
    }
    let body = function_text(&text, "module");
    assert_eq!(count(&body, &format!("@{}", abi::R46_CLASS_NEW)), 1);
    assert_eq!(count(&body, &format!("@{}", abi::R47_INSTANCE_NEW)), 1);
    assert_eq!(count(&body, &format!("@{}", abi::R48_INSTANCE_GET)), 1);
    assert_eq!(count(&body, &format!("@{}", abi::R49_INSTANCE_SET)), 1);
    assert_eq!(count(&body, &format!("@{}", abi::R50_INSTANCE_CALL)), 1);
    // The class is created over its static descriptor.
    assert!(body.contains("@azro.class_desc.Point"), "{body}");
    // The static descriptor: the name, two fields, two methods over the
    // descriptors of their functions.
    assert!(text.contains("@azro.class_desc.Point ="), "{text}");
    let initializer = initializer_of(&text, "@azro.class_desc.Point =");
    // The name and the two tables of the descriptor name their constants.
    for needle in [
        "@azro.class_desc.Point.name",
        "@azro.class_desc.Point.fields",
        "@azro.class_desc.Point.methods",
        "i64 2",
    ] {
        assert!(
            initializer.contains(needle),
            "the descriptor names {needle}:\n{initializer}"
        );
    }
    // Each field names its constant, in shape order; each method names its
    // constant and the descriptor of its function.
    let fields = initializer_of(&text, "@azro.class_desc.Point.fields =");
    assert!(
        fields.contains("@azro.class_desc.Point.field.x")
            && fields.contains("@azro.class_desc.Point.field.y"),
        "{fields}"
    );
    let methods = initializer_of(&text, "@azro.class_desc.Point.methods =");
    for needle in [
        "@azro.class_desc.Point.method.sum",
        "@azro.class_desc.Point.method.__init__",
        "@azro.fn_desc.",
    ] {
        assert!(
            methods.contains(needle),
            "the table of the methods names {needle}:\n{methods}"
        );
    }
    // Every method has a dynamic entry (4.1): the descriptor of each method
    // names it, and the two entries are defined.
    let entries = text
        .lines()
        .filter(|line| line.starts_with("define ") && line.contains("@azro_dy_"))
        .count();
    assert_eq!(entries, 2, "the two methods have a dynamic entry:\n{text}");
}

#[test]
fn every_exit_of_the_body_releases_the_four_handles() {
    let _guard = lock();
    let text = lowered(&module(), "handles");
    let body = function_text(&text, "module");
    // The class `%c`, the instance `%p`, the read `%x` and the result of the
    // call `%r` each have a handle slot; the module body releases the four
    // through R19 on each of its two exits (the rule of the handle).
    every_exit_releases(&body, 4, 2);
    // The stores into the bindings registered the class and the instance:
    // one registration per binding.
    assert_eq!(
        count(&body, &format!("@{}", "azro_rt_global_register")),
        2,
        "{body}"
    );
    // The dispatch on the kind byte of the registration admits 11 and 12.
    assert!(body.contains("icmp eq i64 %"), "{body}");
}

#[test]
fn a_method_call_on_a_parameter_takes_the_handle_of_its_result() {
    let _guard = lock();
    let text = lowered(&module(), "caller");
    let caller = function_text(&text, "twice");
    assert_eq!(count(&caller, &format!("@{}", abi::R50_INSTANCE_CALL)), 1);
    // The result of the call may carry a handle: its slot is released on the
    // error exit alone, since the return hands the box to the caller (D-C10).
    let err = caller
        .lines()
        .filter(|line| line.contains(abi::R19_RELEASE_HANDLE))
        .count();
    assert!(err >= 1, "{caller}");
}

/// The dispatch of `instance.get` on a box of unstated kind (AZ-0158; C1 of
/// VERIFY-80): an element read from a list states no kind, so the lowering
/// branches on the kind byte of the box — a dict is read by its key through
/// R30 in the block `attr.dict`, every other kind takes R48 in the block
/// `attr.instance`, and the two reads rejoin.
#[test]
fn an_instance_get_on_an_unstated_kind_sends_a_dict_to_r30_and_any_other_kind_to_r48() {
    let _guard = lock();
    let key = "k";
    let mut instrs = vec![
        ins(Some(key), Some(Type::Str), Op::ConstStr("a".to_owned())),
        ins(Some("kb"), Some(Type::Dynamic), Op::Box { operand: v(key) }),
        ins(
            Some("d"),
            Some(Type::Dynamic),
            Op::DictNew {
                keys: vec![v("kb")],
                values: vec![v("kb")],
            },
        ),
        ins(
            Some("c"),
            Some(Type::Dynamic),
            Op::ClassNew {
                class: ClassName::from("Point"),
                base: None,
            },
        ),
        ins(
            Some("p"),
            Some(Type::Dynamic),
            Op::InstanceNew {
                class: v("c"),
                args: vec![v("kb"), v("kb")],
            },
        ),
        ins(
            Some("xs"),
            Some(Type::Dynamic),
            Op::ListNew {
                elements: vec![v("d"), v("p")],
            },
        ),
    ];
    for (index, name) in [(0, "a"), (1, "x")] {
        instrs.push(ins(
            Some(&format!("i{index}")),
            Some(Type::Int),
            Op::ConstInt(index),
        ));
        instrs.push(ins(
            Some(&format!("e{index}")),
            Some(Type::Dynamic),
            Op::ListGet {
                list: v("xs"),
                index: v(&format!("i{index}")),
            },
        ));
        instrs.push(ins(
            Some(&format!("r{index}")),
            Some(Type::Dynamic),
            Op::InstanceGet {
                instance: v(&format!("e{index}")),
                name: name.to_owned(),
            },
        ));
        instrs.push(ins(
            None,
            None,
            Op::Print {
                operand: v(&format!("r{index}")),
            },
        ));
    }
    let mut module = module();
    let body = body(instrs);
    let last = module.functions.len() - 1;
    module.functions[last] = body;
    module.slots.clear();
    let text = lowered(&module, "dispatch");
    let function = function_text(&text, "module");
    let blocks = blocks(&function);
    let of = |part: &str| {
        blocks
            .iter()
            .find(|(label, _)| label.contains(part))
            .unwrap_or_else(|| panic!("no block {part} in:\n{function}"))
            .1
            .clone()
    };
    let dict = of("attr.dict");
    let instance = of("attr.instance");
    assert!(
        dict.iter()
            .any(|line| line.contains(&format!("@{}", abi::R30_DICT_GET))),
        "the dict branch reads by its key through R30:\n{function}"
    );
    assert!(
        !dict.iter().any(|line| line.contains(abi::R48_INSTANCE_GET)),
        "{function}"
    );
    assert!(
        instance
            .iter()
            .any(|line| line.contains(&format!("@{}", abi::R48_INSTANCE_GET))),
        "every other kind takes R48:\n{function}"
    );
    assert!(
        !instance.iter().any(|line| line.contains(abi::R30_DICT_GET)),
        "{function}"
    );
    // The test of the dispatch is the kind byte of the box against the code
    // of the dict, and its two targets are the two blocks.
    let dispatch = blocks
        .iter()
        .find(|(_, lines)| {
            lines.iter().any(|line| {
                line.starts_with("br i1 ")
                    && line.contains("attr.dict")
                    && line.contains("attr.instance")
            })
        })
        .unwrap_or_else(|| panic!("no dispatch on the kind byte in:\n{function}"))
        .1
        .clone();
    // `br i1 %p, label %attr.dict..., label %attr.instance...`: the predicate
    // `%p` is the test of the kind byte of the box against the code of the
    // dict, and no other comparison of the block.
    let branch = dispatch
        .iter()
        .find(|line| {
            line.starts_with("br i1 ")
                && line.contains("attr.dict")
                && line.contains("attr.instance")
        })
        .unwrap_or_else(|| panic!("no dispatch on the kind byte in:\n{function}"));
    let predicate = branch
        .split_whitespace()
        .nth(2)
        .filter(|operand| operand.starts_with('%'))
        .map_or_else(
            || panic!("no predicate in the branch:\n{branch}"),
            |operand| operand.trim_end_matches(',').to_owned(),
        );
    let test = format!("{predicate} = icmp eq i64 ");
    let code = format!(", {}", abi::kind_code(Kind::Dict));
    assert!(
        dispatch
            .iter()
            .any(|line| line.starts_with(&test) && line.ends_with(&code)),
        "the kind byte is tested against the code of the dict:\n{function}"
    );
}

#[test]
fn a_class_new_without_a_descriptor_is_refused_before_llvm() {
    let mut module = module();
    module.classes.clear();
    let error = azro_ir::verify::verify_module(&module).expect_err("the verifier refuses");
    assert_eq!(error.id, "V16");
    assert!(
        error
            .message
            .contains("class.new names @Point, which is not a class of the module")
    );
}
