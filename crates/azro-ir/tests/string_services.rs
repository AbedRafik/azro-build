//! R5 (through V13 and V14), R1 and V6 on the services of a string (AZ-0164),
//! `str.get`, `str.slice`, `str.len` and `str.repeat`: the string is a box,
//! of the kind `str` when the IR states its kind; the index, the bounds, the
//! step and the count are an `int` or a box; the written result type is
//! `dynamic` for the three forms that answer a string box and `int` for the
//! length; every form raises in V6, the length included, which reads alone
//! but answers a status. On a box of unstated kind every form is admitted, as
//! the list forms admit it; the string plan gives a handle to each result that
//! is a string box, every form is an instruction of the managed heap, and
//! the textual form writes the rows.

use azro_ir::verify::verify_module;
use azro_ir::{
    Block, FnName, Function, Instruction, Kind, Module, Op, SourceLoc, Terminator, Type, ValueId,
};

fn v(name: &str) -> ValueId {
    ValueId::from(name)
}

fn instruction(result: Option<&str>, ty: Option<Type>, op: Op) -> Instruction {
    Instruction {
        result: result.map(v),
        ty,
        op,
        loc: SourceLoc::new(1, 1),
    }
}

/// A module whose function `f` holds `instrs` and returns, with an `err`
/// block when `with_err` is set.
fn module_of(instrs: Vec<Instruction>, with_err: bool) -> Module {
    let entry = Block {
        label: azro_ir::Label::new("entry".to_owned()),
        params: Vec::new(),
        instrs,
        term: Terminator::Ret {
            value: None,
            loc: SourceLoc::new(1, 1),
        },
    };
    let mut blocks = vec![entry];
    if with_err {
        blocks.push(Block {
            label: azro_ir::Label::new("err".to_owned()),
            params: Vec::new(),
            instrs: Vec::new(),
            term: Terminator::RetErr,
        });
    }
    Module {
        classes: Vec::new(),
        name: "string_services".to_owned(),
        slots: Vec::new(),
        functions: vec![Function {
            name: FnName::new("f".to_owned()),
            params: Vec::new(),
            result: Type::None,
            loc: Some(SourceLoc::new(1, 1)),
            slots: Vec::new(),
            blocks,
        }],
    }
}

/// `%n = const.int 7`, `%b = box %n -> dynamic`: a box whose kind the IR
/// does not state, the operand a parameter annotated `str` gives.
fn boxed_int() -> Vec<Instruction> {
    vec![
        instruction(Some("n"), None, Op::ConstInt(7)),
        instruction(Some("b"), Some(Type::Dynamic), Op::Box { operand: v("n") }),
    ]
}

/// The form `name` on the string `string` with `operand` as the index, the
/// bounds, the step and the count, its result `%t` written with the result
/// type `ty`.
fn form(name: &str, string: &str, operand: &str, ty: Type) -> Instruction {
    let (string, operand) = (v(string), v(operand));
    let op = match name {
        "str.get" => Op::StrGet {
            string,
            index: operand,
        },
        "str.slice" => Op::StrSlice {
            string,
            start: operand.clone(),
            stop: operand.clone(),
            step: operand,
        },
        "str.len" => Op::StrLen { string },
        "str.repeat" => Op::StrRepeat {
            string,
            count: operand,
        },
        other => panic!("no form {other}"),
    };
    instruction(Some("t"), Some(ty), op)
}

const FORMS: [&str; 4] = ["str.get", "str.slice", "str.len", "str.repeat"];

/// The result type of every form: `dynamic` for the three string boxes, `int`
/// for the length.
fn result_type(name: &str) -> Type {
    if name == "str.len" {
        Type::Int
    } else {
        Type::Dynamic
    }
}

/// R5: the string is a box. The `int` constant and the `str` constant are
/// refused by name, with the operand and its type.
#[test]
fn a_string_service_on_a_scalar_string_is_refused_by_r5() {
    for (scalar, written, ty) in [
        ("n", Type::Int, Op::ConstInt(7)),
        ("s", Type::Str, Op::ConstStr("héllo".to_owned())),
    ] {
        for name in FORMS {
            let mut instrs = Vec::new();
            if scalar != "n" {
                instrs.push(instruction(Some("n"), None, Op::ConstInt(7)));
            }
            instrs.push(instruction(Some(scalar), Some(written.clone()), ty.clone()));
            instrs.push(form(name, scalar, "n", result_type(name)));
            let module = module_of(instrs, true);
            let error = verify_module(&module).expect_err("a scalar string");
            assert_eq!(error.id, "R5", "{name} on {scalar}");
            assert!(
                error.message.contains(&format!(
                    "{name} takes a box, union(...) or dynamic for the string and got {written}"
                )),
                "{}",
                error.message
            );
        }
    }
}

/// V13: the index, the bounds, the step and the count are an `int` or a box;
/// a `float` and a `bool` are refused by name, in every position.
#[test]
fn an_index_a_bound_or_a_count_of_another_type_is_refused_by_v13() {
    for (bad, written, ty) in [
        ("f", Type::Float, Op::ConstFloat(1.5)),
        ("c", Type::Bool, Op::ConstBool(true)),
    ] {
        let mut head = boxed_int();
        head.push(instruction(Some(bad), Some(written.clone()), ty.clone()));
        for (name, op) in [
            (
                "str.get",
                Op::StrGet {
                    string: v("b"),
                    index: v(bad),
                },
            ),
            (
                "str.slice",
                Op::StrSlice {
                    string: v("b"),
                    start: v("n"),
                    stop: v("n"),
                    step: v(bad),
                },
            ),
            (
                "str.repeat",
                Op::StrRepeat {
                    string: v("b"),
                    count: v(bad),
                },
            ),
        ] {
            let mut instrs = head.clone();
            instrs.push(instruction(Some("t"), Some(result_type(name)), op));
            let module = module_of(instrs, true);
            let error = verify_module(&module).expect_err("an operand of another type");
            assert_eq!(error.id, "V13", "{name} on {bad}");
            assert!(
                error.message.contains(&format!(
                    "{name} takes int or a box for operand 1 and got {written}"
                )),
                "{}",
                error.message
            );
        }
    }
}

/// R1: the written result type of every form is fixed by its row; another
/// one is refused, whatever the operand is.
#[test]
fn a_string_service_with_another_written_result_type_is_refused_by_r1() {
    for name in FORMS {
        let other = if name == "str.len" {
            Type::Dynamic
        } else {
            Type::Int
        };
        let mut instrs = boxed_int();
        instrs.push(form(name, "b", "n", other.clone()));
        let module = module_of(instrs, true);
        let error = verify_module(&module).expect_err("another written result type");
        assert_eq!(error.id, "R1", "{name}");
        assert!(
            error.message.contains(&format!(
                "{name} writes the result type {other} and its row gives {}",
                result_type(name)
            )),
            "{}",
            error.message
        );
    }
}

/// V6: every form is raising in the eyes of the verifier, the length
/// included, which reads alone but answers a status as the length of a list
/// and of a dict do; a function that holds one has an `err` block.
#[test]
fn a_string_service_without_an_err_block_is_refused_by_v6() {
    for name in FORMS {
        let mut instrs = boxed_int();
        instrs.push(form(name, "b", "n", result_type(name)));
        let module = module_of(instrs, false);
        let error = verify_module(&module).expect_err("no err block");
        assert_eq!(error.id, "V6", "{name}");
        assert!(
            error.message.contains(&format!(
                "has a raising instruction, {name} and no err block"
            )),
            "{}",
            error.message
        );
    }
}

/// V14: a box the IR states to be of another managed kind is refused: a list
/// box for the string of every form, and a string box, which `str.get`,
/// `str.slice` and `str.repeat` answer, for a list form: the three forms
/// produce the kind `str`.
#[test]
fn a_box_of_another_stated_kind_is_refused_by_v14() {
    for name in FORMS {
        let mut instrs = vec![
            instruction(Some("n"), None, Op::ConstInt(1)),
            instruction(
                Some("l"),
                Some(Type::Dynamic),
                Op::ListNew {
                    elements: Vec::new(),
                },
            ),
        ];
        instrs.push(form(name, "l", "n", result_type(name)));
        let module = module_of(instrs, true);
        let error = verify_module(&module).expect_err("a list box for the string");
        assert_eq!(error.id, "V14", "{name}");
        assert!(
            error.message.contains(&format!(
                "{name} takes a str for the string and got a list box: %l is defined by list.new"
            )),
            "{}",
            error.message
        );
    }
    for name in ["str.get", "str.slice", "str.repeat"] {
        let mut instrs = boxed_int();
        instrs.push(form(name, "b", "n", Type::Dynamic));
        instrs.push(instruction(
            Some("u"),
            Some(Type::Int),
            Op::ListLen { list: v("t") },
        ));
        let module = module_of(instrs, true);
        let error = verify_module(&module).expect_err("a string box for a list form");
        assert_eq!(error.id, "V14", "{name}");
        assert!(
            error.message.contains(&format!(
                "list.len takes a list for the list and got a str box: %t is defined by {name}"
            )),
            "{}",
            error.message
        );
    }
    assert_eq!(azro_ir::kinds::kind_name(Kind::Str), "str");
}

/// On a box of unstated kind every form is admitted, as the list forms admit
/// it: the three results that are string boxes carry a handle in the string
/// plan, the length carries none, every form is an instruction of the managed
/// heap, and the three produce the kind `str`.
#[test]
fn every_string_service_is_admitted_on_a_box_and_planned() {
    for name in FORMS {
        let mut instrs = boxed_int();
        instrs.push(form(name, "b", "n", result_type(name)));
        let module = module_of(instrs, true);
        assert!(verify_module(&module).is_ok(), "{name}");
        let plan = azro_ir::strings::string_plan(&module.functions[0]);
        let t = v("t");
        assert_eq!(plan.is_string_box(&t), name != "str.len", "{name}");
        assert_eq!(plan.managed.contains("t"), name != "str.len", "{name}");
        let row = form(name, "b", "n", result_type(name));
        assert!(azro_ir::managed::is_managed_instruction(&row), "{name}");
        assert_eq!(
            azro_ir::kinds::produced_kind(&row.op),
            if name == "str.len" {
                None
            } else {
                Some(Kind::Str)
            },
            "{name}"
        );
    }
}

/// A string box the IR states, the result of `str.repeat`, is the string of
/// every form.
#[test]
fn a_string_box_of_a_stated_kind_is_the_string_of_every_form() {
    for name in FORMS {
        let mut instrs = boxed_int();
        instrs.push(instruction(
            Some("g"),
            Some(Type::Dynamic),
            Op::StrRepeat {
                string: v("b"),
                count: v("n"),
            },
        ));
        instrs.push(form(name, "g", "n", result_type(name)));
        let module = module_of(instrs, true);
        assert!(verify_module(&module).is_ok(), "{name}");
    }
}

/// The textual form of the rows.
#[test]
fn the_textual_form_writes_the_string_services() {
    let rows = [
        (
            "str.get",
            "  %t = str.get %s, %i -> dynamic @1:1\n",
            Op::StrGet {
                string: v("s"),
                index: v("i"),
            },
        ),
        (
            "str.slice",
            "  %t = str.slice %s, %a, %b, %c -> dynamic @1:1\n",
            Op::StrSlice {
                string: v("s"),
                start: v("a"),
                stop: v("b"),
                step: v("c"),
            },
        ),
        (
            "str.len",
            "  %t = str.len %s -> int @1:1\n",
            Op::StrLen { string: v("s") },
        ),
        (
            "str.repeat",
            "  %t = str.repeat %s, %c -> dynamic @1:1\n",
            Op::StrRepeat {
                string: v("s"),
                count: v("c"),
            },
        ),
    ];
    for (name, text, op) in rows {
        assert_eq!(
            azro_ir::printer::print_instruction(&instruction(
                Some("t"),
                Some(result_type(name)),
                op
            )),
            text,
            "{name}"
        );
    }
}
