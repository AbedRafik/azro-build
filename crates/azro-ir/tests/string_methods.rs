//! R1, R5, V6, V13 and V14 on the methods of a string (AZ-0171), `str.upper`,
//! `str.split` and `str.find`: the string, the separator and the part are
//! boxes, of the kind `str` when the IR states it; the written result type is
//! `dynamic` for the string box `upper` answers, `dynamic` for the list box
//! `split` answers and `int` for the index `find` answers; every form raises
//! in V6, `find` included, which reads alone but answers a status. On a box
//! of unstated kind every form is admitted; the string plan gives a handle to
//! the result of `upper` (a string box) and to that of `split` (a list box)
//! and none to `find`, every form is an instruction of the managed heap, and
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
        name: "string_methods".to_owned(),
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

/// `%l = list.new [] -> dynamic`: a list box the IR states, over the `int`
/// `%n` ([`boxed_int`] defines it with its box `%b`, or a bare constant).
fn list_box(boxed: bool) -> Vec<Instruction> {
    let mut instrs = if boxed {
        boxed_int()
    } else {
        vec![instruction(Some("n"), None, Op::ConstInt(1))]
    };
    instrs.push(instruction(
        Some("l"),
        Some(Type::Dynamic),
        Op::ListNew {
            elements: Vec::new(),
        },
    ));
    instrs
}

/// The role of `operand` in the form `name`.
fn role(name: &str) -> &'static str {
    match name {
        "str.upper" => "the string",
        "str.split" => "the separator",
        _ => "the part",
    }
}

/// The op of the form `name` on the string `string`, with `operand` as the
/// separator or the part when the form takes one.
fn op_of(name: &str, string: &str, operand: &str) -> Op {
    let (string, operand) = (v(string), v(operand));
    match name {
        "str.upper" => Op::StrUpper { string },
        "str.split" => Op::StrSplit {
            string,
            separator: operand,
        },
        "str.find" => Op::StrFind {
            string,
            needle: operand,
        },
        other => panic!("no form {other}"),
    }
}

/// The form `name` on the string `string`, with `operand` as the separator
/// or the part when the form takes one, its result `%t` written with the
/// result type `ty`.
fn form(name: &str, string: &str, operand: &str, ty: Type) -> Instruction {
    instruction(Some("t"), Some(ty), op_of(name, string, operand))
}

/// The form with its result `%name`, typed `ty`.
fn named(result: &str, name: &str, string: &str, operand: &str, ty: Type) -> Instruction {
    instruction(Some(result), Some(ty), op_of(name, string, operand))
}

const FORMS: [&str; 3] = ["str.upper", "str.split", "str.find"];

/// The forms that take a separator or a part.
const WITH_PART: [&str; 2] = ["str.split", "str.find"];

/// The result type of every form: `dynamic` for the string box and the list
/// box, `int` for the index.
fn result_type(name: &str) -> Type {
    if name == "str.find" {
        Type::Int
    } else {
        Type::Dynamic
    }
}

/// R5: the string is a box. The `int` constant and the `str` constant are
/// refused by name, with the operand and its type.
#[test]
fn a_method_of_a_string_on_a_scalar_string_is_refused_by_r5() {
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
            // The operand is an `int` too: the string is checked first.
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

/// R5: the separator of `str.split` and the part of `str.find` are boxes;
/// an `int`, a `float`, a `bool` and a `str` constant are refused by name.
#[test]
fn a_separator_or_a_part_that_is_a_scalar_is_refused_by_r5() {
    for (scalar, written, ty) in [
        ("n", Type::Int, Op::ConstInt(7)),
        ("f", Type::Float, Op::ConstFloat(1.5)),
        ("c", Type::Bool, Op::ConstBool(true)),
        ("s", Type::Str, Op::ConstStr("b".to_owned())),
    ] {
        for name in WITH_PART {
            let mut instrs = boxed_int();
            instrs.push(instruction(Some("m"), Some(written.clone()), ty.clone()));
            instrs.push(form(name, "b", "m", result_type(name)));
            let module = module_of(instrs, true);
            let error = verify_module(&module).expect_err("a scalar separator or part");
            assert_eq!(error.id, "R5", "{name} on {scalar}");
            assert!(
                error.message.contains(&format!(
                    "{name} takes a box, union(...) or dynamic for {} and got {written}",
                    role(name)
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
fn a_method_with_another_written_result_type_is_refused_by_r1() {
    for name in FORMS {
        let other = if name == "str.find" {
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

/// V6: every form is raising in the eyes of the verifier, `find` included,
/// which reads alone but answers a status; a function that holds one has an
/// `err` block.
#[test]
fn a_method_without_an_err_block_is_refused_by_v6() {
    for name in FORMS {
        let mut instrs = boxed_int();
        instrs.push(form(name, "b", "b", result_type(name)));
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

/// V14: a box the IR states to be of another managed kind is refused, for
/// the string of every form and for the separator and the part; a string box
/// is the separator and the part; the result of `upper` is a string box a
/// list form refuses, and the result of `split` a list box a string form
/// refuses.
#[test]
fn a_box_of_another_stated_kind_is_refused_by_v14() {
    for name in FORMS {
        let mut instrs = list_box(false);
        instrs.push(form(name, "l", "l", result_type(name)));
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
    for name in WITH_PART {
        let mut instrs = list_box(true);
        instrs.push(form(name, "b", "l", result_type(name)));
        let module = module_of(instrs, true);
        let error = verify_module(&module).expect_err("a list box for the separator or the part");
        assert_eq!(error.id, "V14", "{name}");
        assert!(
            error.message.contains(&format!(
                "{name} takes a str for {} and got a list box: %l is defined by list.new",
                role(name)
            )),
            "{}",
            error.message
        );
    }
    // The result of `str.upper` is a string box: the separator and the part
    // admit it, a list form refuses it.
    let mut instrs = boxed_int();
    instrs.push(named("u", "str.upper", "b", "n", Type::Dynamic));
    instrs.push(named("p", "str.split", "b", "u", Type::Dynamic));
    instrs.push(named("i", "str.find", "b", "u", Type::Int));
    let module = module_of(instrs.clone(), true);
    assert!(
        verify_module(&module).is_ok(),
        "{:?}",
        verify_module(&module)
    );
    instrs.push(instruction(
        Some("k"),
        Some(Type::Int),
        Op::ListLen { list: v("u") },
    ));
    let module = module_of(instrs, true);
    let error = verify_module(&module).expect_err("a string box for a list form");
    assert_eq!(error.id, "V14");
    assert!(
        error.message.contains(
            "list.len takes a list for the list and got a str box: %u is defined by str.upper"
        ),
        "{}",
        error.message
    );
    // The result of `str.split` is a list box: a list form admits it and a
    // string form refuses it.
    let mut instrs = boxed_int();
    instrs.push(named("p", "str.split", "b", "b", Type::Dynamic));
    let module = module_of(instrs.clone(), true);
    assert!(
        verify_module(&module).is_ok(),
        "{:?}",
        verify_module(&module)
    );
    instrs.push(named("u", "str.upper", "p", "n", Type::Dynamic));
    let module = module_of(instrs, true);
    let error = verify_module(&module).expect_err("a list box for a string form");
    assert_eq!(error.id, "V14");
    assert!(
        error.message.contains(
            "str.upper takes a str for the string and got a list box: %p is defined by str.split"
        ),
        "{}",
        error.message
    );
    assert_eq!(azro_ir::kinds::kind_name(Kind::Str), "str");
}

/// On a box of unstated kind every form is admitted: the result of `upper`
/// is a string box that carries a handle in the string plan, the result of
/// `split` a list box that carries one, and `find` gives an `int` that
/// carries none; every form is an instruction of the managed heap.
#[test]
fn every_method_is_admitted_on_a_box_and_planned() {
    for name in FORMS {
        let mut instrs = boxed_int();
        instrs.push(form(name, "b", "b", result_type(name)));
        let module = module_of(instrs, true);
        assert!(verify_module(&module).is_ok(), "{name}");
        let plan = azro_ir::strings::string_plan(&module.functions[0]);
        let t = v("t");
        assert_eq!(plan.is_string_box(&t), name == "str.upper", "{name}");
        assert_eq!(plan.managed.contains("t"), name != "str.find", "{name}");
        let row = form(name, "b", "b", result_type(name));
        assert!(azro_ir::managed::is_managed_instruction(&row), "{name}");
        assert_eq!(
            azro_ir::kinds::produced_kind(&row.op),
            match name {
                "str.upper" => Some(Kind::Str),
                "str.split" => Some(Kind::List),
                _ => None,
            },
            "{name}"
        );
    }
}

/// A string box the IR states, the result of `str.upper`, is the string of
/// every form; a list box the IR states, the result of `str.split`, is the
/// list of a list form.
#[test]
fn a_box_of_a_stated_kind_is_admitted_by_the_form_of_its_kind() {
    let mut instrs = boxed_int();
    instrs.push(named("g", "str.upper", "b", "n", Type::Dynamic));
    instrs.push(named("u", "str.upper", "g", "n", Type::Dynamic));
    instrs.push(named("p", "str.split", "g", "g", Type::Dynamic));
    instrs.push(named("i", "str.find", "g", "g", Type::Int));
    instrs.push(named("q", "str.split", "b", "g", Type::Dynamic));
    instrs.push(instruction(
        Some("k"),
        Some(Type::Int),
        Op::ListLen { list: v("q") },
    ));
    let module = module_of(instrs, true);
    assert!(
        verify_module(&module).is_ok(),
        "{:?}",
        verify_module(&module)
    );
}

/// The textual form of the rows.
#[test]
fn the_textual_form_writes_the_methods_of_a_string() {
    let rows = [
        (
            "str.upper",
            "  %t = str.upper %s -> dynamic @1:1\n",
            Op::StrUpper { string: v("s") },
        ),
        (
            "str.split",
            "  %t = str.split %s, %p -> dynamic @1:1\n",
            Op::StrSplit {
                string: v("s"),
                separator: v("p"),
            },
        ),
        (
            "str.find",
            "  %t = str.find %s, %p -> int @1:1\n",
            Op::StrFind {
                string: v("s"),
                needle: v("p"),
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
