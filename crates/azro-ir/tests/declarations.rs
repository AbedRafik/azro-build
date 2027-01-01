//! A declaration in the Typed IR (AZ-0303): a function without blocks names
//! a function of another unit of the program, by its mangled symbol. The
//! verifier admits it under V17, a `call` of it is checked against its
//! signature as a call of a definition is, and the printer writes it as its
//! `fn` line alone. The textual form of a definition does not change: the
//! last test prints a module of definitions and compares it with the text
//! the printer wrote before the declaration existed, byte for byte.
//!
//! The analyses read a declaration as a function whose body is elsewhere
//! (AZ-0309): the string analysis proves its result a string box on no exit
//! and lets it be a built string when its declared result is `str` alone,
//! and the set of the managed functions holds it, so a `mem explicit`
//! function that calls it is refused as calling a managed callee.

use std::collections::BTreeSet;

use azro_ir::managed::{calls_managed_function, managed_functions};
use azro_ir::printer::{print_function, print_module};
use azro_ir::strings::ModuleStrings;
use azro_ir::verify::verify_module;
use azro_ir::{
    BinaryOp, Block, ClassDesc, ClassName, Edge, FnName, Function, Instruction, Label, Module, Op,
    Param, SlotDecl, SlotId, SourceLoc, Terminator, Type, ValueId,
};

fn v(name: &str) -> ValueId {
    ValueId::from(name)
}

fn at(line: u32, column: u32) -> SourceLoc {
    SourceLoc::new(line, column)
}

/// One instruction at `@1:1`.
fn ins(result: Option<&str>, ty: Option<Type>, op: Op) -> Instruction {
    Instruction {
        result: result.map(v),
        ty,
        op,
        loc: at(1, 1),
    }
}

fn ci(name: &str, n: i64) -> Instruction {
    ins(Some(name), None, Op::ConstInt(n))
}

fn call(result: &str, callee: &str, args: &[&str], ty: Type) -> Instruction {
    ins(
        Some(result),
        Some(ty),
        Op::Call {
            callee: FnName::from(callee),
            args: args.iter().map(|arg| v(arg)).collect(),
            catch: None,
        },
    )
}

fn ret(value: Option<&str>) -> Terminator {
    Terminator::Ret {
        value: value.map(v),
        loc: at(1, 1),
    }
}

fn entry(instrs: Vec<Instruction>, term: Terminator) -> Block {
    Block {
        label: Label::from("entry"),
        params: Vec::new(),
        instrs,
        term,
    }
}

fn err() -> Block {
    Block {
        label: Label::from("err"),
        params: Vec::new(),
        instrs: Vec::new(),
        term: Terminator::RetErr,
    }
}

fn function(
    name: &str,
    params: &[(&str, Type)],
    result: Type,
    loc: Option<SourceLoc>,
    slots: Vec<SlotDecl>,
    blocks: Vec<Block>,
) -> Function {
    Function {
        name: FnName::from(name),
        params: params
            .iter()
            .map(|(name, ty)| Param {
                name: v(name),
                ty: ty.clone(),
            })
            .collect(),
        result,
        loc,
        slots,
        blocks,
    }
}

/// The declaration of a function of another unit: the symbol of `f` in the
/// unit `b`, two parameters, a result, and no slot and no block.
fn declaration() -> Function {
    function(
        "azro_fn_1_b_1_f",
        &[("a", Type::Int), ("b", Type::Int)],
        Type::Int,
        None,
        Vec::new(),
        Vec::new(),
    )
}

/// The definition `@f` always was: the same signature, a body that returns
/// the sum of its parameters.
fn definition() -> Function {
    function(
        "f",
        &[("a", Type::Int), ("b", Type::Int)],
        Type::Int,
        Some(at(2, 1)),
        Vec::new(),
        vec![entry(
            vec![ins(
                Some("s"),
                None,
                Op::Binary {
                    op: BinaryOp::IAdd,
                    lhs: v("a"),
                    rhs: v("b"),
                },
            )],
            ret(Some("s")),
        )],
    )
}

/// `@main`, which calls `@f` with two ints and prints the result.
fn caller(callee: &str) -> Function {
    function(
        "main",
        &[],
        Type::None,
        Some(at(5, 1)),
        Vec::new(),
        vec![
            entry(
                vec![
                    ci("x", 2),
                    ci("y", 3),
                    call("r", callee, &["x", "y"], Type::Int),
                    ins(Some("b"), Some(Type::Dynamic), Op::Box { operand: v("r") }),
                    ins(None, None, Op::Print { operand: v("b") }),
                ],
                ret(None),
            ),
            err(),
        ],
    )
}

fn module(functions: Vec<Function>) -> Module {
    Module {
        name: "a".to_owned(),
        slots: Vec::new(),
        classes: Vec::new(),
        functions,
    }
}

fn report(functions: Vec<Function>) -> String {
    verify_module(&module(functions))
        .expect_err("the verifier refuses the module")
        .to_string()
}

/// A module of definitions: a module-level slot, a class and three
/// functions, with a local slot, an edge with arguments, a guarded call and
/// a function value.
fn definitions() -> Module {
    let get = function(
        "point_get",
        &[("self", Type::Dynamic)],
        Type::Dynamic,
        Some(at(3, 1)),
        Vec::new(),
        vec![
            entry(
                vec![ins(
                    Some("x"),
                    Some(Type::Dynamic),
                    Op::InstanceGet {
                        instance: v("self"),
                        name: "x".to_owned(),
                    },
                )],
                ret(Some("x")),
            ),
            err(),
        ],
    );
    let add = function(
        "add",
        &[("a", Type::Int), ("b", Type::Int)],
        Type::Int,
        Some(at(4, 1)),
        vec![SlotDecl {
            name: SlotId::from("t"),
            comment: Some("a local slot".to_owned()),
        }],
        vec![
            entry(
                vec![
                    ins(
                        Some("s"),
                        None,
                        Op::Binary {
                            op: BinaryOp::IAdd,
                            lhs: v("a"),
                            rhs: v("b"),
                        },
                    ),
                    ins(Some("p"), None, Op::Truthy { operand: v("a") }),
                ],
                Terminator::Br {
                    cond: v("p"),
                    then_edge: Edge {
                        target: Label::from("then"),
                        args: vec![v("s")],
                    },
                    else_edge: Edge {
                        target: Label::from("else"),
                        args: vec![],
                    },
                    loc: at(4, 9),
                },
            ),
            Block {
                label: Label::from("then"),
                params: vec![Param {
                    name: v("n"),
                    ty: Type::Int,
                }],
                instrs: Vec::new(),
                term: ret(Some("n")),
            },
            Block {
                label: Label::from("else"),
                params: Vec::new(),
                instrs: vec![ci("z", 0)],
                term: Terminator::Jump {
                    target: Label::from("then"),
                    args: vec![v("z")],
                    loc: at(4, 12),
                },
            },
        ],
    );
    let main = function(
        "main",
        &[],
        Type::None,
        Some(at(5, 1)),
        Vec::new(),
        vec![
            entry(
                vec![
                    ci("x", 2),
                    ci("y", 3),
                    ins(
                        Some("g"),
                        Some(Type::Function),
                        Op::FnRef {
                            callee: FnName::from("add"),
                        },
                    ),
                    ins(
                        Some("r"),
                        Some(Type::Int),
                        Op::Call {
                            callee: FnName::from("add"),
                            args: vec![v("x"), v("y")],
                            catch: Some(Label::from("caught")),
                        },
                    ),
                    ins(Some("e"), None, Op::ErrTake),
                    ins(Some("b"), Some(Type::Dynamic), Op::Box { operand: v("r") }),
                    ins(None, None, Op::Print { operand: v("b") }),
                    ins(
                        None,
                        None,
                        Op::StoreBox {
                            slot: SlotId::from("g"),
                            operand: v("b"),
                        },
                    ),
                ],
                ret(None),
            ),
            Block {
                label: Label::from("caught"),
                params: Vec::new(),
                instrs: vec![ins(Some("again"), None, Op::ErrTake)],
                term: Terminator::Ret {
                    value: None,
                    loc: at(5, 20),
                },
            },
            err(),
        ],
    );
    Module {
        name: "definitions".to_owned(),
        slots: vec![SlotDecl {
            name: SlotId::from("g"),
            comment: Some("a module slot".to_owned()),
        }],
        classes: vec![ClassDesc {
            name: ClassName::from("Point"),
            base: None,
            fields: vec!["x".to_owned()],
            methods: vec![("get".to_owned(), FnName::from("point_get"))],
        }],
        functions: vec![get, add, main],
    }
}

#[test]
fn a_declaration_and_a_call_of_it_verify() {
    assert_eq!(declaration().blocks, Vec::new());
    verify_module(&module(vec![declaration(), caller("azro_fn_1_b_1_f")]))
        .expect("a declaration is admitted and its call is checked against its signature");
}

#[test]
fn a_declaration_counts_as_a_function_of_the_module_for_a_call() {
    let refused = report(vec![caller("azro_fn_1_b_1_f")]);
    assert_eq!(
        refused,
        "typed-ir error V2 (operand types) at @main/entry/2: call names @azro_fn_1_b_1_f, which is not a function of the module"
    );
}

#[test]
fn the_same_signature_with_a_block_is_the_definition_it_always_was() {
    let definition = definition();
    assert_eq!(definition.params, declaration().params);
    assert_eq!(definition.result, declaration().result);
    verify_module(&module(vec![definition.clone(), caller("f")]))
        .expect("a function with blocks is a definition");
    assert_eq!(
        print_function(&definition),
        "fn @f(%a: int, %b: int) -> int @2:1 {\n\
         entry(%a: int, %b: int):\n\
         \x20 %s = iadd %a, %b @1:1\n\
         \x20 ret %s @1:1\n\
         }\n"
    );
}

#[test]
fn a_declaration_with_a_slot_is_refused() {
    let mut declaration = declaration();
    declaration.slots.push(SlotDecl {
        name: SlotId::from("t"),
        comment: None,
    });
    assert_eq!(
        report(vec![declaration]),
        "typed-ir error V17 (declarations) at @azro_fn_1_b_1_f: the declaration @azro_fn_1_b_1_f carries a slot"
    );
}

#[test]
fn a_declaration_named_module_is_refused() {
    let declaration = function("module", &[], Type::None, None, Vec::new(), Vec::new());
    assert_eq!(
        report(vec![declaration]),
        "typed-ir error V17 (declarations) at @module: the declaration @module: the module body is a definition"
    );
}

/// A function without blocks is a declaration only under the symbol the
/// mangling of the ABI gives (AZ-0310): a slot-less function without blocks
/// under a plain name is refused by V17, and is admitted under that symbol.
#[test]
fn a_declaration_under_a_plain_name_is_refused() {
    let plain = function("f", &[], Type::None, None, Vec::new(), Vec::new());
    assert_eq!(
        report(vec![plain]),
        "typed-ir error V17 (declarations) at @f: the declaration @f: its name is not of the shape of the mangling of the ABI, azro_fn_<n>_<module>_<n>_<name>, where each <n> is the byte length in decimal of the escaped name that follows it"
    );
    let mangled = function(
        "azro_fn_1_b_1_f",
        &[],
        Type::None,
        None,
        Vec::new(),
        Vec::new(),
    );
    verify_module(&module(vec![mangled]))
        .expect("the same function under a mangled symbol is a declaration");
}

/// The shape of the name (AZ-0310), as the mangling of the ABI writes it
/// (`abi::mangle_function`: the unit and the function, each escaped by
/// `abi::escape_name`, each preceded by its byte length in decimal): what it
/// writes is admitted, and a name that departs from the shape at one point is
/// refused by V17.
#[test]
fn the_name_of_a_declaration_has_the_shape_of_the_mangling_of_the_abi() {
    let name_of = |name: &str| {
        verify_module(&module(vec![function(
            name,
            &[],
            Type::None,
            None,
            Vec::new(),
            Vec::new(),
        )]))
    };
    // The unit and the function: `b` and `f`; `arith` and `add`; `a.b` and
    // `g_h`; `a_` and `f`; `é` and `x`; none and none; a long name.
    for name in [
        "azro_fn_1_b_1_f",
        "azro_fn_5_arith_3_add",
        "azro_fn_6_a_2e_b_6_g_5f_h",
        "azro_fn_5_a_5f__1_f",
        "azro_fn_8__c3__a9__1_x",
        "azro_fn_0__0_",
        "azro_fn_13_0123456789abc_1_f",
    ] {
        name_of(name).expect("a name of the shape of the mangling is admitted");
    }
    for name in [
        // No prefix of the ABI, or nothing after it.
        "f",
        "azro_dy_1_b_1_f",
        "azro_fn_",
        // No length for the function.
        "azro_fn_1_b",
        "azro_fn_1_b_1",
        "azro_fn_1_b_1_",
        // A length that differs from the byte length of its part.
        "azro_fn_2_b_1_f",
        "azro_fn_0_b_1_f",
        "azro_fn_1_b_2_f",
        "azro_fn_1_b_1_fx",
        // A length that is not a decimal without a leading zero.
        "azro_fn_x_b_1_f",
        "azro_fn_01_b_1_f",
        // No separator between the unit and the length of the function.
        "azro_fn_1_b1_f",
        // A part that is not a name as `escape_name` writes it: a byte not
        // escaped, a bare `_`, an escape of one hex digit, an uppercase digit.
        "azro_fn_3_a.b_1_f",
        "azro_fn_2_b__1_f",
        "azro_fn_3_a_c_3_add",
        "azro_fn_5_a_5F__1_f",
    ] {
        let error = name_of(name).expect_err("a name of another shape is refused");
        assert_eq!(error.id, "V17", "{name}");
        assert_eq!(error.position, format!("@{name}"));
        assert_eq!(
            error.message,
            format!(
                "the declaration @{name}: its name is not of the shape of the mangling of the ABI, azro_fn_<n>_<module>_<n>_<name>, where each <n> is the byte length in decimal of the escaped name that follows it"
            )
        );
    }
}

#[test]
fn a_declaration_beside_a_definition_of_its_name_is_refused_by_v4() {
    let mut declaration = declaration();
    declaration.name = FnName::from("f");
    for functions in [
        vec![declaration.clone(), definition()],
        vec![definition(), declaration.clone()],
        vec![declaration.clone(), declaration],
    ] {
        assert_eq!(
            report(functions),
            "typed-ir error V4 (unique labels) at @f: function @f is declared twice in the module"
        );
    }
}

#[test]
fn a_declaration_prints_as_its_fn_line_alone() {
    let declaration = declaration();
    assert_eq!(
        print_function(&declaration),
        "fn @azro_fn_1_b_1_f(%a: int, %b: int) -> int\n"
    );
    let located = function("g", &[], Type::None, Some(at(3, 7)), Vec::new(), Vec::new());
    assert_eq!(print_function(&located), "fn @g() -> none @3:7\n");
    let mut text = print_module(&module(vec![declaration, caller("azro_fn_1_b_1_f")]));
    assert!(
        text.starts_with(
            "; Azro Typed IR, slice 0, module a\n\
             \n\
             fn @azro_fn_1_b_1_f(%a: int, %b: int) -> int\n\
             \n\
             fn @main() -> none @5:1 {\n"
        ),
        "{text}"
    );
    // A definition keeps its braces: the text after its `fn` line is unchanged.
    text = text.replace("fn @azro_fn_1_b_1_f(%a: int, %b: int) -> int\n", "");
    assert!(!text.contains("azro_fn_1_b_1_f(%a"));
    assert!(text.contains("  %r = call @azro_fn_1_b_1_f(%x, %y) -> int @1:1\n"));
}

#[test]
fn a_call_of_a_declaration_with_an_argument_of_the_wrong_type_is_refused_by_v2() {
    let wrong = function(
        "main",
        &[],
        Type::None,
        None,
        Vec::new(),
        vec![entry(
            vec![
                ci("x", 2),
                ins(Some("s"), Some(Type::Str), Op::ConstStr("two".to_owned())),
                call("r", "azro_fn_1_b_1_f", &["x", "s"], Type::Int),
            ],
            ret(None),
        )],
    );
    assert_eq!(
        report(vec![declaration(), wrong]),
        "typed-ir error V2 (operand types) at @main/entry/2: call needs int for argument 2 and got str"
    );
    let few = function(
        "main",
        &[],
        Type::None,
        None,
        Vec::new(),
        vec![entry(
            vec![ci("x", 2), call("r", "azro_fn_1_b_1_f", &["x"], Type::Int)],
            ret(None),
        )],
    );
    assert_eq!(
        report(vec![declaration(), few]),
        "typed-ir error V2 (operand types) at @main/entry/1: call passes 1 argument(s) and @azro_fn_1_b_1_f takes 2 parameter(s)"
    );
    let typed = function(
        "main",
        &[],
        Type::None,
        None,
        Vec::new(),
        vec![entry(
            vec![
                ci("x", 2),
                ci("y", 3),
                call("r", "azro_fn_1_b_1_f", &["x", "y"], Type::None),
            ],
            ret(None),
        )],
    );
    assert_eq!(
        report(vec![declaration(), typed]),
        "typed-ir error V2 (operand types) at @main/entry/2: call declares the result type none and @azro_fn_1_b_1_f returns int"
    );
}

#[test]
fn a_declaration_is_checked_through_its_parameters_and_its_result() {
    let with = |params: Vec<(&str, Type)>, result: Type| Function {
        params: params
            .iter()
            .map(|(name, ty)| Param {
                name: v(name),
                ty: ty.clone(),
            })
            .collect(),
        result,
        ..declaration()
    };
    let union = Type::Union(vec![Type::Int, Type::Int]);
    assert_eq!(
        report(vec![with(vec![("a", union.clone())], Type::Int)]),
        "typed-ir error R2 (union members) at @azro_fn_1_b_1_f/entry: union(int, int) repeats the member int"
    );
    assert_eq!(
        report(vec![with(vec![], Type::Union(vec![Type::Dynamic]))]),
        "typed-ir error R2 (union members) at @azro_fn_1_b_1_f: union(dynamic) has dynamic as member 1"
    );
    let own = Type::Own {
        element: Box::new(Type::Int),
        align: 8,
    };
    assert_eq!(
        report(vec![with(vec![("o", own.clone())], Type::Int)]),
        "typed-ir error V12 (explicit values stay in their function) at @azro_fn_1_b_1_f/entry: the parameter %o of @azro_fn_1_b_1_f has the type own<int, 8>: an owner or a reference of the explicit domain does not cross a function boundary"
    );
    assert_eq!(
        report(vec![with(vec![], own)]),
        "typed-ir error V12 (explicit values stay in their function) at @azro_fn_1_b_1_f: @azro_fn_1_b_1_f returns own<int, 8>: an owner or a reference of the explicit domain does not cross a function boundary"
    );
    let twice = with(vec![("a", Type::Int), ("a", Type::Int)], Type::Int);
    assert_eq!(
        report(vec![twice]),
        "typed-ir error V4 (unique labels) at @azro_fn_1_b_1_f/entry: value %a is defined a second time in @azro_fn_1_b_1_f, after its definition at @azro_fn_1_b_1_f/entry"
    );
    let mut misplaced = declaration();
    misplaced.loc = Some(at(0, 1));
    assert_eq!(
        report(vec![misplaced]),
        "typed-ir error R3 (source location) at @azro_fn_1_b_1_f: the location @0:1 has a line below 1"
    );
}

#[test]
fn a_declaration_is_reached_by_a_call_alone() {
    let referencing = |op: Op| {
        function(
            "main",
            &[],
            Type::None,
            None,
            Vec::new(),
            vec![entry(
                vec![ins(Some("h"), Some(Type::Function), op)],
                ret(None),
            )],
        )
    };
    let reference = referencing(Op::FnRef {
        callee: FnName::from("azro_fn_1_b_1_f"),
    });
    assert_eq!(
        report(vec![declaration(), reference]),
        "typed-ir error V17 (declarations) at @main/entry/0: fn.ref names the declaration @azro_fn_1_b_1_f: a function of another unit has no dynamic entry in this unit"
    );
    // The declarations are named by the symbols of the ABI: `lifted` and
    // `point_get` are functions of the unit `b`.
    let lifted = function(
        "azro_fn_1_b_6_lifted",
        &[("env", Type::Function), ("n", Type::Int)],
        Type::Int,
        None,
        Vec::new(),
        Vec::new(),
    );
    let closure = function(
        "main",
        &[],
        Type::None,
        None,
        Vec::new(),
        vec![
            entry(
                vec![ins(
                    Some("c"),
                    Some(Type::Function),
                    Op::FnClosure {
                        callee: FnName::from("azro_fn_1_b_6_lifted"),
                        captured: vec![],
                    },
                )],
                ret(None),
            ),
            // `fn.closure` is raising (V6).
            err(),
        ],
    );
    assert_eq!(
        report(vec![lifted, closure]),
        "typed-ir error V17 (declarations) at @main/entry/0: fn.closure names the declaration @azro_fn_1_b_6_lifted: a function of another unit has no body in this unit"
    );
    let method = Function {
        name: FnName::from("azro_fn_1_b_12_point_5f_get"),
        ..declaration()
    };
    let mut module = module(vec![method]);
    module.classes.push(ClassDesc {
        name: ClassName::from("Point"),
        base: None,
        fields: Vec::new(),
        methods: vec![(
            "get".to_owned(),
            FnName::from("azro_fn_1_b_12_point_5f_get"),
        )],
    });
    assert_eq!(
        verify_module(&module).expect_err("refused").to_string(),
        "typed-ir error V17 (declarations) at @Point: the method get of the class @Point names the declaration @azro_fn_1_b_12_point_5f_get: a function of another unit has no dynamic entry in this unit"
    );
}

#[test]
fn the_text_of_a_module_of_definitions_does_not_change() {
    let module = definitions();
    verify_module(&module).expect("the module of definitions verifies");
    assert_eq!(print_module(&module), DEFINITIONS_TEXT);
}

/// The text of [`definitions`] as the printer wrote it before a function
/// without blocks was a declaration (AZ-0303).
const DEFINITIONS_TEXT: &str = r##"; Azro Typed IR, slice 0, module definitions
mod $g = slot dynamic                           ; a module slot
class @Point: fields [x], methods [get = @point_get]

fn @point_get(%self: dynamic) -> dynamic @3:1 {
entry(%self: dynamic):
  %x = instance.get %self, "x" -> dynamic @1:1
  ret %x @1:1
err():
  ret_err
}

fn @add(%a: int, %b: int) -> int @4:1 {
$t = slot dynamic                               ; a local slot
entry(%a: int, %b: int):
  %s = iadd %a, %b @1:1
  %p = truthy %a @1:1
  br %p, then(%s), else() @4:9
then(%n: int):
  ret %n @1:1
else():
  %z = const.int 0 @1:1
  jump then(%z) @4:12
}

fn @main() -> none @5:1 {
entry():
  %x = const.int 2 @1:1
  %y = const.int 3 @1:1
  %g = fn.ref @add -> function @1:1
  %r = call @add(%x, %y) -> int catch caught @1:1
  %e = err.take @1:1
  %b = box %r -> dynamic @1:1
  print %b @1:1
  store.box $g, %b @1:1
  ret @1:1
caught():
  %again = err.take @1:1
  ret @5:20
err():
  ret_err
}
"##;

/// The declaration of another unit with the result `result`: the same two
/// parameters, a result and no block.
fn declaration_returning(result: Type) -> Function {
    Function {
        result,
        ..declaration()
    }
}

/// `@sink`, which takes a `str` and returns nothing.
fn sink() -> Function {
    function(
        "sink",
        &[("s", Type::Str)],
        Type::None,
        Some(at(3, 1)),
        Vec::new(),
        vec![entry(Vec::new(), ret(None))],
    )
}

/// `@main`, which calls `callee` with two ints, writes the result as
/// `result`, and ends with `tail` after the call.
fn caller_of(result: Type, callee: &str, tail: Vec<Instruction>) -> Function {
    let mut instrs = vec![
        ci("x", 2),
        ci("y", 3),
        call("r", callee, &["x", "y"], result),
    ];
    instrs.extend(tail);
    function(
        "main",
        &[],
        Type::None,
        Some(at(5, 1)),
        Vec::new(),
        vec![entry(instrs, ret(None)), err()],
    )
}

/// The six comparisons of strings on the result of a call whose written
/// type is `dynamic`, and the result passed as a `str` argument.
fn compared_and_passed(callee: &str) -> [Function; 2] {
    let compared = caller_of(
        Type::Dynamic,
        callee,
        vec![
            ins(Some("s"), Some(Type::Str), Op::ConstStr("a".to_owned())),
            ins(
                Some("c"),
                None,
                Op::Binary {
                    op: BinaryOp::SEq,
                    lhs: v("r"),
                    rhs: v("s"),
                },
            ),
        ],
    );
    let passed = caller_of(
        Type::Dynamic,
        callee,
        vec![call("t", "sink", &["r"], Type::None)],
    );
    [compared, passed]
}

/// A declaration holds the body of another unit: the string analysis proves
/// its result a string box on no exit of its own, whatever its declared
/// result, so the `dynamic` result of a call of it is refused as an operand
/// of the six comparisons and as a `str` argument, as a parameter of the
/// caller is (AZ-0309, the finding F1 of AZ-0303).
#[test]
fn the_result_of_a_call_of_a_declaration_is_a_string_box_on_no_exit() {
    for result in [Type::Dynamic, Type::Union(vec![Type::Str, Type::Int])] {
        let declaration = declaration_returning(result);
        let program = module(vec![declaration.clone()]);
        let plans = ModuleStrings::new(&program);
        let plan = plans.plan(&declaration);
        assert!(
            !plan.result_is_string,
            "a declaration returns a string box on no exit of its own"
        );
        assert!(!plan.result_may_be_built);
    }
    let declaration = declaration_returning(Type::Dynamic);
    let [compared, passed] = compared_and_passed("azro_fn_1_b_1_f");
    let program = module(vec![declaration.clone(), sink(), compared.clone()]);
    let plans = ModuleStrings::new(&program);
    assert!(
        !plans.plan(&compared).is_string_box(&v("r")),
        "the analysis proves nothing about the result of the call"
    );
    assert_eq!(
        verify_module(&program)
            .expect_err("the result of the call is not a string box")
            .to_string(),
        "typed-ir error V2 (operand types) at @main/entry/4: seq needs a string box for operand \
         1: r is dynamic, defined by `call` at @main/entry/2; a dynamic operand of a comparison \
         of strings must be a string box on every edge"
    );
    let program = module(vec![declaration, sink(), passed]);
    assert_eq!(
        verify_module(&program)
            .expect_err("the result of the call is not a string box")
            .to_string(),
        "typed-ir error V2 (operand types) at @main/entry/3: call needs str for argument 1 and \
         got dynamic: r is dynamic, defined by `call` at @main/entry/2; a dynamic argument of a \
         parameter annotated `str` must be a string box on every edge"
    );
}

/// A declaration whose declared result is `str` may return a built string,
/// as a parameter typed `str` may: the result of its call is admitted as a
/// `str` argument and the lowering compares it through R22; it is a string
/// box on no exit of its own, so no caller proves a box of it (AZ-0309).
#[test]
fn a_declaration_whose_result_is_str_may_return_a_built_string() {
    let declaration = declaration_returning(Type::Str);
    let caller = caller_of(
        Type::Str,
        "azro_fn_1_b_1_f",
        vec![call("t", "sink", &["r"], Type::None)],
    );
    let program = module(vec![declaration.clone(), sink(), caller.clone()]);
    let plans = ModuleStrings::new(&program);
    let plan = plans.plan(&declaration);
    assert!(
        !plan.result_is_string,
        "a declaration returns a string box on no exit of its own"
    );
    assert!(
        plan.result_may_be_built,
        "a declaration whose result is `str` may return a built string"
    );
    let plan = plans.plan(&caller);
    assert!(
        plan.built.contains("r"),
        "the result of the call may be a built string for its caller"
    );
    assert!(
        !plan.is_string_box(&v("r")),
        "nothing proves the result of the call a string box for its caller"
    );
    verify_module(&program).expect("a `str` result is admitted as a `str` argument");
}

/// A declaration holds the body of another unit, which the set of the
/// managed functions does not read: nothing proves that the body does no
/// work of the collector, so a declaration stands in the set and the two
/// refusals of a `mem explicit` function read its call as the call of a
/// managed callee, the callee named by the call (AZ-0309, the finding F2 of
/// AZ-0303). A definition of scalars alone stays out of the set, as before.
#[test]
fn a_declaration_is_a_managed_callee() {
    // The caller returns what the callee returns: a scalar, so the call is
    // not a managed instruction by its result.
    let int_caller = |name: &str, callee: &str| {
        function(
            name,
            &[],
            Type::Int,
            Some(at(5, 1)),
            Vec::new(),
            vec![
                entry(
                    vec![
                        ci("x", 2),
                        ci("y", 3),
                        call("r", callee, &["x", "y"], Type::Int),
                    ],
                    ret(Some("r")),
                ),
                err(),
            ],
        )
    };
    let declaration = declaration();
    let explicit = int_caller("h", "azro_fn_1_b_1_f");
    let clean_caller = int_caller("g", "f");
    let program = module(vec![
        declaration.clone(),
        definition(),
        explicit.clone(),
        clean_caller.clone(),
    ]);
    verify_module(&program).expect("the module verifies");
    let managed = managed_functions(&program.functions);
    assert_eq!(managed, BTreeSet::from(["azro_fn_1_b_1_f", "h"]));
    for (caller, refused) in [(&explicit, true), (&clean_caller, false)] {
        let call = &caller.blocks[0].instrs[2];
        let Op::Call { callee, .. } = &call.op else {
            panic!("the call in @{}", caller.name.as_str());
        };
        assert_eq!(
            calls_managed_function(call, &managed),
            refused,
            "the call of {} in @{}",
            callee.as_str(),
            caller.name.as_str()
        );
    }
}
