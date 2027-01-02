//! The member dispatch of a union operand (AZ-0361; T5 of `TYPE_MODEL.md`;
//! the slice 5 of the plan of the dynamic values; the decision (B-70)). A
//! module-level binding the module body assigns an `int` and a `str` is
//! published to the functions as the union of its two kinds, `int | str`, and
//! is read as a box. A binary operation whose left operand is that box and
//! whose right operand is an `int`, a `float` or a string is compiled as a
//! member dispatch: a `kind.test` on the box, the arm of the kind the
//! operation admits compiled through the static form of that kind (the
//! integer arithmetic on the `int` arm, the concatenation R18 lowers on the
//! `str` arm), and an arm the operation rejects compiled as `raise.type`,
//! which R10 lowers with the text of the retired interpreter. A binding of
//! one kind keeps its path; a binding of three or more kinds, and an
//! operation the first pass does not cover, keep the path they have.

use azro_ir::verify::verify_module;
use azro_ir::{BinaryOp, Op, Terminator, Type};
use azro_verify_pipeline::translate_module;

/// `x = 1`, `x = "a"`: a module-level binding of two kinds.
const TWO_KINDS: &str = "x = 1\nx = \"a\"\n";

fn translated(source: &str) -> azro_ir::Module {
    let module = azro_parser::parse(source).unwrap_or_else(|error| panic!("{source}: {error:?}"));
    let module = translate_module(&module, "m", source)
        .unwrap_or_else(|diagnostics| panic!("{source}: {diagnostics:?}"));
    verify_module(&module)
        .unwrap_or_else(|error| panic!("{source}: the verifier refuses it: {error}"));
    module
}

fn refused(source: &str) -> String {
    let module = azro_parser::parse(source).unwrap_or_else(|error| panic!("{source}: {error:?}"));
    format!(
        "{:?}",
        translate_module(&module, "m", source).expect_err("the translation refuses the file")
    )
}

/// The function `name` of `module`.
fn function<'m>(module: &'m azro_ir::Module, name: &str) -> &'m azro_ir::Function {
    module
        .functions
        .iter()
        .find(|function| function.name.as_str() == name)
        .unwrap_or_else(|| panic!("no function `{name}`"))
}

/// The block `label` of `function`.
fn block<'f>(function: &'f azro_ir::Function, label: &azro_ir::Label) -> &'f azro_ir::Block {
    function
        .blocks
        .iter()
        .find(|block| &block.label == label)
        .unwrap_or_else(|| panic!("no block `{}`", label.as_str()))
}

/// The operation of `instruction` as the printer writes it, without its
/// result and its position: `iadd %a, %b`.
fn op_of(instruction: &azro_ir::Instruction) -> String {
    let text = azro_ir::printer::print_instruction(instruction);
    let text = text.trim();
    let text = text.split_once(" = ").map_or(text, |(_, op)| op);
    text.split(" @").next().unwrap_or_default().to_owned()
}

/// The name of the operation of `instruction`: `iadd`.
fn op_name(instruction: &azro_ir::Instruction) -> String {
    op_of(instruction)
        .split(' ')
        .next()
        .unwrap_or_default()
        .to_owned()
}

/// The operations of `block`, in order.
fn ops(block: &azro_ir::Block) -> Vec<String> {
    block.instrs.iter().map(op_of).collect()
}

/// The names of the operations of `block`, in order.
fn names(block: &azro_ir::Block) -> Vec<String> {
    block.instrs.iter().map(op_name).collect()
}

/// The instructions of `function`, in the order of its blocks.
fn instructions(function: &azro_ir::Function) -> Vec<&azro_ir::Instruction> {
    function
        .blocks
        .iter()
        .flat_map(|block| &block.instrs)
        .collect()
}

/// The one instruction of `function` whose operation `matches`; its result.
fn only(function: &azro_ir::Function, matches: fn(&Op) -> bool) -> azro_ir::ValueId {
    let found: Vec<&azro_ir::Instruction> = instructions(function)
        .into_iter()
        .filter(|instruction| matches(&instruction.op))
        .collect();
    assert_eq!(found.len(), 1, "one instruction: {found:?}");
    found[0]
        .result
        .clone()
        .unwrap_or_else(|| panic!("the instruction has a result: {:?}", found[0]))
}

fn loads_x(op: &Op) -> bool {
    matches!(op, Op::LoadGlobal { slot } if slot.as_str() == "global.x")
}

/// The instruction of `function` that defines `value`.
fn defines<'f>(
    function: &'f azro_ir::Function,
    value: &azro_ir::ValueId,
) -> &'f azro_ir::Instruction {
    instructions(function)
        .into_iter()
        .find(|instruction| instruction.result.as_ref() == Some(value))
        .unwrap_or_else(|| panic!("nothing defines {value}"))
}

/// Whether `value` is a `kind.test` of a string kind on `tested`, or the
/// `bor` of two such tests.
fn string_condition(
    function: &azro_ir::Function,
    value: &azro_ir::ValueId,
    tested: &azro_ir::ValueId,
) -> bool {
    match &defines(function, value).op {
        Op::KindTest { operand, kind } => {
            operand == tested && matches!(kind, azro_ir::Kind::StrStatic | azro_ir::Kind::Str)
        }
        Op::Binary {
            op: BinaryOp::BOr,
            lhs,
            rhs,
        } => string_condition(function, lhs, tested) && string_condition(function, rhs, tested),
        _ => false,
    }
}

/// The block of `function` whose `br` decides the dispatch on `tested`: its
/// condition is the `kind.test` of `kind` on `tested` (`kind` `Int`), or the
/// `bor` of the two string tests (`kind` a string kind). Its `then` edge is
/// the arm of the kind and its `else` edge the arm that raises.
fn head<'f>(
    function: &'f azro_ir::Function,
    tested: &azro_ir::ValueId,
    kind: azro_ir::Kind,
) -> &'f azro_ir::Block {
    let found: Vec<&azro_ir::Block> = function
        .blocks
        .iter()
        .filter(|block| match &block.term {
            Terminator::Br { cond, .. } => match kind {
                azro_ir::Kind::Int => matches!(
                    &defines(function, cond).op,
                    Op::KindTest { operand, kind: k } if operand == tested && *k == kind
                ),
                azro_ir::Kind::StrStatic | azro_ir::Kind::Str => {
                    string_condition(function, cond, tested)
                }
                _ => false,
            },
            _ => false,
        })
        .collect();
    assert_eq!(found.len(), 1, "one `br` decides the dispatch: {found:?}");
    found[0]
}

/// The arm of the dispatch the block `from` branches to: the block and the
/// values its edge passes.
fn arm<'f>(
    function: &'f azro_ir::Function,
    from: &'f azro_ir::Block,
    then: bool,
) -> (&'f azro_ir::Block, &'f [azro_ir::ValueId]) {
    let Terminator::Br {
        then_edge,
        else_edge,
        ..
    } = &from.term
    else {
        panic!(
            "the block {} ends with a `br`: {:?}",
            from.label.as_str(),
            from.term
        );
    };
    let edge = if then { then_edge } else { else_edge };
    (block(function, &edge.target), &edge.args)
}

/// Whether `block` ends with `raise.type` of `op` on `left` and `right`.
fn raises(
    block: &azro_ir::Block,
    op: azro_ir::OperatorCode,
    left: &azro_ir::ValueId,
    right: Option<&azro_ir::ValueId>,
) -> bool {
    matches!(
        &block.term,
        Terminator::RaiseType { op: o, lhs, rhs, .. }
            if *o == op && lhs == left && rhs.as_ref() == right
    )
}

/// Whether `function` holds a `kind.test` or a `raise.type`.
fn dispatches(function: &azro_ir::Function) -> bool {
    instructions(function)
        .iter()
        .any(|instruction| matches!(instruction.op, Op::KindTest { .. }))
        || function
            .blocks
            .iter()
            .any(|block| matches!(block.term, Terminator::RaiseType { .. }))
}

/// `x = 1`, `x = "a"`, `fn f()` reading `x + 1`: the function loads the
/// binding, evaluates the right operand and boxes it for the arm that
/// raises, tests the kind byte of the box for `AZVK_INT` and branches; the
/// `int` arm receives the box as its parameter, unboxes it to an `int` and
/// adds through the integer addition; the other arm is `raise.type AZOP_ADD`
/// on the two boxes. The operands were evaluated before the test, each once,
/// and no `unbox` precedes the test: the box of a `str` never reaches R16.
/// Before AZ-0361 the translation typed the binding `str`, its last value,
/// and unboxed the box beside the `int` through R16, which raises the text
/// of the annotation at run time.
#[test]
fn an_int_and_a_str_binding_dispatches_on_its_kind() {
    let module = translated(&format!("{TWO_KINDS}fn f()\n    ? x + 1\nf()\n"));
    let f = function(&module, "f");
    let loaded = only(f, loads_x);
    let entry = &f.blocks[0];
    assert_eq!(
        names(entry),
        ["load.global", "const.int", "box", "kind.test"],
        "the load, the right operand and its box, then the test: {:?}",
        ops(entry)
    );
    assert!(
        matches!(
            &entry.instrs[3].op,
            Op::KindTest { operand, kind: azro_ir::Kind::Int } if operand == &loaded
        ),
        "{:?}",
        entry.instrs[3]
    );
    let right = entry.instrs[1].result.clone().expect("the right operand");
    let boxed = entry.instrs[2]
        .result
        .clone()
        .expect("the box of the right operand");
    assert!(matches!(&entry.instrs[2].op, Op::Box { operand } if operand == &right));

    let (int_arm, args) = arm(f, entry, true);
    assert_eq!(
        args,
        std::slice::from_ref(&loaded),
        "the int arm receives the tested box"
    );
    assert_eq!(int_arm.params.len(), 1, "{int_arm:?}");
    assert_eq!(int_arm.params[0].ty, Type::Dynamic);
    assert_eq!(
        names(int_arm),
        ["unbox", "iadd", "box", "print"],
        "{:?}",
        ops(int_arm)
    );
    let parameter = &int_arm.params[0].name;
    assert!(
        matches!(&int_arm.instrs[0].op, Op::Unbox { operand } if operand == parameter),
        "the int arm unboxes its parameter: {:?}",
        int_arm.instrs[0]
    );
    assert_eq!(int_arm.instrs[0].ty, Some(Type::Int));
    assert!(
        matches!(&int_arm.instrs[1].op, Op::Binary { op: BinaryOp::IAdd, rhs, .. } if rhs == &right),
        "the addition takes the right operand evaluated before: {:?}",
        int_arm.instrs[1]
    );
    assert!(
        matches!(int_arm.term, Terminator::Ret { .. }),
        "{:?}",
        int_arm.term
    );

    let (raise_arm, args) = arm(f, entry, false);
    assert!(args.is_empty(), "the arm that raises takes nothing");
    assert!(
        ops(raise_arm).is_empty(),
        "the arm holds the raise alone: {:?}",
        ops(raise_arm)
    );
    assert!(raises(
        raise_arm,
        azro_ir::OperatorCode::Add,
        &loaded,
        Some(&boxed)
    ));
    assert_eq!(
        f.blocks.len(),
        4,
        "the entry, the int arm, the arm that raises and the `err` block"
    );
}

/// The other order of the two assignments publishes the same union: `x = "a"`
/// then `x = 1` reads the binding as a box too, where the translation
/// unboxed it to an `int` at its read before, and dispatches the same way.
#[test]
fn the_other_order_of_the_two_assignments_dispatches_the_same_way() {
    let module = translated("x = \"a\"\nx = 1\nfn f()\n    ? x + 1\nf()\n");
    let f = function(&module, "f");
    let loaded = only(f, loads_x);
    let entry = &f.blocks[0];
    assert_eq!(
        names(entry),
        ["load.global", "const.int", "box", "kind.test"]
    );
    let boxed = entry.instrs[2]
        .result
        .clone()
        .expect("the box of the right operand");
    let (int_arm, _) = arm(f, entry, true);
    assert_eq!(names(int_arm), ["unbox", "iadd", "box", "print"]);
    assert!(raises(
        arm(f, entry, false).0,
        azro_ir::OperatorCode::Add,
        &loaded,
        Some(&boxed)
    ));
}

/// The subtraction on the `int` arm, and a `float` on the right: the `int`
/// arm is the operation the translation compiles for an `int` beside that
/// operand — the integer subtraction, the float subtraction and addition of
/// the converted `int` — and the other arm raises with the code of the
/// operator on the two boxes. The `str` member rejects each of these, so the
/// other arm raises.
#[test]
fn the_int_arm_is_the_operation_on_an_int() {
    for (source, op, code) in [
        ("? x - 1\n", BinaryOp::ISub, azro_ir::OperatorCode::Sub),
        ("? x + 1.5\n", BinaryOp::FAdd, azro_ir::OperatorCode::Add),
        ("? x - 1.5\n", BinaryOp::FSub, azro_ir::OperatorCode::Sub),
    ] {
        let module = translated(&format!("{TWO_KINDS}fn f()\n    {source}f()\n"));
        let f = function(&module, "f");
        let loaded = only(f, loads_x);
        let entry = &f.blocks[0];
        let test = head(f, &loaded, azro_ir::Kind::Int);
        assert_eq!(test.label, entry.label, "{source}");
        let (int_arm, _) = arm(f, entry, true);
        assert!(
            int_arm.instrs.iter().any(|instruction| {
                matches!(&instruction.op, Op::Binary { op: found, .. } if *found == op)
            }),
            "{source}: the int arm holds {op:?}: {:?}",
            ops(int_arm)
        );
        let raise_arm = arm(f, entry, false).0;
        assert!(
            matches!(
                &raise_arm.term,
                Terminator::RaiseType { op, lhs, rhs: Some(_), .. } if *op == code && lhs == &loaded
            ),
            "{source}: {:?}",
            raise_arm.term
        );
    }
}

/// `x + "b"`: the string is the kind the operation admits, so the block tests
/// the kind byte for `AZVK_STR_STATIC` and for `AZVK_STR`, joined by `bor`;
/// the string edge reaches a block whose parameter receives the box and which
/// holds the concatenation (`dyn.binop AZOP_ADD`, which R18 lowers); the other
/// edge reaches `raise.type AZOP_ADD`: `int + str` is a pair the interpreter
/// rejects. The module plan proves the concatenation and marks its result a
/// value that may carry a handle.
#[test]
fn the_string_arm_concatenates_and_the_int_arm_raises() {
    let module = translated(&format!("{TWO_KINDS}fn f()\n    ? x + \"b\"\nf()\n"));
    let f = function(&module, "f");
    let loaded = only(f, loads_x);
    let entry = &f.blocks[0];
    assert_eq!(
        names(entry),
        [
            "load.global",
            "const.str",
            "box",
            "kind.test",
            "kind.test",
            "bor"
        ],
        "{:?}",
        ops(entry)
    );
    let boxed = entry.instrs[2]
        .result
        .clone()
        .expect("the box of the string");
    let test = head(f, &loaded, azro_ir::Kind::StrStatic);
    assert_eq!(test.label, entry.label);
    let (string_arm, args) = arm(f, entry, true);
    assert_eq!(args, std::slice::from_ref(&loaded));
    assert_eq!(string_arm.params.len(), 1, "{string_arm:?}");
    let parameter = &string_arm.params[0].name;
    assert_eq!(
        names(string_arm),
        ["dyn.binop", "print"],
        "{:?}",
        ops(string_arm)
    );
    assert!(
        matches!(
            &string_arm.instrs[0].op,
            Op::DynBinop { op: azro_ir::OperatorCode::Add, lhs, rhs }
                if lhs == parameter && rhs == &boxed
        ),
        "{:?}",
        string_arm.instrs[0]
    );
    let result = string_arm.instrs[0]
        .result
        .clone()
        .expect("the concatenation");
    let plans = azro_ir::strings::ModuleStrings::new(&module);
    let plan = plans.plan(f);
    assert!(plan.concatenations.contains(result.as_str()), "{plan:?}");
    assert!(plan.managed.contains(result.as_str()), "{plan:?}");
    let raise_arm = arm(f, entry, false).0;
    assert!(ops(raise_arm).is_empty(), "{:?}", ops(raise_arm));
    assert!(raises(
        raise_arm,
        azro_ir::OperatorCode::Add,
        &loaded,
        Some(&boxed)
    ));
}

/// A binding of one kind keeps its path: `x = 2` alone is unboxed to an `int`
/// at its read and added with no kind test and no arm that raises; `x = "a"`
/// alone keeps the unbox beside an `int` and the concatenation beside a
/// string, as before.
#[test]
fn a_binding_of_one_kind_keeps_its_path() {
    for source in [
        "x = 2\nfn f()\n    ? x + 1\nf()\n",
        "x = \"a\"\nfn f()\n    ? x + 1\nf()\n",
        "x = \"a\"\nfn f()\n    ? x + \"b\"\nf()\n",
    ] {
        let module = translated(source);
        let f = function(&module, "f");
        assert!(!dispatches(f), "{source}");
        assert!(
            f.blocks.len() <= 2,
            "{source}: the entry and the `err` block alone"
        );
    }
    let module = translated("x = 2\nfn f()\n    ? x + 1\nf()\n");
    assert_eq!(
        names(&function(&module, "f").blocks[0]),
        ["load.global", "unbox", "const.int", "iadd", "box", "print"]
    );
}

/// A binding of three or more kinds keeps the path it has: assigned an `int`,
/// a `str` and a `float`, it is typed `float`, its last value, unboxed to a
/// `float` at its read and added on floats with no kind test; assigned an
/// `int` and a `bool` it is refused by name as before.
#[test]
fn a_binding_of_three_kinds_keeps_its_path() {
    let module = translated("x = 1\nx = \"a\"\nx = 1.5\nfn f()\n    ? x + 1\nf()\n");
    let f = function(&module, "f");
    assert!(!dispatches(f));
    assert_eq!(
        names(&f.blocks[0]),
        [
            "load.global",
            "unbox",
            "const.int",
            "i2f",
            "fadd",
            "box",
            "print"
        ]
    );
    assert_eq!(f.blocks[0].instrs[1].ty, Some(Type::Float));
    let error = refused("x = 1\nx = true\nfn f()\n    ? x + 1\nf()\n");
    assert!(error.contains("the operator `+` on a `bool`"), "{error}");
}

/// An operation the first pass does not cover keeps the path it has: the
/// repetition (`x * 2`), whose `str` member is admitted through R55, a
/// service the slice does not name, keeps the repetition of a string the
/// translation knows (`*` since AZ-0359 too: the dynamic arithmetic of R12); a
/// comparison (`x == 1`) unboxes the box beside the
/// `int` through R16 as a box beside a scalar does; an addition on the box
/// (`x + x`, and `1 + x` since AZ-0354: the arithmetic on an operand the
/// analysis does not prove is one `dyn.binop` on two boxes, decided by R12
/// at run time). None builds a kind test or an arm that raises.
#[test]
fn an_operation_the_first_pass_does_not_cover_keeps_its_path() {
    for (source, expected) in [
        // Since AZ-0359 the repetition with a string operand the plan does
        // not prove is the dynamic arithmetic of R12, no unchecked R55.
        ("? x * 2\n", "dyn.binop"),
        ("? x == 1\n", "ieq"),
        ("? x + x\n", "dyn.binop"),
        ("? 1 + x\n", "dyn.binop"),
    ] {
        let module = translated(&format!("{TWO_KINDS}fn f()\n    {source}f()\n"));
        let f = function(&module, "f");
        assert!(!dispatches(f), "{source}");
        let text = f.blocks.iter().flat_map(ops).collect::<Vec<_>>().join("\n");
        assert!(text.contains(expected), "{source}: {text}");
    }
}

/// A call of the function before the second assignment meets the `int` arm:
/// the kinds come from every assignment of the module body, whatever the
/// order of the calls, so `f()` between `x = 1` and `x = "a"` dispatches too.
#[test]
fn a_call_between_the_two_assignments_dispatches_too() {
    let module = translated("x = 1\nfn f()\n    ? x + 1\nf()\nx = \"a\"\nf()\n");
    let f = function(&module, "f");
    let loaded = only(f, loads_x);
    assert_eq!(
        head(f, &loaded, azro_ir::Kind::Int).label,
        f.blocks[0].label
    );
}

/// Inside a `mem explicit` function the dispatch is not built: the arm that
/// raises calls a service of the runtime, and an explicit function reads a
/// scalar binding alone. The binding `x = 1`, `x = "a"` is refused there by
/// its type, as a binding of a managed kind is.
#[test]
fn an_explicit_function_does_not_dispatch() {
    let error = refused(&format!(
        "{TWO_KINDS}fn f() mem explicit:\n    ? x + 1\n    return 1\nf()\n"
    ));
    assert!(error.contains("`x`"), "{error}");
}
