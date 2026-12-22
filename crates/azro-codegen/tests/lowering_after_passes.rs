//! The regression tests of the lowering (`llvm23-1`, card AZ-0107, item
//! 3): the LLVM IR of each rule of slice 0 is pinned after the passes of
//! LLVM that the pipeline runs (`default<O2>`).
//!
//! The fixtures hold constants, and the IR builder folds constants; here
//! every rule is read on operands LLVM cannot fold: an int the service R5
//! returns on two constants, a bool a comparison of two such ints
//! returns. The instruction the lowering builds must then survive the
//! pipeline unchanged: its opcode and its operands in order. The IR is
//! read as LLVM prints it, normalised (unnamed temporaries, block labels,
//! the numbers of the slots the lowering generates, alignments, metadata
//! and the attributes the passes add). Where LLVM may choose another
//! canonical form (`neg` for `sub 0, x`, the operands of a commutative
//! operation in either order), the pin lists the forms.
//!
//! A pin that the lowered IR does not hold describes the lowering wrongly;
//! the test says so, so that a wrong pin is not taken for a changed
//! lowering. The rules of a function other than the module live in a
//! callee too large to inline, called twice: its signature, the bool at
//! the boundary and the call-depth bracket stay in its body after the
//! passes, and the call in the program stays a call. A deliberate error
//! in a lowering rule (another opcode, another operand, a flag) changes
//! or removes the line: the pin fails.
//!
//! The range literal has no lowering rule at this commit (card AZ-0064):
//! nothing of it reaches LLVM, so there is no IR to pin.

#![cfg(feature = "llvm23-1")]

mod common;

use std::collections::BTreeSet;
use std::sync::{Mutex, MutexGuard};

use azro_codegen::abi;
use azro_codegen::{CompileOptions, CompiledSlice, Optimization, compile_slice};
use azro_ir::{BinaryOp, Module, Type, UnaryOp, ValueId};
use common::FnBuilder;

/// LLVM's target initialisation is not a per-context service: the tests of
/// this binary take this lock so that they do not initialise it concurrently.
static LLVM: Mutex<()> = Mutex::new(());

fn lock() -> MutexGuard<'static, ()> {
    LLVM.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// The program entry: the function the module body lowers to.
const PROGRAM: &str = "@azro_program_main(";

/// Compiles `module` with the default pipeline and returns the IR before
/// and after it; the files are removed.
fn compile(module: Module) -> CompiledSlice {
    let out_dir = std::env::temp_dir().join(format!(
        "azro-codegen-after-{}-{}",
        module.name,
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&out_dir);
    let options = CompileOptions {
        optimization: Optimization::Default,
        out_dir: out_dir.clone(),
        stem: "after".to_owned(),
    };
    let compiled = compile_slice(&module, &options)
        .unwrap_or_else(|error| panic!("module {} does not compile: {error:?}", module.name));
    let _ = std::fs::remove_dir_all(&out_dir);
    compiled
}

/// The attribute tokens the passes add to calls, definitions and
/// parameters: they carry no rule of the lowering.
const ATTRIBUTES: &[&str] = &[
    "align",
    "nonnull",
    "noundef",
    "noalias",
    "nocapture",
    "nocallback",
    "nounwind",
    "willreturn",
    "readonly",
    "readnone",
    "writeonly",
    "signext",
    "zeroext",
    "inreg",
    "noext",
    "writable",
    "dead_on_unwind",
];

/// A word of the IR and the punctuation that closes it (`%3,` -> `%3`, `,`).
fn split_punct(word: &str) -> (&str, &str) {
    let end = word.len()
        - word
            .bytes()
            .rev()
            .take_while(|byte| matches!(byte, b',' | b';' | b')'))
            .count();
    word.split_at(end)
}

/// The IR as LLVM prints it, with what the passes may change on their own
/// taken out: unnamed temporaries (`%7`), block labels, the numbers of the
/// slots the lowering generates (`%out.3`, `%print.slot.7`), alignments,
/// metadata and attributes. The lines that are neither instructions nor
/// definitions are dropped; the closing brace of a function stays, so
/// that the lines of one function can be told from those of another.
fn normalise(ir: &str) -> String {
    let mut lines = Vec::new();
    for line in ir.lines() {
        let line = line.trim_end();
        let kept = line == "}"
            || ((line.starts_with("  ") && !line.starts_with("  ;"))
                || line.starts_with("define ")
                || line.starts_with("declare "));
        if !kept {
            continue;
        }
        let mut out: Vec<String> = Vec::new();
        let mut words = line.split_whitespace().peekable();
        while let Some(word) = words.next() {
            if word == "label" || word == "align" {
                out.push(word.to_owned());
                if let Some(next) = words.next() {
                    // `label %b_err` and `align 8`: the label is normalised
                    // here, the alignment is dropped.
                    let (head, tail) = split_punct(next);
                    if word == "label" {
                        out.push(format!("%#{tail}"));
                    }
                }
                continue;
            }
            if ATTRIBUTES.contains(&word)
                || word.starts_with("dereferenceable")
                || word.starts_with("captures")
                || word.starts_with('!')
                || word.starts_with('#')
                || word.starts_with("range(")
                || word.starts_with("nofpclass(")
                || word.starts_with("initializes(")
            {
                continue;
            }
            let (head, tail) = split_punct(word);
            let head = match head.strip_prefix('%') {
                Some(rest)
                    if !rest.is_empty() && rest.bytes().all(|byte| byte.is_ascii_digit()) =>
                {
                    "%#"
                }
                Some(rest) if rest.starts_with("print.slot.") => "%print.slot.#",
                Some(rest) if rest.starts_with("out.") => "%out.#",
                _ => head,
            };
            out.push(format!("{head}{tail}"));
        }
        lines.push(out.join(" "));
    }
    lines.join("\n")
}

/// The lines of the function whose definition holds `header`.
fn function<'a>(ir: &'a str, header: &str) -> Vec<&'a str> {
    let mut inside = false;
    ir.lines()
        .filter(|line| {
            if line.starts_with("define ") {
                inside = line.contains(header);
            } else if line == "}" {
                inside = false;
            }
            inside
        })
        .collect()
}

/// A line of the normalised IR: the fragments it must contain.
struct Line(Vec<String>);

impl Line {
    fn matches(&self, line: &str) -> bool {
        self.0
            .iter()
            .all(|fragment| line.contains(fragment.as_str()))
    }

    fn text(&self) -> String {
        self.0.join(" | ")
    }
}

/// One exact line.
fn text_line(text: String) -> Line {
    Line(vec![text])
}

/// One line that holds every part.
fn line_of(parts: Vec<String>) -> Line {
    Line(parts)
}

/// Where the lines of a rule must be: one line anywhere, or the steps in
/// order, each at most two lines after the previous.
enum Anchor {
    One(Vec<Line>),
    Run(Vec<String>),
}

impl Anchor {
    fn text(&self) -> String {
        match self {
            Self::One(alternatives) => alternatives
                .iter()
                .map(Line::text)
                .collect::<Vec<_>>()
                .join(" ; or "),
            Self::Run(steps) => steps.join(" ; then "),
        }
    }
}

/// A rule of the lowering and the IR the pipeline must keep.
struct Pin {
    rule: &'static str,
    anchor: Anchor,
}

/// A pin on one exact line of the normalised IR.
fn line(rule: &'static str, text: String) -> Pin {
    any(rule, vec![text_line(text)])
}

/// A pin on one line that holds every part.
fn fragments(rule: &'static str, parts: Vec<String>) -> Pin {
    Pin {
        rule,
        anchor: Anchor::One(vec![line_of(parts)]),
    }
}

/// A pin on one line among its alternatives.
fn any(rule: &'static str, alternatives: Vec<Line>) -> Pin {
    Pin {
        rule,
        anchor: Anchor::One(alternatives),
    }
}

/// A pin on steps in order.
fn run(rule: &'static str, steps: Vec<String>) -> Pin {
    Pin {
        rule,
        anchor: Anchor::Run(steps),
    }
}

fn located(anchor: &Anchor, lines: &[&str]) -> bool {
    match anchor {
        Anchor::One(alternatives) => lines
            .iter()
            .any(|line| alternatives.iter().any(|expected| expected.matches(line))),
        Anchor::Run(steps) => {
            'start: for (start, line) in lines.iter().enumerate() {
                if !line.contains(steps[0].as_str()) {
                    continue;
                }
                let mut at = start;
                for step in &steps[1..] {
                    let end = (at + 3).min(lines.len());
                    match (at + 1..end).find(|&index| lines[index].contains(step.as_str())) {
                        Some(index) => at = index,
                        None => continue 'start,
                    }
                }
                return true;
            }
            false
        }
    }
}

/// Checks every pin against the function `header` before and after the
/// pipeline; at least `minimum` rules are pinned, so that the list cannot
/// shrink unnoticed.
fn assert_pinned(compiled: &CompiledSlice, header: &str, pins: &[Pin], minimum: usize) {
    assert!(
        pins.len() >= minimum,
        "only {} rules are pinned, {} at least",
        pins.len(),
        minimum
    );
    let rules: BTreeSet<&str> = pins.iter().map(|pin| pin.rule).collect();
    assert_eq!(rules.len(), pins.len(), "a rule is pinned twice");
    let before = normalise(&compiled.ir_before);
    let after = normalise(&compiled.ir_after);
    let lowered = function(&before, header);
    let optimised = function(&after, header);
    assert!(
        !lowered.is_empty(),
        "no function {header} in the lowered IR:\n{before}"
    );
    assert!(
        !optimised.is_empty(),
        "no function {header} after the pipeline:\n{after}"
    );
    let mut wrong = Vec::new();
    let mut lost = Vec::new();
    for pin in pins {
        let was = located(&pin.anchor, &lowered);
        let is = located(&pin.anchor, &optimised);
        if was && is {
            continue;
        }
        if was {
            lost.push(format!("{}: {}", pin.rule, pin.anchor.text()));
        } else {
            wrong.push(format!("{}: {}", pin.rule, pin.anchor.text()));
        }
    }
    if !wrong.is_empty() || !lost.is_empty() {
        panic!(
            "pins that do not describe the lowered IR (wrong):\n  {}\n\
             pins that the pipeline did not keep (lost):\n  {}\n\
             --- lowered IR, normalised ---\n{before}\n\
             --- after the pipeline, normalised ---\n{after}",
            wrong.join("\n  "),
            lost.join("\n  ")
        );
    }
}

/// `%v<id>`, the name the lowering gives to the result of an instruction.
fn v(id: &ValueId) -> String {
    format!("%v{}", id.as_str())
}

/// An int LLVM cannot fold: the service R5 on two constants.
fn opaque(f: &mut FnBuilder, lhs: i64, rhs: i64) -> ValueId {
    let l = f.cint(lhs);
    let r = f.cint(rhs);
    f.ifloor_div(&l, &r)
}

/// `{result} = {opcode} {a}, {b}`: a commutative operation, either order.
fn commutative(
    rule: &'static str,
    result: &ValueId,
    opcode: &str,
    lhs: &ValueId,
    rhs: &ValueId,
) -> Pin {
    any(
        rule,
        vec![
            text_line(format!("{} = {opcode} {}, {}", v(result), v(lhs), v(rhs))),
            text_line(format!("{} = {opcode} {}, {}", v(result), v(rhs), v(lhs))),
        ],
    )
}

/// `{result} = icmp {predicate} i64 {a}, {b}`: a comparison, or the
/// comparison of its operands in the other order.
fn compare(
    rule: &'static str,
    result: &ValueId,
    predicate: &str,
    swapped: &str,
    lhs: &ValueId,
    rhs: &ValueId,
) -> Pin {
    any(
        rule,
        vec![
            text_line(format!(
                "{} = icmp {predicate} i64 {}, {}",
                v(result),
                v(lhs),
                v(rhs)
            )),
            text_line(format!(
                "{} = icmp {swapped} i64 {}, {}",
                v(result),
                v(rhs),
                v(lhs)
            )),
        ],
    )
}

/// The error edge after `call`: the status is tested and the edge to `err`
/// taken at once.
fn error_edge(rule: &'static str, call: String) -> Pin {
    run(
        rule,
        vec![
            call,
            "%# = icmp ne i32 %#, 0".to_owned(),
            "br i1 %#, label %#, label %#".to_owned(),
        ],
    )
}

/// The constants and every operation on opaque operands, boxed and printed,
/// with the pins of their rules.
fn operations() -> (Module, Vec<Pin>) {
    let mut f = FnBuilder::new("module", &[], Type::None);
    let mut q = Vec::new();
    for (lhs, rhs) in [
        (10, 3),
        (100, 7),
        (7, 2),
        (9, 4),
        (50, 9),
        (33, 5),
        (64, 8),
        (81, 10),
    ] {
        q.push(opaque(&mut f, lhs, rhs));
    }
    let forty_two = f.cint(42);
    f.print_int(&forty_two);
    let yes = f.cbool(true);
    f.print_bool(&yes);
    let add = f.iadd(&q[0], &q[1]);
    f.print_int(&add);
    let sub = f.isub(&q[2], &q[3]);
    f.print_int(&sub);
    let mul = f.imul(&q[4], &q[5]);
    f.print_int(&mul);
    let band = f.binary(BinaryOp::BAnd, &q[6], &q[7]);
    f.print_int(&band);
    let bor = f.binary(BinaryOp::BOr, &q[0], &q[2]);
    f.print_int(&bor);
    let bxor = f.binary(BinaryOp::BXor, &q[1], &q[3]);
    f.print_int(&bxor);
    let neg = f.ineg(&q[4]);
    f.print_int(&neg);
    let not = f.unary(UnaryOp::BNot, &q[5]);
    f.print_int(&not);
    let lt = f.binary(BinaryOp::ILt, &q[6], &q[0]);
    f.print_bool(&lt);
    let le = f.binary(BinaryOp::ILe, &q[7], &q[1]);
    f.print_bool(&le);
    let gt = f.binary(BinaryOp::IGt, &q[2], &q[6]);
    f.print_bool(&gt);
    let ge = f.binary(BinaryOp::IGe, &q[3], &q[7]);
    f.print_bool(&ge);
    let eq = f.binary(BinaryOp::IEq, &q[4], &q[0]);
    f.print_bool(&eq);
    let ne = f.binary(BinaryOp::INe, &q[5], &q[1]);
    f.print_bool(&ne);
    let rem = f.imod(&q[6], &q[1]);
    f.print_int(&rem);
    let b1 = f.binary(BinaryOp::ILt, &q[0], &q[4]);
    f.print_bool(&b1);
    let b2 = f.binary(BinaryOp::IGt, &q[1], &q[5]);
    f.print_bool(&b2);
    let b3 = f.binary(BinaryOp::ILe, &q[2], &q[6]);
    f.print_bool(&b3);
    let cand = f.binary(BinaryOp::BAnd, &b1, &b2);
    f.print_bool(&cand);
    let cor = f.binary(BinaryOp::BOr, &b2, &b3);
    f.print_bool(&cor);
    let cxor = f.binary(BinaryOp::BXor, &b3, &b1);
    f.print_bool(&cxor);
    let beq = f.binary(BinaryOp::BEq, &b1, &b3);
    f.print_bool(&beq);
    let bne = f.binary(BinaryOp::BNe, &b2, &b1);
    f.print_bool(&bne);
    let truth = f.truthy(&q[7]);
    f.print_bool(&truth);
    f.ret(None);
    let module = common::module("ops", vec![f.finish()]);

    let pins = vec![
        line(
            "const.int",
            "store %azro.value { i64 1, i64 42 }, ptr %print.slot.#".to_owned(),
        ),
        line(
            "const.bool",
            "store %azro.value { i64 3, i64 1 }, ptr %print.slot.#".to_owned(),
        ),
        commutative("iadd", &add, "add i64", &q[0], &q[1]),
        line(
            "isub",
            format!("{} = sub i64 {}, {}", v(&sub), v(&q[2]), v(&q[3])),
        ),
        commutative("imul", &mul, "mul i64", &q[4], &q[5]),
        commutative("band on ints", &band, "and i64", &q[6], &q[7]),
        commutative("bor on ints", &bor, "or i64", &q[0], &q[2]),
        commutative("bxor on ints", &bxor, "xor i64", &q[1], &q[3]),
        any(
            "ineg",
            vec![
                text_line(format!("{} = sub i64 0, {}", v(&neg), v(&q[4]))),
                text_line(format!("{} = neg i64 {}", v(&neg), v(&q[4]))),
            ],
        ),
        any(
            "bnot",
            vec![
                text_line(format!("{} = xor i64 {}, -1", v(&not), v(&q[5]))),
                text_line(format!("{} = not i64 {}", v(&not), v(&q[5]))),
            ],
        ),
        compare("ilt", &lt, "slt", "sgt", &q[6], &q[0]),
        compare("ile", &le, "sle", "sge", &q[7], &q[1]),
        compare("igt", &gt, "sgt", "slt", &q[2], &q[6]),
        compare("ige", &ge, "sge", "sle", &q[3], &q[7]),
        commutative("ieq", &eq, "icmp eq i64", &q[4], &q[0]),
        commutative("ine", &ne, "icmp ne i64", &q[5], &q[1]),
        commutative("band on bools", &cand, "and i1", &b1, &b2),
        commutative("bor on bools", &cor, "or i1", &b2, &b3),
        commutative("bxor on bools", &cxor, "xor i1", &b3, &b1),
        commutative("beq", &beq, "icmp eq i1", &b1, &b3),
        commutative("bne", &bne, "icmp ne i1", &b2, &b1),
        line(
            "truthy",
            format!("{} = icmp ne i64 {}, 0", v(&truth), v(&q[7])),
        ),
        line(
            "ifloor_div (R5)",
            "%# = call i32 @azro_num_floor_div_i64(ptr %#, i64 10, i64 3, ptr %out.#)".to_owned(),
        ),
        error_edge(
            "the error edge after R5",
            "%# = call i32 @azro_num_floor_div_i64(ptr %#, i64 10, i64 3, ptr %out.#)".to_owned(),
        ),
        line(
            "the result of R5 is read from its slot",
            format!("{} = load i64, ptr %out.#", v(&q[0])),
        ),
        line(
            "imod (R6)",
            "%# = call i32 @azro_num_rem_i64(ptr %#, i64 64, i64 100, ptr %out.#)".to_owned(),
        ),
        error_edge(
            "the error edge after R6",
            "%# = call i32 @azro_num_rem_i64(ptr %#, i64 64, i64 100, ptr %out.#)".to_owned(),
        ),
        line(
            "the result of R6 is read from its slot",
            format!("{} = load i64, ptr %out.#", v(&rem)),
        ),
        any(
            "box of an int: the kind 1 and the payload",
            vec![
                text_line(format!(
                    "insertvalue %azro.value {{ i64 1, i64 0 }}, i64 {}, 1",
                    v(&add)
                )),
                text_line(format!("store %azro.value {{ i64 1, i64 {} }}", v(&add))),
                line_of(vec!["{ i64 1,".to_owned(), v(&add)]),
            ],
        ),
        fragments(
            "box of a bool: the payload is extended",
            vec!["= zext i1".to_owned(), v(&lt), "to i64".to_owned()],
        ),
        fragments("box of a bool: the kind 3", vec!["{ i64 3,".to_owned()]),
        line(
            "print (R3)",
            "%# = call i32 @azro_io_print_value(ptr %#, ptr %print.slot.#)".to_owned(),
        ),
        error_edge(
            "the error edge after print",
            "%# = call i32 @azro_io_print_value(ptr %#, ptr %print.slot.#)".to_owned(),
        ),
        fragments(
            "print: the box in a slot of the entry block",
            vec![
                "store %azro.value".to_owned(),
                "ptr %print.slot.#".to_owned(),
            ],
        ),
        line("ret of the module body", "ret void".to_owned()),
    ];
    (module, pins)
}

/// A callee too large to inline (it calls R5 25 times), with a bool in
/// and out and the call-depth bracket, and the program that calls it twice:
/// the pins of the function rules, in the callee and in the program.
fn calls() -> (Module, Vec<Pin>, Vec<Pin>) {
    let n = ValueId::new("n".to_owned());
    let c = ValueId::new("c".to_owned());
    let mut g = FnBuilder::new("big", &[("n", Type::Int), ("c", Type::Bool)], Type::Bool);
    let mut acc = opaque(&mut g, 12, 5);
    for (lhs, rhs) in [
        (11, 3),
        (13, 5),
        (17, 2),
        (19, 4),
        (23, 7),
        (29, 3),
        (31, 5),
        (37, 2),
        (41, 4),
        (43, 7),
        (47, 3),
        (53, 5),
        (59, 2),
        (61, 4),
        (67, 7),
        (71, 3),
        (73, 5),
        (79, 2),
        (83, 4),
        (89, 7),
        (97, 3),
        (101, 5),
        (103, 2),
        (107, 4),
    ] {
        let q = opaque(&mut g, lhs, rhs);
        acc = g.iadd(&acc, &q);
    }
    g.print_int(&acc);
    let less = g.binary(BinaryOp::ILt, &acc, &n);
    let result = g.binary(BinaryOp::BAnd, &c, &less);
    g.ret(Some(&result));

    let mut f = FnBuilder::new("module", &[], Type::None);
    let q1 = opaque(&mut f, 20, 6);
    let q2 = opaque(&mut f, 30, 7);
    let b1 = f.binary(BinaryOp::ILt, &q1, &q2);
    let r1 = f.call("big", &[&q1, &b1], Type::Bool);
    f.print_bool(&r1);
    let q3 = opaque(&mut f, 40, 9);
    let b2 = f.binary(BinaryOp::IGe, &q3, &q1);
    let r2 = f.call("big", &[&q3, &b2], Type::Bool);
    f.print_bool(&r2);
    f.ret(None);
    let module = common::module("calls", vec![g.finish(), f.finish()]);

    let big = abi::mangle_function("calls", "big");
    let callee = vec![
        line(
            "the signature of a function: a bool result is one byte",
            format!("define internal i8 @{big}(ptr %#, i64 %#, i8 %#)"),
        ),
        line(
            "a bool parameter arrives as one byte and is tested",
            "%# = icmp ne i8 %#, 0".to_owned(),
        ),
        any(
            "a bool parameter is used as an i1",
            vec![
                text_line(format!("and i1 %#, {}", v(&less))),
                text_line(format!("and i1 {}, %#", v(&less))),
            ],
        ),
        fragments(
            "pending_error is field 0",
            vec!["getelementptr".to_owned(), "i32 0, i32 0".to_owned()],
        ),
        fragments(
            "call_depth is field 2",
            vec!["%azro.thread, ptr".to_owned(), "i32 0, i32 2".to_owned()],
        ),
        fragments(
            "max_call_depth is field 3",
            vec!["%azro.thread, ptr".to_owned(), "i32 0, i32 3".to_owned()],
        ),
        line(
            "the bracket reads call_depth",
            "%old_depth = load i64, ptr".to_owned(),
        ),
        line(
            "the bracket counts the call",
            "%new_depth = add i64 %old_depth, 1".to_owned(),
        ),
        line(
            "the bracket reads max_call_depth",
            "%max_depth = load i64, ptr".to_owned(),
        ),
        any(
            "the bracket compares the depths",
            vec![
                text_line("%depth_over = icmp ugt i64 %new_depth, %max_depth".to_owned()),
                text_line("%depth_over = icmp ult i64 %max_depth, %new_depth".to_owned()),
                text_line("%depth_over = icmp uge i64 %old_depth, %max_depth".to_owned()),
                text_line("%depth_over = icmp ule i64 %max_depth, %old_depth".to_owned()),
            ],
        ),
        fragments(
            "a call too deep raises the stack overflow (code 5)",
            vec![
                "call i32 @azro_err_raise(ptr".to_owned(),
                "i32 5)".to_owned(),
            ],
        ),
        fragments(
            "the bracket stores the new depth",
            vec!["store i64 %new_depth, ptr".to_owned()],
        ),
        fragments(
            "the exit of the bracket restores the old depth",
            vec!["store i64 %old_depth, ptr".to_owned()],
        ),
        fragments(
            "a bool return leaves as one byte",
            vec!["= zext i1".to_owned(), "to i8".to_owned()],
        ),
        line("ret of a value of the function", "ret i8 ".to_owned()),
        any(
            "the pending error is read as an i32",
            vec![
                text_line("%pending_error = load i32, ptr".to_owned()),
                text_line("= load i32, ptr".to_owned()),
            ],
        ),
        error_edge(
            "the error edge after a service in a function",
            "%# = call i32 @azro_num_floor_div_i64(ptr".to_owned(),
        ),
        line(
            "print in a function (R3)",
            "%# = call i32 @azro_io_print_value(ptr %#, ptr %print.slot.#)".to_owned(),
        ),
    ];
    let program = vec![
        fragments(
            "a call to a function of the module",
            vec![
                format!("call i8 @{big}(ptr"),
                format!("i64 {}, i8 ", v(&q1)),
            ],
        ),
        line(
            "a bool argument leaves as one byte",
            format!("%# = zext i1 {} to i8", v(&b1)),
        ),
        fragments(
            "the pending error is read after the call",
            vec!["%pending_error = load i32, ptr".to_owned()],
        ),
        error_edge(
            "a call, then the pending error read and tested",
            format!("call i8 @{big}(ptr"),
        ),
        line(
            "a bool result arrives as a byte and is tested",
            format!("%# = icmp ne i8 {}, 0", v(&r1)),
        ),
        line("ret of the module body", "ret void".to_owned()),
    ];
    (module, callee, program)
}

/// An `if` whose two arms join on a block parameter, then a `while` loop
/// on an opaque bound: the pins of the control flow.
fn control_flow() -> (Module, Vec<Pin>) {
    let mut f = FnBuilder::new("module", &[], Type::None);
    let q1 = opaque(&mut f, 11, 3);
    let q2 = opaque(&mut f, 17, 5);
    let cond = f.binary(BinaryOp::ILt, &q1, &q2);
    f.br(&cond, ("then", &[]), ("else", &[]));
    let _ = f.block("then", &[]);
    let sum = f.iadd(&q1, &q2);
    f.jump("end", &[&sum]);
    let _ = f.block("else", &[]);
    f.print_int(&q2);
    f.jump("end", &[&q1]);
    let end = f.block("end", &[("v", Type::Int)]);
    f.print_int(&end[0]);
    let zero = f.cint(0);
    f.jump("head", &[&zero, &zero]);
    let head = f.block("head", &[("i", Type::Int), ("total", Type::Int)]);
    let bound = opaque(&mut f, 12, 4);
    let more = f.binary(BinaryOp::ILt, &head[0], &bound);
    f.br(&more, ("body", &[]), ("exit", &[&head[0], &head[1]]));
    let _ = f.block("body", &[]);
    let total = f.iadd(&head[1], &head[0]);
    let one = f.cint(1);
    let next = f.iadd(&head[0], &one);
    f.jump("head", &[&next, &total]);
    let exit = f.block("exit", &[("i", Type::Int), ("total", Type::Int)]);
    f.print_int(&exit[0]);
    f.print_int(&exit[1]);
    f.ret(None);
    let module = common::module("flow", vec![f.finish()]);

    let pins = vec![
        any(
            "br on a condition",
            vec![
                text_line(format!("br i1 {}, label %#, label %#", v(&cond))),
                text_line(format!("br i1 {}, label %#, label %#", v(&more))),
            ],
        ),
        any(
            "one phi per block parameter",
            vec![
                line_of(vec!["%vend_5f_v = phi i64 [".to_owned(), v(&sum), v(&q1)]),
                text_line(format!(
                    "select i1 {}, i64 {}, i64 {}",
                    v(&cond),
                    v(&sum),
                    v(&q1)
                )),
                text_line(format!(
                    "select i1 {}, i64 {}, i64 {}",
                    v(&cond),
                    v(&q1),
                    v(&sum)
                )),
            ],
        ),
        any(
            "the parameters of a loop head are phis",
            vec![
                text_line("%vhead_5f_i = phi i64".to_owned()),
                text_line("%vhead_5f_total = phi i64".to_owned()),
            ],
        ),
        commutative(
            "iadd in the body of the loop",
            &total,
            "add i64",
            &head[1],
            &head[0],
        ),
        fragments(
            "the step of the loop is an add of 1 on the parameter",
            vec!["= add".to_owned(), "i64 %vhead_5f_i, 1".to_owned()],
        ),
        any(
            "the condition of the loop is a comparison of the parameter",
            vec![
                text_line(format!("icmp slt i64 %vhead_5f_i, {}", v(&bound))),
                text_line(format!("icmp sge i64 %vhead_5f_i, {}", v(&bound))),
                text_line(format!("icmp sgt i64 {}, %vhead_5f_i", v(&bound))),
                text_line(format!("icmp sle i64 {}, %vhead_5f_i", v(&bound))),
            ],
        ),
        fragments("jump", vec!["br label %#".to_owned()]),
    ];
    (module, pins)
}

#[test]
fn the_operations_survive_the_default_pipeline() {
    let _guard = lock();
    let (module, pins) = operations();
    let compiled = compile(module);
    assert_pinned(&compiled, PROGRAM, &pins, 35);
}

#[test]
fn the_function_rules_survive_the_default_pipeline() {
    let _guard = lock();
    let (module, callee, program) = calls();
    let compiled = compile(module);
    let big = format!("@{}", abi::mangle_function("calls", "big"));
    assert_pinned(&compiled, &big, &callee, 18);
    assert_pinned(&compiled, PROGRAM, &program, 6);
}

#[test]
fn the_control_flow_rules_survive_the_default_pipeline() {
    let _guard = lock();
    let (module, pins) = control_flow();
    let compiled = compile(module);
    assert_pinned(&compiled, PROGRAM, &pins, 7);
}
