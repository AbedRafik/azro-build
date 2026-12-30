//! A call, inside a `mem explicit` function, of a function that puts a
//! managed object on the call path of its caller is refused by the
//! translation with E-MEM-MANAGED, naming the callee and the function, at the
//! line and the column of the call (AZ-0145; VERIFY-54, answer 5; the
//! decision (308) of the Director). Before, the translation admitted the call
//! and the lowering refused it as an unsupported instruction at an IR
//! position with no source line. The closure is the one the lowering uses
//! (`azro_ir::managed::managed_functions`): the functions that hold
//! a creating or service form of the managed heap and their callers, through
//! as many calls as it takes; a clean function a holder calls stays out of
//! it.

use azro_ir::Module;
use azro_verify_pipeline::{TranslationDiagnostic, translate_module};

const MEM_MANAGED: &str = "E-MEM-MANAGED";

fn parsed(source: &str) -> azro_ast::Module {
    azro_parser::parse(source).expect("the source parses")
}

fn diagnostics(source: &str) -> Vec<TranslationDiagnostic> {
    translate_module(&parsed(source), "program", source)
        .expect_err("the native entry refuses the file")
}

fn translated(source: &str) -> Module {
    translate_module(&parsed(source), "program", source).expect("the file translates")
}

/// The line and the column of the call of `callee` in the body of `h`: the
/// first line after the header of `h` that holds `callee(`, read from the
/// text, not from the IR. The call stands in the entry block or in a block
/// of a branch of `h` (VERIFY-59, condition 1).
fn call_position(source: &str, callee: &str) -> (u32, u32) {
    let mut lines = source.lines().enumerate();
    lines
        .by_ref()
        .find(|(_, line)| line.starts_with("fn h("))
        .expect("the header of `h`");
    let (index, line) = lines
        .find(|(_, line)| line.contains(&format!("{callee}(")))
        .expect("the call of the callee in the body of `h`");
    let column = line.find(&format!("{callee}(")).expect("the callee") + 1;
    (index as u32 + 1, column as u32)
}

/// The callee creates a list and returns a scalar.
const DIRECT: &str = concat!(
    "fn alloc(n: int) -> int:\n    let xs = [n]\n    return len(xs)\n\n",
    "fn h() mem explicit -> int:\n    return alloc(3)\n",
);

/// The managed object is two levels down.
const TWO_LEVELS: &str = concat!(
    "fn alloc(n: int) -> int:\n    let xs = [n]\n    return len(xs)\n\n",
    "fn mid(n: int) -> int:\n    return alloc(n)\n\n",
    "fn h() mem explicit -> int:\n    return mid(3)\n",
);

/// A recursive callee that creates a list at its last call.
const RECURSIVE: &str = concat!(
    "fn down(n: int) -> int:\n    if n > 0:\n        return down(n - 1)\n",
    "    let xs = [n]\n    return len(xs)\n\n",
    "fn h() mem explicit -> int:\n    return down(3)\n",
);

/// Two functions that call each other, one of which creates a list.
const MUTUAL: &str = concat!(
    "fn even(n: int) -> int:\n    let xs = [n]\n    if n == 0:\n",
    "        return len(xs)\n    return odd(n - 1)\n\n",
    "fn odd(n: int) -> int:\n    if n == 0:\n        return 1\n",
    "    return even(n - 1)\n\n",
    "fn h() mem explicit -> int:\n    return even(3)\n",
);

/// The callee builds a string: the concatenation is a form of the managed
/// heap.
const STRING_BUILDING: &str = concat!(
    "fn build(n: int) -> int:\n    let s = \"a\" + \"b\"\n    return n + 1\n\n",
    "fn h() mem explicit -> int:\n    return build(3)\n",
);

/// The call stands in a block other than the entry: the then arm of an `if`
/// (VERIFY-59, condition 1). The translation refuses at 7:16, the lowering
/// at `@h/b1/0`.
const OUTSIDE_THE_ENTRY: &str = concat!(
    "fn alloc(n: int) -> int:\n    let xs = [n]\n    return len(xs)\n\n",
    "fn h(n: int) mem explicit -> int:\n    if n > 0:\n        return alloc(n)\n",
    "    return 0\n",
);

/// The managed call stands outside the entry block of the callee: `mid`
/// calls `alloc` in the then arm of its own `if`, and `h` calls `mid`
/// (VERIFY-63, R3). The closure reads every block of every function.
const CALLEE_OUTSIDE_ITS_ENTRY: &str = concat!(
    "fn alloc(n: int) -> int:\n    let xs = [n]\n    return len(xs)\n\n",
    "fn mid(n: int) -> int:\n    if n > 0:\n        return alloc(n)\n    return 0\n\n",
    "fn h() mem explicit -> int:\n    return mid(3)\n",
);

/// A callee of scalars alone.
const SCALARS: &str = concat!(
    "fn scalars(n: int) -> int:\n    return n + 1\n\n",
    "fn h() mem explicit -> int:\n    return scalars(3)\n",
);

/// A recursive callee of scalars alone.
const RECURSIVE_SCALARS: &str = concat!(
    "fn sum(n: int) -> int:\n    if n == 0:\n        return 0\n",
    "    return n + sum(n - 1)\n\n",
    "fn h() mem explicit -> int:\n    return sum(3)\n",
);

/// Two functions that call each other, of scalars alone.
const MUTUAL_SCALARS: &str = concat!(
    "fn even(n: int) -> int:\n    if n == 0:\n        return 1\n",
    "    return odd(n - 1)\n\n",
    "fn odd(n: int) -> int:\n    if n == 0:\n        return 0\n",
    "    return even(n - 1)\n\n",
    "fn h() mem explicit -> int:\n    return even(3)\n",
);

/// A holder (`m` creates a list) that calls a clean recursion, which the
/// explicit function calls too: the closure grows from the holders to their
/// callers, never from a caller to its callee.
const HOLDER_CALLS_SUM: &str = concat!(
    "fn sum(n: int) -> int:\n    if n == 0:\n        return 0\n",
    "    return n + sum(n - 1)\n\n",
    "fn m(n: int) -> int:\n    let xs = [n]\n    return sum(n) + len(xs)\n\n",
    "fn h() mem explicit -> int:\n    return sum(3)\n",
);

/// The refused programs, with the callee of `h` each one names.
const REFUSED: [(&str, &str, &str); 7] = [
    ("direct", DIRECT, "alloc"),
    ("two levels", TWO_LEVELS, "mid"),
    ("recursive", RECURSIVE, "down"),
    ("mutual", MUTUAL, "even"),
    ("string building", STRING_BUILDING, "build"),
    ("outside the entry block", OUTSIDE_THE_ENTRY, "alloc"),
    (
        "callee outside its entry block",
        CALLEE_OUTSIDE_ITS_ENTRY,
        "mid",
    ),
];

/// The admitted programs.
const ADMITTED: [(&str, &str); 4] = [
    ("scalars", SCALARS),
    ("recursive scalars", RECURSIVE_SCALARS),
    ("mutual scalars", MUTUAL_SCALARS),
    ("holder calls a clean recursion", HOLDER_CALLS_SUM),
];

/// One diagnostic, in `function`, whose text holds every part of `parts`.
fn refused(source: &str, function: &str, parts: &[&str]) -> TranslationDiagnostic {
    let diagnostics = diagnostics(source);
    assert_eq!(diagnostics.len(), 1, "{diagnostics:?}");
    let diagnostic = diagnostics.into_iter().next().expect("one diagnostic");
    assert_eq!(diagnostic.function, function, "{diagnostic:?}");
    let text = format!("{} {}", diagnostic.function, diagnostic.message);
    for part in parts {
        assert!(
            text.contains(part),
            "the refusal does not name {part:?}: {diagnostic:?}"
        );
    }
    diagnostic
}

/// A call of a function that puts a managed object on the call path of its
/// caller — directly, two levels down, through a recursion, through a cycle
/// of calls, or through a concatenation of strings — is refused inside a
/// `mem explicit` function with E-MEM-MANAGED: one diagnostic that names the
/// callee and the function, at the line and the column of the call.
#[test]
fn a_call_of_a_callee_that_touches_a_managed_object_is_refused_at_the_call() {
    for (name, source, callee) in REFUSED {
        let diagnostic = refused(
            source,
            "h",
            &[
                MEM_MANAGED,
                &format!("a call of `{callee}`"),
                "`h`",
                "call path",
            ],
        );
        let expected = call_position(source, callee);
        assert_eq!(
            (diagnostic.line, diagnostic.column),
            expected,
            "{name}: the position of the call"
        );
        let offset = source
            .lines()
            .map(str::len)
            .take(expected.0 as usize - 1)
            .sum::<usize>()
            + expected.0 as usize
            - 1
            + expected.1 as usize
            - 1;
        assert_eq!(
            diagnostic.span.start, offset,
            "{name}: the span of the call"
        );
    }
    let direct = refused(DIRECT, "h", &[MEM_MANAGED]);
    assert_eq!((direct.line, direct.column), (6, 12), "{direct:?}");
    // The call of the then arm of an `if` stands outside the entry block of
    // `h` (VERIFY-59, condition 1): the closure reads every block.
    let outside = refused(OUTSIDE_THE_ENTRY, "h", &[MEM_MANAGED]);
    assert_eq!((outside.line, outside.column), (7, 16), "{outside:?}");
}

/// The refusal is that of the callees in the closure alone: a callee of
/// scalars alone, through a recursion or a cycle, and a clean recursion a
/// holder calls translate.
#[test]
fn a_clean_callee_called_by_a_holder_stays_out_of_the_closure() {
    for (name, source) in ADMITTED {
        let module = translated(source);
        assert!(
            module
                .functions
                .iter()
                .any(|function| function.name.as_str() == "h"),
            "{name}: `h` is translated"
        );
    }
    let module = translated(HOLDER_CALLS_SUM);
    let holds = |function: &str, text: &str| {
        module
            .functions
            .iter()
            .find(|function_| function_.name.as_str() == function)
            .expect("the function")
            .blocks
            .iter()
            .flat_map(|block| block.instrs.iter())
            .any(|instruction| azro_ir::printer::print_instruction(instruction).contains(text))
    };
    assert!(holds("m", "list.new"), "`m` is a holder");
    assert!(holds("h", "call @sum"), "`h` calls the clean recursion");
}

/// The refusal is that of the explicit domain alone: the same calls inside
/// an ordinary function translate.
#[test]
fn the_same_calls_inside_an_ordinary_function_translate() {
    for (name, source, _) in REFUSED {
        let automatic = source.replacen(" mem explicit -> int:", " -> int:", 1);
        assert_ne!(
            automatic, source,
            "{name}: the header of `h` carries the modifier"
        );
        let module = translated(&automatic);
        if name == "outside the entry block" {
            // The premise of the shape: the call of `h` stands in a block
            // other than its entry block.
            let h = module
                .functions
                .iter()
                .find(|function| function.name.as_str() == "h")
                .expect("`h`");
            assert_eq!(
                calls_of(h),
                [("b1", 0, "alloc")],
                "{name}: the position of the call in `h`"
            );
        }
        if name == "callee outside its entry block" {
            // The premise of the shape: the managed call of `mid` stands in
            // a block other than the entry block of `mid`.
            let mid = module
                .functions
                .iter()
                .find(|function| function.name.as_str() == "mid")
                .expect("`mid`");
            assert_eq!(
                calls_of(mid),
                [("b1", 0, "alloc")],
                "{name}: the position of the call in `mid`"
            );
        }
    }
}

/// The calls of `function`: the label of the block of each `call`, its index
/// in that block and the name of its callee.
fn calls_of(function: &azro_ir::Function) -> Vec<(&str, usize, &str)> {
    function
        .blocks
        .iter()
        .flat_map(|block| {
            block
                .instrs
                .iter()
                .enumerate()
                .filter_map(move |(index, instruction)| match &instruction.op {
                    azro_ir::Op::Call { callee, .. } => {
                        Some((block.label.as_str(), index, callee.as_str()))
                    }
                    _ => None,
                })
        })
        .collect()
}
