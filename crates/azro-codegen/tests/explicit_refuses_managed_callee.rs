//! The call path of a `mem explicit` function does no work of the collector
//! (AZ-0145; VERIFY-52, condition 1; the decisions (302) and (308) of the
//! Director). A call, inside such a function, of a function that puts a
//! managed object on the path of its caller — directly (a `list.new`, a
//! `dyn.binop`, a call whose result is a box) or through its own callees —
//! is refused twice, by one definition: the translation computes the closure
//! where the functions of the file are translated and refuses the call with
//! E-MEM-MANAGED, naming the callee and the function at the line of the call;
//! the lowering refuses the same call as an unsupported instruction, whatever
//! its plan, so that an emitter admitted without that check cannot open the
//! path silently. Before, the translation admitted the shape and only the
//! lowering refused it, at an IR position with no source line.
//!
//! The programs are translated from their source. For the lowering, the
//! module is the one an emitter that does not check the call path would
//! build: `h` is translated as an ordinary function (the modifier removed
//! from its header) and published as explicit in the tables handed to the
//! lowering. A cycle of calls (a function that calls itself, two that call
//! each other) terminates; a clean function a holder calls stays out of the
//! closure; an explicit function that calls a callee of scalars alone lowers.

use azro_codegen::release_plan;
use azro_ir::verify::verify_module;
use azro_ir::{Function, Module as IrModule, Op};
use azro_verify_pipeline::TranslatedModule;

const MEM_MANAGED: &str = "E-MEM-MANAGED";

/// The callee creates a list and returns a scalar.
const DIRECT: &str = concat!(
    "fn alloc(n: int) -> int:\n    let xs = [n]\n    return len(xs)\n\n",
    "fn h() mem explicit -> int:\n    return alloc(3)\n",
);

/// The managed object is two levels down: `h` calls `mid`, which calls
/// `alloc`.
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

/// The callee builds a string: the concatenation is a `dyn.binop`, a form
/// of the managed heap (VERIFY-54, condition 2).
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
/// calls `alloc` in the then arm of its own `if` (at `@mid/b1/0`), and `h`
/// calls `mid` (VERIFY-63, R3). The closure reads every block of every
/// function; the lowering refuses the call of `h` at `@h/entry/1`.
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

/// Two functions that call each other, of scalars alone: the cycle adds
/// nothing to the set of the callees that touch a managed object.
const MUTUAL_SCALARS: &str = concat!(
    "fn even(n: int) -> int:\n    if n == 0:\n        return 1\n",
    "    return odd(n - 1)\n\n",
    "fn odd(n: int) -> int:\n    if n == 0:\n        return 0\n",
    "    return even(n - 1)\n\n",
    "fn h() mem explicit -> int:\n    return even(3)\n",
);

/// A holder `m` (it creates a list) that calls a clean recursion `sum`,
/// which the explicit function calls too (VERIFY-54, condition 1): the
/// closure grows from the holders to their callers, never from a caller to
/// its callee, so `sum` stays out of it.
const HOLDER_CALLS_SUM: &str = concat!(
    "fn sum(n: int) -> int:\n    if n == 0:\n        return 0\n",
    "    return n + sum(n - 1)\n\n",
    "fn m(n: int) -> int:\n    let xs = [n]\n    return sum(n) + len(xs)\n\n",
    "fn h() mem explicit -> int:\n    return sum(3)\n",
);

/// The programs refused, with the callee of `h` each one names and the
/// position of its call in `h`: the label of the block that holds it and its
/// index in that block, as the lowering writes the position of an
/// instruction (`@h/b1/0` for the shape outside the entry block).
const REFUSED: [(&str, &str, &str, &str); 7] = [
    ("direct", DIRECT, "alloc", "entry/1"),
    ("two levels", TWO_LEVELS, "mid", "entry/1"),
    ("recursive", RECURSIVE, "down", "entry/1"),
    ("mutual", MUTUAL, "even", "entry/1"),
    ("string building", STRING_BUILDING, "build", "entry/1"),
    (
        "outside the entry block",
        OUTSIDE_THE_ENTRY,
        "alloc",
        "b1/0",
    ),
    (
        "callee outside its entry block",
        CALLEE_OUTSIDE_ITS_ENTRY,
        "mid",
        "entry/1",
    ),
];

/// The programs admitted.
const ADMITTED: [(&str, &str); 4] = [
    ("scalars", SCALARS),
    ("recursive scalars", RECURSIVE_SCALARS),
    ("mutual scalars", MUTUAL_SCALARS),
    ("holder calls a clean recursion", HOLDER_CALLS_SUM),
];

/// The diagnostics of the translation of `source`.
fn diagnostics(source: &str) -> Vec<azro_verify_pipeline::TranslationDiagnostic> {
    azro_verify_pipeline::translate_module(
        &azro_parser::parse(source).expect("the source parses"),
        "program",
        source,
    )
    .expect_err("the translation refuses the file")
}

/// Translates `source` as the native entry does: its Typed IR and the
/// publication of each `mem explicit` function.
fn translated(source: &str) -> TranslatedModule {
    azro_verify_pipeline::translate_module_with_ownership(
        &azro_parser::parse(source).expect("the source parses"),
        "program",
        source,
    )
    .unwrap_or_else(|error| panic!("the translation refuses the program: {error:?}"))
}

/// The module of `source` as an emitter that does not check the call path
/// would build it: `h` is translated as an ordinary function, the bodies of
/// every function being the same.
fn unchecked(source: &str) -> TranslatedModule {
    let automatic = source.replacen(" mem explicit -> int:", " -> int:", 1);
    assert_ne!(automatic, source, "the header of `h` carries the modifier");
    translated(&automatic)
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

/// The function `name` of `module`.
fn function<'a>(module: &'a IrModule, name: &str) -> &'a Function {
    module
        .functions
        .iter()
        .find(|function| function.name.as_str() == name)
        .unwrap_or_else(|| panic!("no function `{name}`"))
}

/// The calls of `function`, in the order of its blocks: the label of the
/// block of each instruction `call @callee`, its index in that block and the
/// name of its callee (VERIFY-59, condition 1: a call stands in the entry
/// block or in a block of a branch of the function).
fn calls(function: &Function) -> Vec<(&str, usize, &str)> {
    function
        .blocks
        .iter()
        .flat_map(|block| {
            block
                .instrs
                .iter()
                .enumerate()
                .filter_map(move |(index, instruction)| match &instruction.op {
                    Op::Call { callee, .. } => Some((block.label.as_str(), index, callee.as_str())),
                    _ => None,
                })
        })
        .collect()
}

/// Whether `function` holds an instruction that `text` names, as the
/// printer of the IR writes it.
fn holds(function: &Function, text: &str) -> bool {
    function
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .any(|instruction| azro_ir::printer::print_instruction(instruction).contains(text))
}

/// Whether a function of `module` holds a managed instruction: a list form
/// or the concatenation.
fn holds_managed(module: &IrModule) -> bool {
    module
        .functions
        .iter()
        .any(|function| holds(function, "list.") || holds(function, "dyn.binop"))
}

/// Without LLVM: the translation refuses each refused program at the call,
/// with one diagnostic that names the callee, the function and the rule, at
/// the line and the column of the call; the module an emitter without the
/// check would build passes the verifier and holds the managed form in a
/// callee and the call in `h`. Each admitted program translates, the frame
/// of `h` holds no list form, the Typed IR passes the verifier and the plan
/// of `h` places no release.
#[test]
fn the_translation_refuses_the_call_at_its_line_and_admits_the_controls() {
    for (name, source, callee, position) in REFUSED {
        let diagnostics = diagnostics(source);
        assert_eq!(diagnostics.len(), 1, "{name}: {diagnostics:?}");
        let diagnostic = &diagnostics[0];
        assert_eq!(diagnostic.function, "h", "{name}: {diagnostic:?}");
        for part in [MEM_MANAGED, &format!("a call of `{callee}`"), "`h`"] {
            assert!(
                diagnostic.message.contains(part),
                "{name}: the refusal does not name {part:?}: {diagnostic:?}"
            );
        }
        assert_eq!(
            (diagnostic.line, diagnostic.column),
            call_position(source, callee),
            "{name}: the position of the call: {diagnostic:?}"
        );
        let module = unchecked(source);
        let h = function(&module.module, "h");
        if name == "callee outside its entry block" {
            // The premise of the shape: the managed call of `mid` stands in
            // a block other than the entry block of `mid`.
            assert_eq!(
                calls(function(&module.module, "mid")),
                [("b1", 0, "alloc")],
                "{name}: the position of the call in `mid`"
            );
        }
        let calls = calls(h);
        assert_eq!(calls.len(), 1, "{name}: one call in `h`: {calls:?}");
        assert_eq!(calls[0].2, callee, "{name}: the callee of the call");
        assert_eq!(
            format!("{}/{}", calls[0].0, calls[0].1),
            position,
            "{name}: the position of the call in `h`"
        );
        assert!(
            holds_managed(&module.module),
            "{name}: a callee touches a managed object"
        );
        if name == "string building" {
            assert!(
                holds(function(&module.module, callee), "dyn.binop"),
                "{name}: the callee concatenates"
            );
        } else {
            assert!(
                module
                    .module
                    .functions
                    .iter()
                    .any(|function| holds(function, "list.new")),
                "{name}: a callee creates a list"
            );
        }
        verify_module(&module.module)
            .unwrap_or_else(|report| panic!("{name}: the verifier refuses: {report}"));
    }
    for (name, source) in ADMITTED {
        let module = translated(source);
        let h = function(&module.module, "h");
        assert!(
            module.explicit.contains_key("h"),
            "{name}: `h` is published"
        );
        assert!(
            !holds(h, "list."),
            "{name}: the frame of `h` holds no list form"
        );
        verify_module(&module.module)
            .unwrap_or_else(|report| panic!("{name}: the verifier refuses: {report}"));
        let plan = release_plan::plan(h, &module.explicit["h"])
            .unwrap_or_else(|error| panic!("{name}: no plan: {error}"));
        assert!(plan.is_empty(), "{name}: the plan places no release");
    }
}

/// Under LLVM 23.1: the lowering refuses the call and admits the controls,
/// and the two definitions agree on every shape.
#[cfg(feature = "llvm23-1")]
mod under_llvm {
    use std::collections::BTreeMap;

    use super::*;
    use azro_codegen::LoweringError;
    use azro_codegen::lower::lower_module_with_releases;
    use azro_ownership::{Analysis, Position};
    use azro_verify_pipeline::{ExplicitFunction, IrPoint};
    use inkwell::context::Context;

    /// The tables that publish `function` and nothing else, as the analysis
    /// publishes a body that declares no owner: no site, no cleanup and no
    /// flag. The guard of the lowering reads the presence of the publication
    /// alone.
    fn tables(function: &Function) -> BTreeMap<String, ExplicitFunction> {
        BTreeMap::from([(
            function.name.as_str().to_owned(),
            ExplicitFunction {
                name: function.name.as_str().to_owned(),
                analysis: Analysis::default(),
                statements: Vec::new(),
                end: IrPoint {
                    block: "entry".to_owned(),
                    index: function.blocks[0].instrs.len(),
                },
                end_position: Position::new(3, 1),
                owners: Vec::new(),
            },
        )])
    }

    /// The verdict of the lowering on the module of `source` built without
    /// the check of the call path, `h` published as explicit: `Ok` when it
    /// admits the module, `Err` with the refusal.
    fn lowered(source: &str) -> Result<(), LoweringError> {
        let module = unchecked(source);
        let h = function(&module.module, "h");
        let context = Context::create();
        lower_module_with_releases(&context, &module.module, &tables(h)).map(|_| ())
    }

    /// The refusal of the call of `callee` inside `h`, published as explicit:
    /// `Ok` when the lowering refuses it as expected, `Err` with the reason
    /// it does not, so that every program is checked before the verdict.
    fn checked_refusal(
        name: &str,
        source: &str,
        callee: &str,
        position: &str,
    ) -> Result<(), String> {
        let module = unchecked(source);
        let h = function(&module.module, "h");
        let calls = calls(h);
        let [(block, index, _)] = calls[..] else {
            return Err(format!("the calls of `h` are {calls:?}, not one"));
        };
        if format!("{block}/{index}") != position {
            return Err(format!(
                "the call stands at `@h/{block}/{index}`, not at `@h/{position}`"
            ));
        }
        let error = match lowered(source) {
            Err(error) => error,
            Ok(()) => return Err("the lowering admits the call".to_owned()),
        };
        let LoweringError::Unsupported {
            position,
            instruction,
            reason,
        } = &error
        else {
            return Err(format!("not an unsupported instruction: {error:?}"));
        };
        let expected = format!("@h/{block}/{index}");
        if position != &expected {
            return Err(format!("the position is {position:?}, not {expected:?}"));
        }
        if !(instruction.contains(callee) && instruction.contains('h')) {
            return Err(format!(
                "the instruction {instruction:?} names neither `{callee}` nor the function"
            ));
        }
        for part in ["published as `mem explicit`", "a call of a function"] {
            if !reason.contains(part) {
                return Err(format!("the reason {reason:?} does not contain {part:?}"));
            }
        }
        let _ = name;
        Ok(())
    }

    /// A call inside a `mem explicit` function whose callee creates or
    /// reads a managed object — directly, two levels down, through a cycle
    /// of calls, or through a concatenation — is refused by the lowering: an
    /// unsupported instruction at the call, whose text names the callee and
    /// the function and whose reason names the rule and the call.
    #[test]
    fn a_call_of_a_callee_that_touches_a_managed_object_inside_a_mem_explicit_function_is_refused()
    {
        let failures: Vec<String> = REFUSED
            .iter()
            .filter_map(|(name, source, callee, position)| {
                checked_refusal(name, source, callee, position)
                    .err()
                    .map(|why| format!("{name}: {why}"))
            })
            .collect();
        assert!(
            failures.is_empty(),
            "{} of {} programs are not refused as expected:\n{}",
            failures.len(),
            REFUSED.len(),
            failures.join("\n")
        );
    }

    /// The refusal is that of the managed callees alone: an explicit
    /// function that calls a callee of scalars alone lowers with its
    /// publication, through a recursion, a cycle of calls, and beside a
    /// holder that calls the same clean callee.
    #[test]
    fn an_explicit_function_calling_a_callee_of_scalars_alone_lowers() {
        for (name, source) in ADMITTED {
            let module = translated(source);
            let context = Context::create();
            lower_module_with_releases(&context, &module.module, &module.explicit)
                .unwrap_or_else(|error| panic!("{name}: the program lowers: {error}"));
        }
    }

    /// The two definitions agree: on every shape, the translation refuses
    /// the file exactly when the lowering refuses the module, and admits it
    /// exactly when the lowering admits it.
    #[test]
    fn the_translation_and_the_lowering_refuse_and_admit_the_same_shapes() {
        let mut disagreements = Vec::new();
        for (name, source, callee, position) in REFUSED {
            if diagnostics(source).is_empty() {
                disagreements.push(format!("{name}: the translation admits the file"));
            }
            if let Err(error) = checked_refusal(name, source, callee, position) {
                disagreements.push(format!("{name}: {error}"));
            }
        }
        for (name, source) in ADMITTED {
            if let Ok(module) = azro_verify_pipeline::translate_module_with_ownership(
                &azro_parser::parse(source).expect("the source parses"),
                "program",
                source,
            ) {
                let context = Context::create();
                if let Err(error) =
                    lower_module_with_releases(&context, &module.module, &module.explicit)
                {
                    disagreements.push(format!("{name}: the lowering refuses: {error:?}"));
                }
            } else {
                disagreements.push(format!("{name}: the translation refuses the file"));
            }
            if let Err(error) = lowered(source) {
                disagreements.push(format!("{name}: the lowering refuses the unchecked module"));
                let _ = error;
            }
        }
        assert!(
            disagreements.is_empty(),
            "the two definitions disagree:\n{}",
            disagreements.join("\n")
        );
    }
}
