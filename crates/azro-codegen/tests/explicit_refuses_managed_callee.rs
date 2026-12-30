//! The lowering refuses, inside a function published as `mem explicit`, a
//! call of a function that creates or reads a managed object — directly (a
//! `list.new`, a `dyn.binop`, a call whose result is a box) or through its
//! own callees (AZ-0145; VERIFY-52, condition 1; the decision (302) of the
//! Director: the call path of an explicit program does no work of the
//! collector). Before, only the frame of the explicit function was checked:
//! `fn alloc(n: int) -> int: let xs = [n]; return len(xs)` called from an
//! explicit `h` was admitted, with `list.new` in `alloc` and the call in `h`.
//!
//! The programs are translated from their source: the translation admits
//! them, as it did before (it refuses the constructs of the function's own
//! frame alone), and the Typed IR passes the verifier and builds a plan.
//! With the `llvm23-1` feature, the lowering refuses the explicit function
//! at the call, naming the callee and the rule; a cycle of calls (a function
//! that calls itself, two that call each other) terminates; an explicit
//! function that calls a callee of scalars alone lowers.

use azro_codegen::release_plan;
use azro_ir::verify::verify_module;
use azro_ir::{Function, Module as IrModule, Op};
use azro_verify_pipeline::TranslatedModule;

/// The program of VERIFY-52 (probe P2): the callee creates a list and
/// returns a scalar.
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

/// The admitted control: an explicit function calling a callee of scalars
/// alone.
const SCALARS: &str = concat!(
    "fn scalars(n: int) -> int:\n    return n + 1\n\n",
    "fn h() mem explicit -> int:\n    return scalars(3)\n",
);

/// The programs the lowering refuses, with the callee of `h` each one names.
const REFUSED: [(&str, &str); 4] = [
    ("direct", DIRECT),
    ("two levels", TWO_LEVELS),
    ("recursive", RECURSIVE),
    ("mutual", MUTUAL),
];

/// The programs the lowering admits.
const ADMITTED: [(&str, &str); 3] = [
    ("scalars", SCALARS),
    ("recursive scalars", RECURSIVE_SCALARS),
    ("mutual scalars", MUTUAL_SCALARS),
];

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

/// The function `name` of `module`.
fn function<'a>(module: &'a IrModule, name: &str) -> &'a Function {
    module
        .functions
        .iter()
        .find(|function| function.name.as_str() == name)
        .unwrap_or_else(|| panic!("no function `{name}`"))
}

/// The calls of `function`: the index of each instruction `call @callee` in
/// the entry block, with the name of its callee.
fn calls(function: &Function) -> Vec<(usize, &str)> {
    function.blocks[0]
        .instrs
        .iter()
        .enumerate()
        .filter_map(|(index, instruction)| match &instruction.op {
            Op::Call { callee, .. } => Some((index, callee.as_str())),
            _ => None,
        })
        .collect()
}

/// Whether `function` holds an instruction `op` that `text` names, as the
/// printer of the IR writes it.
fn holds(function: &Function, text: &str) -> bool {
    function
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .any(|instruction| azro_ir::printer::print_instruction(instruction).contains(text))
}

/// The fixtures are well formed without LLVM: the translation admits each
/// program (the frame of `h` holds no managed instruction), the Typed IR
/// passes the verifier, and the plan of `h` places no release. Each refused
/// program holds `list.new` in a callee and the call in `h`; each admitted
/// program holds no list form at all.
#[test]
fn the_programs_translate_and_the_call_stands_in_the_explicit_function() {
    for (name, source) in REFUSED {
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
        assert!(
            module
                .module
                .functions
                .iter()
                .any(|function| holds(function, "list.new")),
            "{name}: a callee creates a list"
        );
        let calls = calls(h);
        assert_eq!(calls.len(), 1, "{name}: one call in `h`: {calls:?}");
        assert_ne!(calls[0].1, "h", "{name}: `h` calls a callee");
    }
    for (name, source) in ADMITTED {
        let module = translated(source);
        assert!(
            !module
                .module
                .functions
                .iter()
                .any(|function| holds(function, "list.")),
            "{name}: no list form in the program"
        );
    }
    for (name, source) in REFUSED.iter().chain(ADMITTED.iter()) {
        let module = translated(source);
        verify_module(&module.module)
            .unwrap_or_else(|report| panic!("{name}: the verifier refuses: {report}"));
        let h = function(&module.module, "h");
        let plan = release_plan::plan(h, &module.explicit["h"])
            .unwrap_or_else(|error| panic!("{name}: no plan: {error}"));
        assert!(plan.is_empty(), "{name}: the plan places no release");
    }
}

/// Under LLVM 23.1: the lowering refuses the call and admits the controls.
#[cfg(feature = "llvm23-1")]
mod under_llvm {
    use std::collections::BTreeMap;

    use super::*;
    use azro_codegen::LoweringError;
    use azro_codegen::lower::lower_module_with_releases;
    use azro_verify_pipeline::ExplicitFunction;
    use inkwell::context::Context;

    /// The refusal of the call of `callee` inside `h`, published as explicit:
    /// `Ok` when the lowering refuses it as expected, `Err` with the reason
    /// it does not, so that every program is checked before the verdict.
    fn checked_refusal(source: &str) -> Result<(), String> {
        let module = translated(source);
        let h = function(&module.module, "h");
        let (index, callee) = calls(h)[0];
        let tables: BTreeMap<String, ExplicitFunction> = module.explicit;
        let context = Context::create();
        let error = match lower_module_with_releases(&context, &module.module, &tables) {
            Err(error) => error,
            Ok(lowered) => {
                let text = lowered.print_to_string();
                let text = text.to_string_lossy();
                let services: Vec<&str> = text
                    .lines()
                    .filter(|line| line.contains("call ") && line.contains("@azro_"))
                    .collect();
                return Err(format!(
                    "the lowering admits the call of `{callee}`, which creates or reads a managed \
                     object, inside a function published as `mem explicit`: {services:?}"
                ));
            }
        };
        let LoweringError::Unsupported {
            position,
            instruction,
            reason,
        } = &error
        else {
            return Err(format!("not an unsupported instruction: {error:?}"));
        };
        let expected = format!("@h/entry/{index}");
        if position != &expected {
            return Err(format!("the position is {position:?}, not {expected:?}"));
        }
        if !(instruction.contains(callee) && instruction.contains('h')) {
            return Err(format!(
                "the instruction {instruction:?} names neither `{callee}` nor the function"
            ));
        }
        if !reason.contains("published as `mem explicit`") {
            return Err(format!("the reason {reason:?} does not name the rule"));
        }
        Ok(())
    }

    /// A call inside a `mem explicit` function whose callee creates a
    /// managed object — directly, two levels down, or through a cycle of
    /// calls — is refused: an unsupported instruction at the call, whose text
    /// names the callee and the function and whose reason names the rule.
    #[test]
    fn a_call_of_a_callee_that_touches_a_managed_object_inside_a_mem_explicit_function_is_refused()
    {
        let failures: Vec<String> = REFUSED
            .iter()
            .filter_map(|(name, source)| {
                checked_refusal(source)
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

    /// The refusal is that of the managed callees alone: an explicit function
    /// that calls a callee of scalars alone lowers with its publication,
    /// through a recursion and a cycle of calls too.
    #[test]
    fn an_explicit_function_calling_a_callee_of_scalars_alone_lowers() {
        for (name, source) in ADMITTED {
            let module = translated(source);
            let context = Context::create();
            lower_module_with_releases(&context, &module.module, &module.explicit)
                .unwrap_or_else(|error| panic!("{name}: the program lowers: {error}"));
        }
    }
}
