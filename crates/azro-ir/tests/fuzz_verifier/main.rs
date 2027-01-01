//! The fuzz target of the Typed IR verifier (card AZ-0163).
//!
//! # What the target establishes
//!
//! For every module [`generate::module`] draws from a seeded stream:
//!
//! * [`verify_module`] returns `Ok` or `Err` and never panics;
//! * a module it accepts violates no invariant of the model
//!   ([`model::check`]): a result type that disagrees with its op, a use
//!   before its definition, a block without a terminator, a value of the
//!   explicit domain that crosses a function boundary, a collection form
//!   over a box of another kind, and every other rule of section 7 the model
//!   restates.
//!
//! What it does not establish: that the verifier refuses every ill-formed
//! module (a refusal the model agrees with is counted, not required), the
//! soundness of the string analysis it consults, and anything beyond the
//! modules the generator draws and the cases a run executed.
//!
//! # Layout
//!
//! [`rng`] is the seeded stream. [`generate`] draws a module from it: its
//! plan and its slots in the entry file, one function in `generate::function`,
//! the instruction families in `generate::families` and the terminators in
//! `generate::terminators`. [`mutate`] breaks one rule of a module that
//! follows every rule. [`model`] is the oracle: its tables in
//! `model::tables`, the model of one function in `model::function` and its
//! structural rules in `model::structure`.
//!
//! # Running
//!
//! ```text
//! cargo test -p azro-ir --test fuzz_verifier
//! ```
//!
//! runs the small run: 2,000 modules of seed 1, in debug and in release, on
//! every push. The run of the record is ignored by default and reads its
//! count from the environment:
//!
//! ```text
//! AZRO_FUZZ_SEED=1 AZRO_FUZZ_CASES=100000 cargo test --release -p azro-ir --test fuzz_verifier -- --ignored --nocapture
//! ```
//!
//! `AZRO_FUZZ_SEED` is the seed of the stream (1 by default), `AZRO_FUZZ_CASES`
//! the number of modules (the default of the test), and `AZRO_FUZZ_CASE` the
//! index of the one case to replay: the stream is drawn again from the seed
//! and the case of that index is checked alone. A failure prints the seed, the
//! case, the module in its textual form and the recipe of its replay.

mod generate;
mod model;
mod mutate;
mod rng;

use std::cell::Cell;
use std::collections::BTreeMap;
use std::panic::{AssertUnwindSafe, catch_unwind};

use azro_ir::Module;
use azro_ir::printer::print_module;
use azro_ir::verify::verify_module;
use generate::Generated;
use rng::Rng;

/// The cases of the small run.
const SMALL_RUN: u64 = 2_000;
/// The cases of the run of the record.
const RECORD_RUN: u64 = 100_000;
/// The stack of the compiler's main thread, where the verifier runs.
const STACK: usize = 8 * 1024 * 1024;

/// One run: the seed of the stream, the cases drawn, and the first one
/// checked (the cases before it are drawn and skipped).
struct Config {
    seed: u64,
    cases: u64,
    first: u64,
}

impl Config {
    /// The configuration of the environment: `AZRO_FUZZ_SEED`, `AZRO_FUZZ_CASES`
    /// (else `default_cases`) and `AZRO_FUZZ_CASE`.
    fn from_env(default_cases: u64) -> Self {
        let seed = environment("AZRO_FUZZ_SEED", 1);
        let first = environment("AZRO_FUZZ_CASE", 0);
        let cases = environment("AZRO_FUZZ_CASES", default_cases).max(first + 1);
        Self { seed, cases, first }
    }
}

fn environment(name: &str, default: u64) -> u64 {
    std::env::var(name)
        .ok()
        .and_then(|value| value.trim().parse().ok())
        .unwrap_or(default)
}

thread_local! {
    /// The case being checked, for the panic hook.
    static CASE: Cell<(u64, u64)> = const { Cell::new((0, 0)) };
}

/// The module in its textual form, or its debug form when the printer
/// itself fails on it.
fn text_of(module: &Module) -> String {
    catch_unwind(AssertUnwindSafe(|| print_module(module)))
        .unwrap_or_else(|_| format!("{module:#?}"))
}

/// The message of a panic payload.
fn payload_text(payload: &(dyn std::any::Any + Send)) -> String {
    payload.downcast_ref::<&str>().map_or_else(
        || {
            payload
                .downcast_ref::<String>()
                .cloned()
                .unwrap_or_else(|| "a payload of another type".to_owned())
        },
        |message| (*message).to_owned(),
    )
}

/// The outcome of one case.
enum Outcome {
    Accepted,
    Refused(&'static str),
}

/// Checks one module: the verifier never panics, and a module it accepts
/// passes the model. `Ok` carries the rule that refused it, if one did.
fn check(module: &Module) -> Result<Outcome, String> {
    match catch_unwind(AssertUnwindSafe(|| verify_module(module))) {
        Err(payload) => Err(format!(
            "the verifier panics: {}",
            payload_text(payload.as_ref())
        )),
        Ok(Err(error)) => Ok(Outcome::Refused(error.id)),
        Ok(Ok(())) => match model::check(module) {
            Ok(()) => Ok(Outcome::Accepted),
            Err(violation) => Err(format!(
                "the verifier accepts a module the model refuses: {violation}"
            )),
        },
    }
}

/// Runs the stream of `config` and panics on the first case that fails.
fn run(config: Config) {
    std::panic::set_hook(Box::new(|info| {
        let (seed, case) = CASE.get();
        eprintln!("fuzz_verifier: seed {seed}, case {case}");
        eprintln!("{info}");
    }));
    let worker = std::thread::Builder::new()
        .stack_size(STACK)
        .spawn(move || {
            let mut rng = Rng::new(config.seed);
            let mut accepted = 0u64;
            let mut refused: BTreeMap<&'static str, u64> = BTreeMap::new();
            // The mutated modules: refused by a rule that was broken,
            // refused by another rule, or accepted.
            let (mut by_broken, mut by_other, mut accepted_mutated) = (0u64, 0u64, 0u64);
            let strict = std::env::var_os("AZRO_FUZZ_STRICT").is_some();
            for case in 0..config.cases {
                let Generated {
                    module,
                    noise,
                    broken,
                } = generate::module(&mut rng);
                if case < config.first {
                    continue;
                }
                CASE.with(|cell| cell.set((config.seed, case)));
                if strict && broken.is_empty() && noise == 0.0 && let Err(error) = verify_module(&module) {
                    // A module of noise 0 follows every rule the generator
                    // knows: its refusal is a generator error, or a model
                    // error, or a refusal the model does not agree with.
                    let model = model::check(&module).err().map_or_else(|| "the model accepts it".to_owned(), |v| v.to_string());
                    panic!(
                        "seed {}, case {}: the verifier refuses a module of noise 0: {error}\n{model}\n{}",
                        config.seed,
                        case,
                        text_of(&module)
                    );
                }
                let outcome = match check(&module) {
                    Ok(outcome) => outcome,
                    Err(message) => panic!(
                        "seed {}, case {}: {message}\n{}\
                         replay: AZRO_FUZZ_SEED={} AZRO_FUZZ_CASE={case} cargo test -p azro-ir --test fuzz_verifier",
                        config.seed,
                        case,
                        text_of(&module),
                        config.seed
                    ),
                };
                if strict && !broken.is_empty() && let Outcome::Accepted = outcome {
                    // A mutation the verifier and the model both accept:
                    // ineffective, or a rule neither one applies.
                    accepted_mutated += 1;
                    if accepted_mutated <= 6 {
                        eprintln!(
                            "fuzz_verifier: seed {}, case {}: accepted after breaking {broken:?}\n{}",
                            config.seed,
                            case,
                            text_of(&module)
                        );
                    }
                }
                if !broken.is_empty() {
                    match &outcome {
                        Outcome::Refused(rule) if broken.contains(rule) => by_broken += 1,
                        Outcome::Refused(_) => by_other += 1,
                        Outcome::Accepted => accepted_mutated += 1,
                    }
                }
                match outcome {
                    Outcome::Refused(rule) => *refused.entry(rule).or_default() += 1,
                    Outcome::Accepted => accepted += 1,
                }
            }
            let rules: Vec<String> = refused
                .iter()
                .map(|(rule, count)| format!("{rule} {count}"))
                .collect();
            eprintln!(
                "fuzz_verifier: seed {}, cases {}, accepted {}, refused: {}; mutated: by the \
                 broken rule {by_broken}, by another rule {by_other}, accepted {accepted_mutated}",
                config.seed,
                config.cases - config.first,
                accepted,
                rules.join(", ")
            );
        })
        .expect("the thread of the fuzz target starts");
    if let Err(payload) = worker.join() {
        std::panic::resume_unwind(payload);
    }
}

/// The small run, on every push: 2,000 modules of seed 1.
#[test]
fn small_run() {
    run(Config::from_env(SMALL_RUN));
}

/// The run of the record, ignored by default: 100,000 modules, or the count
/// of `AZRO_FUZZ_CASES`.
#[test]
#[ignore = "the run of the record: AZRO_FUZZ_CASES=100000 cargo test --release -p azro-ir --test fuzz_verifier -- --ignored --nocapture"]
fn record_run() {
    run(Config::from_env(RECORD_RUN));
}

/// The same seed gives the same modules: a run is reproduced by its seed.
#[test]
fn the_generator_is_deterministic() {
    let first: Vec<String> = {
        let mut rng = Rng::new(7);
        (0..300)
            .map(|_| text_of(&generate::module(&mut rng).module))
            .collect()
    };
    let mut rng = Rng::new(7);
    for text in first {
        assert_eq!(text_of(&generate::module(&mut rng).module), text);
    }
}

/// Different seeds give different modules.
#[test]
fn the_generator_follows_its_seed() {
    let mut a = Rng::new(1);
    let mut b = Rng::new(2);
    let same = (0..300)
        .filter(|_| {
            text_of(&generate::module(&mut a).module) == text_of(&generate::module(&mut b).module)
        })
        .count();
    assert_eq!(same, 0, "two seeds drew {same} equal modules");
}

/// The stream reaches every operation: over enough modules of seed 1, each
/// opname of the IR is emitted at least once.
#[test]
fn the_generator_emits_every_operation() {
    let mut seen: std::collections::BTreeSet<String> = std::collections::BTreeSet::new();
    let mut rng = Rng::new(1);
    for _ in 0..4_000 {
        let text = text_of(&generate::module(&mut rng).module);
        for line in text.lines() {
            // `  [%r = ] opname ...`
            let words: Vec<&str> = line.split_whitespace().collect();
            let op = match words.first() {
                Some(word) if word.starts_with('%') => words.get(2).copied(),
                Some(word) => Some(*word),
                None => None,
            };
            if let Some(op) = op {
                seen.insert(op.to_owned());
            }
        }
    }
    for op in [
        "const.int",
        "const.float",
        "const.bool",
        "const.str",
        "const.none",
        "box",
        "unbox",
        "kind.test",
        "store.box",
        "load.global",
        "load.local",
        "truthy",
        "dyn.truthy",
        "ineg",
        "bnot",
        "i2f",
        "b2i",
        "fneg",
        "fsqrt",
        "iadd",
        "isub",
        "imul",
        "band",
        "bor",
        "bxor",
        "ishl",
        "ishr",
        "itrue_div",
        "ifloor_div",
        "imod",
        "ipow",
        "beq",
        "bne",
        "fadd",
        "fsub",
        "fmul",
        "fpow",
        "fdiv",
        "ffloor_div",
        "fmod",
        "ieq",
        "ine",
        "ilt",
        "ile",
        "igt",
        "ige",
        "feq",
        "fne",
        "flt",
        "fle",
        "fgt",
        "fge",
        "seq",
        "sne",
        "slt",
        "sle",
        "sgt",
        "sge",
        "call",
        "dyn.call",
        "print",
        "dyn.binop",
        "dyn.unop",
        "mem.block.alloc",
        "mem.block.borrow",
        "mem.block.read",
        "mem.block.release",
        "list.new",
        "tuple.new",
        "list.len",
        "list.get",
        "list.set",
        "list.append",
        "dict.new",
        "dict.len",
        "dict.get",
        "dict.set",
        "dict.has",
        "fn.ref",
        "fn.closure",
        "closure.get",
        "list.map",
        "list.filter",
        "class.new",
        "instance.new",
        "instance.get",
        "instance.set",
        "instance.call",
        "err.take",
        "err.code",
        "jump",
        "br",
        "ret",
        "ret_err",
        "raise",
        "raise.type",
        "raise.undefined",
        "raise.err",
        "raise.value",
    ] {
        assert!(seen.contains(op), "the stream of seed 1 never emits {op}");
    }
}

/// The unit `a` with the declaration of `f` in the unit `b` (AZ-0303) and
/// its module body, which calls it; with `reference`, a `fn.ref` of the
/// declaration stands before the call.
fn unit_with_a_declaration(reference: bool) -> Module {
    use azro_ir::{
        Block, FnName, Function, Instruction, Label, Op, Param, SourceLoc, Terminator, Type,
        ValueId,
    };
    let at = SourceLoc::new(1, 1);
    let callee = FnName::from("azro_fn_1_b_1_f");
    let declaration = Function {
        name: callee.clone(),
        params: vec![Param {
            name: ValueId::from("a"),
            ty: Type::Int,
        }],
        result: Type::Int,
        loc: None,
        slots: Vec::new(),
        blocks: Vec::new(),
    };
    let mut instrs = vec![Instruction {
        result: Some(ValueId::from("x")),
        ty: None,
        op: Op::ConstInt(2),
        loc: at,
    }];
    if reference {
        instrs.push(Instruction {
            result: Some(ValueId::from("h")),
            ty: None,
            op: Op::FnRef {
                callee: callee.clone(),
            },
            loc: at,
        });
    }
    instrs.push(Instruction {
        result: Some(ValueId::from("r")),
        ty: Some(Type::Int),
        op: Op::Call {
            callee,
            args: vec![ValueId::from("x")],
            catch: None,
        },
        loc: at,
    });
    let body = Function {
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
                    loc: at,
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
        name: "a".to_owned(),
        slots: Vec::new(),
        classes: Vec::new(),
        functions: vec![declaration, body],
    }
}

/// A declaration and its call: the verifier and the model both accept a
/// module of one declaration and the call of it (V17 states what R6 no
/// longer does), and both refuse a `fn.ref` of it under V17.
#[test]
fn a_declaration_and_its_call_agree_in_the_verifier_and_the_model() {
    let module = unit_with_a_declaration(false);
    verify_module(&module).expect("the verifier accepts a declaration and its call");
    model::check(&module).expect("the model accepts a declaration and its call");
    let module = unit_with_a_declaration(true);
    assert_eq!(
        verify_module(&module)
            .expect_err("the verifier refuses the fn.ref")
            .id,
        "V17"
    );
    assert_eq!(
        model::check(&module)
            .expect_err("the model refuses the fn.ref")
            .rule,
        "V17"
    );
}

/// Whether the module holds a `call` of a function a `fn.closure` names
/// that takes an argument.
fn holds_a_call_of_a_closure_target(module: &Module) -> bool {
    use azro_ir::Op;
    let targets: Vec<&str> = module
        .functions
        .iter()
        .flat_map(|function| &function.blocks)
        .flat_map(|block| &block.instrs)
        .filter_map(|instr| match &instr.op {
            Op::FnClosure { callee, .. } => Some(callee.as_str()),
            _ => None,
        })
        .collect();
    module
        .functions
        .iter()
        .flat_map(|function| &function.blocks)
        .flat_map(|block| &block.instrs)
        .any(|instr| {
            matches!(
                &instr.op,
                Op::Call { callee, args, .. } if !args.is_empty() && targets.contains(&callee.as_str())
            )
        })
}

/// AZ-0316: the first argument of a `call` of a function a `fn.closure`
/// names is a closure of that callee built in the calling function. In the
/// wrong module `@h` builds `%t0 = fn.closure @h, []` of itself and `@f`
/// hands `@h` the function value `%t0 = fn.ref @g`: the verifier and the
/// model both refuse the call under V15, and both accept the mirror where
/// `@f` builds the closure of `@h`.
#[test]
fn a_call_given_a_foreign_name_agrees_in_the_verifier_and_the_model() {
    use azro_ir::{
        Block, FnName, Function, Instruction, Label, Op, Param, SourceLoc, Terminator, Type,
        ValueId,
    };
    fn v(name: &str) -> ValueId {
        ValueId::from(name)
    }
    let ins = |result: &str, ty: Type, op: Op| Instruction {
        result: Some(v(result)),
        ty: Some(ty),
        op,
        loc: SourceLoc::new(1, 1),
    };
    // A function of one block that returns `value`; with `err`, the bare
    // `err` block its raising instruction needs (V6).
    let function =
        |name: &str, params: Vec<Param>, instrs: Vec<Instruction>, value: &str, err: bool| {
            let mut blocks = vec![Block {
                label: Label::from("entry"),
                params: Vec::new(),
                instrs,
                term: Terminator::Ret {
                    value: Some(v(value)),
                    loc: SourceLoc::new(1, 1),
                },
            }];
            if err {
                blocks.push(Block {
                    label: Label::from("err"),
                    params: Vec::new(),
                    instrs: Vec::new(),
                    term: Terminator::RetErr,
                });
            }
            Function {
                name: FnName::from(name),
                params,
                result: Type::Int,
                loc: None,
                slots: Vec::new(),
                blocks,
            }
        };
    let h = function(
        "h",
        vec![
            Param {
                name: v("env"),
                ty: Type::Function,
            },
            Param {
                name: v("x"),
                ty: Type::Int,
            },
        ],
        vec![ins(
            "t0",
            Type::Function,
            Op::FnClosure {
                callee: FnName::from("h"),
                captured: Vec::new(),
            },
        )],
        "x",
        true,
    );
    let g = function(
        "g",
        vec![Param {
            name: v("x"),
            ty: Type::Int,
        }],
        Vec::new(),
        "x",
        false,
    );
    let module_of = |environment: Instruction, name: &str| {
        let call = ins(
            "r",
            Type::Int,
            Op::Call {
                callee: FnName::from("h"),
                args: vec![v(name), v("k")],
                catch: None,
            },
        );
        let f = function(
            "f",
            vec![Param {
                name: v("k"),
                ty: Type::Int,
            }],
            vec![environment, call],
            "r",
            true,
        );
        Module {
            name: "closure_call".to_owned(),
            slots: Vec::new(),
            classes: Vec::new(),
            functions: vec![h.clone(), g.clone(), f],
        }
    };
    // `%<name> = fn.ref @g`: a function value.
    let fn_ref = |name: &str| {
        ins(
            name,
            Type::Function,
            Op::FnRef {
                callee: FnName::from("g"),
            },
        )
    };
    let closure = ins(
        "c",
        Type::Function,
        Op::FnClosure {
            callee: FnName::from("h"),
            captured: Vec::new(),
        },
    );
    for (module, first) in [
        (
            module_of(fn_ref("t0"), "t0"),
            "a function value under the name of a foreign closure",
        ),
        (
            module_of(fn_ref("t1"), "t1"),
            "a function value under a name of its own",
        ),
    ] {
        let error = verify_module(&module).expect_err("the verifier refuses the call");
        assert_eq!(error.id, "V15", "{first}: {error}");
        let violation = model::check(&module).expect_err("the model refuses the call");
        assert_eq!(violation.rule, "V15", "{first}: {violation}");
    }
    let module = module_of(closure, "c");
    verify_module(&module).expect("the verifier accepts the closure of the callee");
    model::check(&module).expect("the model accepts the closure of the callee");
}

/// AZ-0316: the mutation of the environment of a `call` of a function a
/// `fn.closure` names. Over the stream of seed 1, it is applied to every
/// module of noise 0 that no other mutation touched and that holds such a
/// call; the verifier and the model refuse each module it builds under V15,
/// and nothing else does.
#[test]
fn the_closure_call_mutation_is_refused_by_v15_by_the_verifier_and_the_model() {
    let mut rng = Rng::new(1);
    let (mut holders, mut applied) = (0, 0);
    for _ in 0..SMALL_RUN {
        let Generated {
            mut module,
            noise,
            broken,
        } = generate::module(&mut rng);
        if noise != 0.0 || !broken.is_empty() || !holds_a_call_of_a_closure_target(&module) {
            continue;
        }
        holders += 1;
        if !mutate::closure_call(&mut module, &mut rng) {
            continue;
        }
        applied += 1;
        let error = verify_module(&module).expect_err("the verifier refuses the call");
        assert_eq!(error.id, "V15", "{}", text_of(&module));
        let violation = model::check(&module).expect_err("the model refuses the call");
        assert_eq!(violation.rule, "V15", "{}", text_of(&module));
    }
    eprintln!(
        "fuzz_verifier: the mutation of the environment of a call of a closure target \
         applied to {applied} of the {holders} modules of noise 0 that hold such a call"
    );
    assert!(applied > 0, "the mutation applied to no module of seed 1");
}

/// The stream draws a declaration with the call of it: over the modules of
/// seed 1 some hold a function without blocks, and a module of noise 0 that
/// holds one holds a `call` of it under its name.
#[test]
fn the_stream_reaches_a_declaration() {
    let mut rng = Rng::new(1);
    let mut declarations = 0;
    for _ in 0..400 {
        let generated = generate::module(&mut rng);
        let Some(declaration) = generated
            .module
            .functions
            .iter()
            .find(|function| function.blocks.is_empty())
            .cloned()
        else {
            continue;
        };
        declarations += 1;
        if generated.noise == 0.0 {
            assert!(
                generated
                    .module
                    .functions
                    .iter()
                    .flat_map(|function| &function.blocks)
                    .flat_map(|block| &block.instrs)
                    .any(|instr| matches!(&instr.op, azro_ir::Op::Call { callee, .. } if *callee == declaration.name)),
                "a module of noise 0 holds the declaration {} and no call of it",
                declaration.name
            );
        }
    }
    assert!(
        declarations > 0,
        "the stream of seed 1 draws no declaration"
    );
}

/// The stream draws a closure and reaches its target: over the modules of
/// seed 1 some of noise 0 hold a `call` of a function a `fn.closure` names,
/// and the call takes the closure that names it as its first argument (V15);
/// the verifier and the model accept each of them.
#[test]
fn the_stream_calls_a_closure_target_with_its_closure() {
    use azro_ir::Op;
    let mut rng = Rng::new(1);
    let mut reached = 0;
    for _ in 0..2_000 {
        let generated = generate::module(&mut rng);
        if generated.noise != 0.0 || !generated.broken.is_empty() {
            continue;
        }
        let module = &generated.module;
        let instructions = || {
            module
                .functions
                .iter()
                .flat_map(|function| &function.blocks)
                .flat_map(|block| &block.instrs)
        };
        // The result of every `fn.closure` and the function it names.
        let closures: Vec<(&str, &str)> = instructions()
            .filter_map(|instr| match &instr.op {
                Op::FnClosure { callee, .. } => {
                    Some((instr.result.as_ref()?.as_str(), callee.as_str()))
                }
                _ => None,
            })
            .collect();
        let called = instructions().any(|instr| match &instr.op {
            Op::Call { callee, args, .. } => args
                .first()
                .is_some_and(|first| closures.contains(&(first.as_str(), callee.as_str()))),
            _ => false,
        });
        if called {
            assert!(
                matches!(check(module), Ok(Outcome::Accepted)),
                "a call of a closure target with its closure is not accepted:\n{}",
                text_of(module)
            );
            reached += 1;
        }
    }
    assert!(
        reached > 0,
        "the stream of seed 1 never calls a closure target with its closure"
    );
}
