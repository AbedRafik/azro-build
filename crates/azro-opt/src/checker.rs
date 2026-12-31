//! The independent checker (`VERIFIED_OPTIMIZATION_LAYER_SPEC`, section 6).
//!
//! The checker is one function with six arguments: the module of the
//! accepted snapshot, the candidate, the contract, the context, the claims
//! the pass authored and the determinism probe. It is the only source of
//! the verdict. It reads no conclusion of the pass: it recomputes the two
//! digests itself, it runs the structural verifier itself, and under the
//! strategy `certificate` it replays the witness on its own copy of the
//! input with its own evaluator and accepts the candidate only when the
//! replay reproduces it byte for byte.

use std::collections::BTreeSet;

use azro_ir::printer::print_module;
use azro_ir::verify::verify_module;
use azro_ir::{BinaryOp, Module, Op, SourceLoc, Terminator, UnaryOp, ValueId};

use crate::contract::{Context, Contract, Strategy};
use crate::evidence::{
    CheckEntry, Outcome, Residual, RunKind, TRUSTED_COMPONENTS, Verdict, verdict_of,
};
use crate::json::Json;
use crate::sha256::sha256_hex;
use crate::snapshot::Acceptance;
use crate::vocabulary;

/// The version of the certificate of `azro.const-fold`: the form of the
/// witness is fixed here, with the semantic model of the evaluator below.
pub const CERTIFICATE_VERSION: &str = "azro-const-fold-certificate/1";

/// The determinism probe the gate hands to the checker: the kind of run and
/// the candidate of the second run of the pass, when the contract asks for
/// the probe in that kind of run.
pub struct Probe<'a> {
    /// The kind of run.
    pub run_kind: RunKind,
    /// The candidate of the second run of the pass.
    pub second_candidate: Option<&'a Module>,
}

/// The step of a witness that failed, for the counterexample artifact.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SemanticFailure {
    /// `@function/block/index`.
    pub position: String,
    /// What the witness claims.
    pub claimed: String,
    /// What the replay computed.
    pub computed: String,
}

/// The result of the checker.
pub struct CheckReport {
    /// One entry per declared check.
    pub entries: Vec<CheckEntry>,
    /// The verdict.
    pub verdict: Verdict,
    /// The reason of the verdict, when it is not PASS.
    pub reason: Option<String>,
    /// What the verdict does not establish.
    pub residual: Vec<Residual>,
    /// The acceptance token, when the verdict is PASS.
    pub acceptance: Option<Acceptance>,
    /// The digest of the input, computed by the checker.
    pub input_digest: String,
    /// The digest of the candidate, computed by the checker.
    pub candidate_digest: String,
    /// The failing step, when the semantic check is FAIL.
    pub semantic_failure: Option<SemanticFailure>,
}

/// A constant of the semantic model.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Value {
    Int(u64),
    Bool(bool),
}

impl Value {
    fn describe(self) -> String {
        match self {
            Self::Int(bits) => format!("const.int {}", bits as i64),
            Self::Bool(boolean) => format!("const.bool {boolean}"),
        }
    }
}

/// The outcome of the evaluator of the checker.
#[derive(Clone, Debug, PartialEq, Eq)]
enum Evaluated {
    /// The operation is in the model and its operands are constants.
    Value(Value),
    /// The operation is outside the semantic model of this version.
    NotModelled,
    /// The operation is in the model but its operands are not the constants
    /// it needs: the instruction does not fold.
    DoesNotFold,
}

type Constants<'a> = &'a dyn Fn(&ValueId) -> Option<Value>;

fn int_of(constants: Constants<'_>, id: &ValueId) -> Option<u64> {
    match constants(id) {
        Some(Value::Int(bits)) => Some(bits),
        _ => None,
    }
}

fn bool_of(constants: Constants<'_>, id: &ValueId) -> Option<bool> {
    match constants(id) {
        Some(Value::Bool(boolean)) => Some(boolean),
        _ => None,
    }
}

fn binary_int(a: Option<u64>, b: Option<u64>, f: fn(u64, u64) -> u64) -> Evaluated {
    match (a, b) {
        (Some(a), Some(b)) => Evaluated::Value(Value::Int(f(a, b))),
        _ => Evaluated::DoesNotFold,
    }
}

/// Evaluates one operation on constants. This is the semantic model of the
/// checker; the pass has its own evaluator and shares no code with this one.
/// Integer results wrap modulo 2^64 (AR-1); nothing here raises.
fn evaluate(op: &Op, constants: Constants<'_>) -> Evaluated {
    match op {
        Op::Binary { op, lhs, rhs } => match op {
            BinaryOp::IAdd => binary_int(
                int_of(constants, lhs),
                int_of(constants, rhs),
                u64::wrapping_add,
            ),
            BinaryOp::ISub => binary_int(
                int_of(constants, lhs),
                int_of(constants, rhs),
                u64::wrapping_sub,
            ),
            BinaryOp::IMul => binary_int(
                int_of(constants, lhs),
                int_of(constants, rhs),
                u64::wrapping_mul,
            ),
            BinaryOp::BAnd | BinaryOp::BOr | BinaryOp::BXor => {
                match (constants(lhs), constants(rhs)) {
                    (Some(Value::Int(a)), Some(Value::Int(b))) => {
                        Evaluated::Value(Value::Int(match op {
                            BinaryOp::BAnd => a & b,
                            BinaryOp::BOr => a | b,
                            _ => a ^ b,
                        }))
                    }
                    (Some(Value::Bool(a)), Some(Value::Bool(b))) => {
                        Evaluated::Value(Value::Bool(match op {
                            BinaryOp::BAnd => a && b,
                            BinaryOp::BOr => a || b,
                            _ => a ^ b,
                        }))
                    }
                    _ => Evaluated::DoesNotFold,
                }
            }
            BinaryOp::IEq
            | BinaryOp::INe
            | BinaryOp::ILt
            | BinaryOp::ILe
            | BinaryOp::IGt
            | BinaryOp::IGe => match (int_of(constants, lhs), int_of(constants, rhs)) {
                (Some(a), Some(b)) => {
                    let (a, b) = (a as i64, b as i64);
                    let truth = match op {
                        BinaryOp::IEq => a == b,
                        BinaryOp::INe => a != b,
                        BinaryOp::ILt => a < b,
                        BinaryOp::ILe => a <= b,
                        BinaryOp::IGt => a > b,
                        _ => a >= b,
                    };
                    Evaluated::Value(Value::Bool(truth))
                }
                _ => Evaluated::DoesNotFold,
            },
            BinaryOp::BEq | BinaryOp::BNe => {
                match (bool_of(constants, lhs), bool_of(constants, rhs)) {
                    (Some(a), Some(b)) => Evaluated::Value(Value::Bool(if *op == BinaryOp::BEq {
                        a == b
                    } else {
                        a != b
                    })),
                    _ => Evaluated::DoesNotFold,
                }
            }
            BinaryOp::IPow => match (int_of(constants, lhs), int_of(constants, rhs)) {
                (Some(base), Some(exponent)) if (exponent as i64) >= 0 => {
                    Evaluated::Value(Value::Int(wrapping_pow(base, exponent)))
                }
                _ => Evaluated::DoesNotFold,
            },
            _ => Evaluated::NotModelled,
        },
        Op::Unary { op, operand } => match op {
            UnaryOp::INeg => match int_of(constants, operand) {
                Some(bits) => Evaluated::Value(Value::Int(0u64.wrapping_sub(bits))),
                None => Evaluated::DoesNotFold,
            },
            UnaryOp::BNot => match int_of(constants, operand) {
                Some(bits) => Evaluated::Value(Value::Int(!bits)),
                None => Evaluated::DoesNotFold,
            },
            UnaryOp::B2I => match bool_of(constants, operand) {
                Some(boolean) => Evaluated::Value(Value::Int(u64::from(boolean))),
                None => Evaluated::DoesNotFold,
            },
            UnaryOp::I2F | UnaryOp::FNeg | UnaryOp::FSqrt => Evaluated::NotModelled,
        },
        Op::Truthy { operand } => match constants(operand) {
            Some(Value::Int(bits)) => Evaluated::Value(Value::Bool(bits != 0)),
            Some(Value::Bool(boolean)) => Evaluated::Value(Value::Bool(boolean)),
            None => Evaluated::DoesNotFold,
        },
        _ => Evaluated::NotModelled,
    }
}

/// `base` to the `exponent`, wrapping modulo 2^64, by square and multiply
/// (AR-6).
fn wrapping_pow(mut base: u64, mut exponent: u64) -> u64 {
    let mut result = 1u64;
    while exponent > 0 {
        if exponent & 1 == 1 {
            result = result.wrapping_mul(base);
        }
        base = base.wrapping_mul(base);
        exponent >>= 1;
    }
    result
}

fn position(function: &str, block: &str, index: usize) -> String {
    format!("@{function}/{block}/{index}")
}

fn failing(id: &str, outcome: Outcome, reason: &str, diagnostic: &str) -> CheckEntry {
    CheckEntry::not_passed(id, id, outcome, reason, diagnostic, Vec::new())
}

/// The set of the locations of the module and the number of its items
/// without one.
fn locations(module: &Module) -> (BTreeSet<(u32, u32)>, usize) {
    let mut set = BTreeSet::new();
    let mut missing = 0;
    let mut add = |loc: Option<SourceLoc>| match loc {
        Some(loc) if loc.line > 0 && loc.column > 0 => {
            set.insert((loc.line, loc.column));
        }
        _ => missing += 1,
    };
    for function in &module.functions {
        add(function.loc);
        for block in &function.blocks {
            for instruction in &block.instrs {
                add(Some(instruction.loc));
            }
            match &block.term {
                Terminator::Jump { loc, .. }
                | Terminator::Br { loc, .. }
                | Terminator::Ret { loc, .. }
                | Terminator::Raise { loc, .. }
                | Terminator::RaiseType { loc, .. }
                | Terminator::RaiseUndefined { loc, .. }
                | Terminator::RaiseErr { loc, .. }
                | Terminator::RaiseValue { loc, .. } => add(Some(*loc)),
                Terminator::RetErr => {}
            }
        }
    }
    (set, missing)
}

type ReplayError = (Outcome, String, Option<SemanticFailure>);

/// Replays the witness on a copy of the input. `Err` carries the outcome of
/// the semantic check, its diagnostic and, on FAIL, the failing step.
fn replay(input: &Module, candidate: &Module, claims: &Json) -> Result<(), ReplayError> {
    let invalid = |diagnostic: &str| (Outcome::Fail, diagnostic.to_owned(), None);
    let witness = claims
        .get("witness")
        .filter(|value| value.as_object().is_some())
        .ok_or_else(|| invalid("the witness is not an object"))?;
    if witness.get("version").and_then(Json::as_str)
        == Some(crate::passes::loop_nest::WITNESS_VERSION)
    {
        // The loop-nest certificate (AZ-0117) has its own replay: the nest,
        // its dependences and the rewriting are recomputed from the input.
        return crate::loop_nest_replay::replay(input, candidate, claims);
    }
    let found = witness.get("version").and_then(Json::as_str);
    if found != Some(CERTIFICATE_VERSION) {
        let found = found.map_or_else(|| "absent".to_owned(), |version| format!("`{version}`"));
        return Err(invalid(&format!(
            "the version of the witness is {found}, not `{CERTIFICATE_VERSION}` nor `{}`: this checker replays a const-fold witness of the first version or a loop-nest witness of the second with at most one claim",
            crate::passes::loop_nest::WITNESS_VERSION
        )));
    }
    let steps = witness
        .get("steps")
        .and_then(Json::as_array)
        .ok_or_else(|| invalid("the witness has no list of steps"))?;
    let mut working = input.clone();
    for step in steps {
        let function_name = step
            .get("function")
            .and_then(Json::as_str)
            .ok_or_else(|| invalid("a step names no function"))?;
        let block_label = step
            .get("block")
            .and_then(Json::as_str)
            .ok_or_else(|| invalid("a step names no block"))?;
        let index = usize::try_from(
            step.get("index")
                .and_then(Json::as_int)
                .ok_or_else(|| invalid("a step names no index"))?,
        )
        .map_err(|_| invalid("a step names a negative index"))?;
        let position = position(function_name, block_label, index);
        let function = working
            .functions
            .iter_mut()
            .find(|f| f.name.as_str() == function_name)
            .ok_or_else(|| invalid(&format!("{position}: no such function")))?;
        let (op, has_result, result_is_int) = function
            .blocks
            .iter()
            .find(|b| b.label.as_str() == block_label)
            .and_then(|b| b.instrs.get(index))
            .map(|i| {
                (
                    i.op.clone(),
                    i.result.is_some(),
                    i.ty == Some(azro_ir::Type::Int),
                )
            })
            .ok_or_else(|| invalid(&format!("{position}: no such instruction")))?;
        if !has_result {
            return Err(invalid(&format!(
                "{position}: the instruction has no result"
            )));
        }
        let constants_of = |id: &ValueId| -> Option<Value> {
            let definition = function
                .blocks
                .iter()
                .flat_map(|b| b.instrs.iter())
                .find(|i| i.result.as_ref() == Some(id))?;
            match &definition.op {
                Op::ConstInt(number) => Some(Value::Int(*number as u64)),
                Op::ConstBool(boolean) => Some(Value::Bool(*boolean)),
                _ => None,
            }
        };
        if matches!(
            op,
            Op::Binary {
                op: BinaryOp::IPow,
                ..
            }
        ) && !result_is_int
        {
            return Err((
                Outcome::Inconclusive,
                format!(
                    "{position}: `ipow` whose result is not `int` is outside the semantic model"
                ),
                None,
            ));
        }
        let evaluated = match evaluate(&op, &constants_of) {
            Evaluated::Value(value) => value,
            Evaluated::NotModelled => {
                return Err((
                    Outcome::Inconclusive,
                    format!("{position}: the operation is outside the semantic model"),
                    None,
                ));
            }
            Evaluated::DoesNotFold => {
                return Err(invalid(&format!(
                    "{position}: the operands are not constants"
                )));
            }
        };
        let claimed = match (step.get("kind").and_then(Json::as_str), step.get("value")) {
            (Some("const.int"), Some(Json::Int(number))) => Value::Int(*number as u64),
            (Some("const.bool"), Some(Json::Bool(boolean))) => Value::Bool(*boolean),
            _ => {
                return Err(invalid(&format!(
                    "{position}: the step is not a `const.int` or a `const.bool` with a value"
                )));
            }
        };
        if claimed != evaluated {
            return Err((
                Outcome::Fail,
                format!(
                    "{position}: the witness claims {} and the replay gives {}",
                    claimed.describe(),
                    evaluated.describe()
                ),
                Some(SemanticFailure {
                    position: position.clone(),
                    claimed: claimed.describe(),
                    computed: evaluated.describe(),
                }),
            ));
        }
        let function = working
            .functions
            .iter_mut()
            .find(|f| f.name.as_str() == function_name)
            .ok_or_else(|| invalid(&format!("{position}: no such function")))?;
        let instruction = function
            .blocks
            .iter_mut()
            .find(|b| b.label.as_str() == block_label)
            .and_then(|b| b.instrs.get_mut(index))
            .ok_or_else(|| invalid(&format!("{position}: no such instruction")))?;
        instruction.op = match evaluated {
            Value::Int(bits) => Op::ConstInt(bits as i64),
            Value::Bool(boolean) => Op::ConstBool(boolean),
        };
        instruction.ty = None;
    }
    if print_module(&working) != print_module(candidate) {
        return Err(invalid(
            "the candidate differs from the replay of the witness",
        ));
    }
    Ok(())
}

/// Runs the checks in the order of section 6.4 and returns the report.
#[must_use]
pub fn check(
    input: &Module,
    candidate: &Module,
    contract: &Contract,
    context: &Context,
    claims: &Json,
    probe: Probe<'_>,
) -> CheckReport {
    let declared = contract.declared_checks(probe.run_kind);
    let mut entries = Vec::with_capacity(declared.len());
    let input_digest = sha256_hex(print_module(input).as_bytes());
    let candidate_digest = sha256_hex(print_module(candidate).as_bytes());
    let mut semantic_failure = None;

    // Step 1: integrity (EV-03, EV-04, EV-05, G-05).
    let integrity = integrity(&input_digest, &candidate_digest, contract, context, claims);
    let integrity_failed = integrity.outcome == Outcome::Fail;
    entries.push(integrity);

    if !integrity_failed {
        // Step 2: structure (POST-01): the verifier runs on both modules.
        let verifier = |module: &Module| match verify_module(module) {
            Ok(()) => None,
            Err(error) => Some(format!(
                "typed-ir error {} {}: {} at {}",
                error.id, error.name, error.message, error.position
            )),
        };
        entries.push(match verifier(input).or_else(|| verifier(candidate)) {
            Some(diagnostic) => failing(
                "structure",
                Outcome::Fail,
                "invariant-violated",
                &diagnostic,
            ),
            None => CheckEntry::passed("structure", "structure"),
        });
        // Step 3: vocabulary (POST-02): every operation and every type of
        // the candidate is one of `azro-ir`; the tables of `vocabulary`
        // are total by type, so the check is the enumeration itself.
        for function in &candidate.functions {
            for block in &function.blocks {
                for instruction in &block.instrs {
                    debug_assert!(
                        vocabulary::FAMILIES.contains(&vocabulary::instruction_family(instruction))
                    );
                }
                debug_assert!(
                    vocabulary::FAMILIES.contains(&vocabulary::terminator_family(&block.term))
                );
            }
        }
        entries.push(CheckEntry::passed("vocabulary", "vocabulary"));
        // Step 4: location (POST-03, POST-04).
        entries.push(location_check(input, candidate));
        // Step 5: the declared conditions (PRE-03, CT-03).
        entries.push(condition_check(input, candidate, contract));
        // Step 6: semantic (POST-05b), then the complementary suites.
        let (families, types) = vocabulary::outside_subset(
            candidate,
            contract.supported_families(),
            contract.supported_types(),
        );
        if !families.is_empty() || !types.is_empty() {
            let outside = families
                .iter()
                .chain(types.iter())
                .copied()
                .collect::<Vec<_>>()
                .join(", ");
            entries.push(failing(
                "semantic",
                Outcome::Inconclusive,
                "unsupported-construct",
                &format!("the candidate uses {outside} outside the supported subset"),
            ));
        } else if contract.strategy() == Strategy::Certificate {
            match replay(input, candidate, claims) {
                Ok(()) => entries.push(CheckEntry::passed("semantic", "semantic")),
                Err((outcome, diagnostic, failure)) => {
                    semantic_failure = failure;
                    let reason = if outcome == Outcome::Fail {
                        "witness-invalid"
                    } else {
                        "missing-semantic-rule"
                    };
                    let artifacts = if outcome == Outcome::Fail {
                        vec!["artifacts/counterexample".to_owned()]
                    } else {
                        Vec::new()
                    };
                    entries.push(CheckEntry::not_passed(
                        "semantic",
                        "semantic",
                        outcome,
                        reason,
                        &diagnostic,
                        artifacts,
                    ));
                }
            }
        } else {
            entries.push(failing(
                "semantic",
                Outcome::Inconclusive,
                "missing-semantic-rule",
                "the strategy `translation-validation` has no semantic model in this version",
            ));
        }
        for entry in contract.complementary() {
            if entry.applies && entry.run_kinds.contains(&probe.run_kind) {
                entries.push(failing(
                    &format!("complementary-{}", entry.name),
                    Outcome::Inconclusive,
                    "suite-not-run",
                    "this version has no runner for a complementary suite",
                ));
            }
        }
        // Step 7: determinism (POST-08).
        if contract.determinism_probe(probe.run_kind) {
            match probe.second_candidate {
                Some(second) => {
                    let same = sha256_hex(print_module(second).as_bytes()) == candidate_digest;
                    entries.push(if same {
                        CheckEntry::passed("determinism", "determinism")
                    } else {
                        failing(
                            "determinism",
                            Outcome::Fail,
                            "nondeterministic-pass",
                            "the second run of the pass gave another candidate",
                        )
                    });
                }
                None => entries.push(failing(
                    "determinism",
                    Outcome::Inconclusive,
                    "not-run",
                    "the gate did not run the pass a second time",
                )),
            }
        }
    }

    // Every declared check has one entry; a check the checker did not run
    // is INCONCLUSIVE with the reason of the cause (CK-13, EV-06).
    let reason_after = if integrity_failed {
        "not-run-after-fail"
    } else {
        "not-run"
    };
    for id in &declared {
        if !entries.iter().any(|entry| &entry.id == id) {
            entries.push(failing(
                id,
                Outcome::Inconclusive,
                reason_after,
                &format!("the check `{id}` did not run"),
            ));
        }
    }
    let (verdict, reason) = verdict_of(&entries, &declared);
    let residual = residual_for(verdict, &reason, contract);
    let acceptance =
        (verdict == Outcome::Pass).then(|| Acceptance::issue(candidate_digest.clone()));
    CheckReport {
        entries,
        verdict,
        reason,
        residual,
        acceptance,
        input_digest,
        candidate_digest,
        semantic_failure,
    }
}

fn integrity(
    input_digest: &str,
    candidate_digest: &str,
    contract: &Contract,
    context: &Context,
    claims: &Json,
) -> CheckEntry {
    let refuse =
        |reason: &str, diagnostic: &str| failing("integrity", Outcome::Fail, reason, diagnostic);
    let Some(object) = claims.as_object() else {
        return refuse("evidence-malformed", "the claims are not an object");
    };
    if object
        .iter()
        .any(|(name, _)| name == "checks" || name == "verdict")
        || claims.contains_any_string(&["PASS", "FAIL", "INCONCLUSIVE"])
    {
        return refuse(
            "evidence-forged",
            "the claims hold a member or a value of the checker",
        );
    }
    if claims.get("strategy").and_then(Json::as_str) != Some(contract.strategy().as_str()) {
        return refuse(
            "evidence-malformed",
            "the strategy of the claims differs from the contract",
        );
    }
    if claims.get("context_digest").and_then(Json::as_str) != Some(context.digest()) {
        return refuse("binding-mismatch", "the claims name another context");
    }
    for (name, computed) in [
        ("input_digest", input_digest),
        ("output_digest", candidate_digest),
    ] {
        if let Some(written) = claims.get(name).filter(|value| !value.is_null())
            && written.as_str() != Some(computed)
        {
            return refuse(
                "binding-mismatch",
                &format!("the `{name}` of the claims differs from the digest the checker computed"),
            );
        }
    }
    if !claims
        .get("required_facts")
        .is_some_and(|value| value.as_array().is_some())
        || !claims
            .get("assumptions")
            .is_some_and(|value| value.as_array().is_some())
    {
        return refuse(
            "evidence-malformed",
            "the claims have no `required_facts` or no `assumptions` list",
        );
    }
    if contract.strategy() == Strategy::Certificate
        && claims.get("witness").is_none_or(Json::is_null)
    {
        return refuse(
            "evidence-malformed",
            "the claims of a certificate have no witness",
        );
    }
    CheckEntry::passed("integrity", "integrity")
}

fn location_check(input: &Module, candidate: &Module) -> CheckEntry {
    let (input_locations, input_missing) = locations(input);
    let (candidate_locations, candidate_missing) = locations(candidate);
    if let Some(invented) = candidate_locations.difference(&input_locations).next() {
        return failing(
            "location",
            Outcome::Fail,
            "location-invented",
            &format!(
                "@{}:{} is not a location of the input",
                invented.0, invented.1
            ),
        );
    }
    if input_missing == 0 && candidate_missing > 0 {
        return failing(
            "location",
            Outcome::Fail,
            "location-lost",
            "an instruction or a terminator of the candidate has no location",
        );
    }
    CheckEntry::passed("location", "location")
}

fn condition_check(input: &Module, candidate: &Module, contract: &Contract) -> CheckEntry {
    for condition in contract.preconditions() {
        match condition.evaluate(input, None) {
            Ok(true) => {}
            Ok(false) => {
                return failing(
                    "condition",
                    Outcome::Fail,
                    "condition-false",
                    "a precondition does not hold on the input",
                );
            }
            Err(message) => {
                return failing("condition", Outcome::Inconclusive, "not-run", &message);
            }
        }
    }
    for condition in contract.postconditions() {
        match condition.evaluate(input, Some(candidate)) {
            Ok(true) => {}
            Ok(false) => {
                return failing(
                    "condition",
                    Outcome::Fail,
                    "condition-false",
                    "a postcondition does not hold on the candidate",
                );
            }
            Err(message) => {
                return failing("condition", Outcome::Inconclusive, "not-run", &message);
            }
        }
    }
    CheckEntry::passed("condition", "condition")
}

fn residual_for(verdict: Verdict, reason: &Option<String>, contract: &Contract) -> Vec<Residual> {
    let mut residual = Vec::new();
    if verdict == Outcome::Pass {
        for text in TRUSTED_COMPONENTS {
            residual.push(Residual {
                kind: "trusted-component".to_owned(),
                text: (*text).to_owned(),
            });
        }
        residual.push(Residual {
            kind: "skipped-construct".to_owned(),
            text: "the pass ran in the process of the gate and of the checker, not in a process of its own (section 6.5, rule 1): a pass that corrupts memory or that never returns is not isolated".to_owned(),
        });
        for entry in contract
            .complementary()
            .iter()
            .filter(|entry| !entry.applies)
        {
            residual.push(Residual {
                kind: "skipped-construct".to_owned(),
                text: format!(
                    "the complementary suite `{}` did not run: {}",
                    entry.name, entry.reason
                ),
            });
        }
    } else {
        residual.push(Residual {
            kind: "skipped-construct".to_owned(),
            text: format!(
                "the verdict does not establish the candidate: {}",
                reason.clone().unwrap_or_else(|| "no reason".to_owned())
            ),
        });
    }
    residual
}

#[cfg(test)]
mod tests {
    use azro_ir::{BinaryOp, Op, SourceLoc, UnaryOp};

    use super::{Evaluated, Value, evaluate, locations, wrapping_pow};
    use crate::test_support;

    fn evaluator<'a>(
        values: &'a [(&'a str, Value)],
    ) -> impl Fn(&azro_ir::ValueId) -> Option<Value> + 'a {
        move |id| {
            values
                .iter()
                .find(|(name, _)| test_support::value(name) == *id)
                .map(|(_, value)| *value)
        }
    }

    #[test]
    fn the_evaluator_wraps_like_the_language() {
        let max = Value::Int(i64::MAX as u64);
        let min = Value::Int(i64::MIN as u64);
        let one = Value::Int(1);
        let values = [
            ("a", max),
            ("m", min),
            ("one", one),
            ("t", Value::Bool(true)),
            ("f", Value::Bool(false)),
            ("z", Value::Int(0)),
        ];
        let constants = evaluator(&values);
        let binary = |op: BinaryOp, lhs: &str, rhs: &str| match evaluate(
            &Op::Binary {
                op,
                lhs: test_support::value(lhs),
                rhs: test_support::value(rhs),
            },
            &constants,
        ) {
            Evaluated::Value(value) => value,
            other => panic!("{other:?}"),
        };
        assert_eq!(binary(BinaryOp::IAdd, "a", "one"), min);
        assert_eq!(binary(BinaryOp::ISub, "m", "one"), max);
        assert_eq!(binary(BinaryOp::IMul, "m", "m"), Value::Int(0));
        assert_eq!(binary(BinaryOp::BAnd, "a", "m"), Value::Int(0));
        assert_eq!(binary(BinaryOp::BXor, "t", "f"), Value::Bool(true));
        assert_eq!(binary(BinaryOp::BEq, "f", "f"), Value::Bool(true));
        assert_eq!(binary(BinaryOp::IGe, "m", "a"), Value::Bool(false));
        assert_eq!(binary(BinaryOp::IPow, "one", "a"), one);
        assert_eq!(binary(BinaryOp::IPow, "z", "z"), one);
        assert_eq!(
            evaluate(
                &Op::Unary {
                    op: UnaryOp::INeg,
                    operand: test_support::value("m"),
                },
                &constants
            ),
            Evaluated::Value(min)
        );
        assert_eq!(
            evaluate(
                &Op::Unary {
                    op: UnaryOp::BNot,
                    operand: test_support::value("z"),
                },
                &constants
            ),
            Evaluated::Value(Value::Int(u64::MAX))
        );
        assert_eq!(
            evaluate(
                &Op::Unary {
                    op: UnaryOp::B2I,
                    operand: test_support::value("t"),
                },
                &constants
            ),
            Evaluated::Value(one)
        );
        assert_eq!(
            evaluate(
                &Op::Truthy {
                    operand: test_support::value("m"),
                },
                &constants
            ),
            Evaluated::Value(Value::Bool(true))
        );
        assert_eq!(
            evaluate(
                &Op::Truthy {
                    operand: test_support::value("z"),
                },
                &constants
            ),
            Evaluated::Value(Value::Bool(false))
        );
        assert_eq!(
            evaluate(
                &Op::Unary {
                    op: UnaryOp::I2F,
                    operand: test_support::value("a"),
                },
                &constants
            ),
            Evaluated::NotModelled
        );
        assert_eq!(
            evaluate(
                &Op::Binary {
                    op: BinaryOp::IShl,
                    lhs: test_support::value("a"),
                    rhs: test_support::value("one"),
                },
                &constants
            ),
            Evaluated::NotModelled
        );
        assert_eq!(
            evaluate(
                &Op::Binary {
                    op: BinaryOp::IAdd,
                    lhs: test_support::value("t"),
                    rhs: test_support::value("one"),
                },
                &constants
            ),
            Evaluated::DoesNotFold
        );
        assert_eq!(wrapping_pow(2, 64), 0);
        assert_eq!(wrapping_pow(2, 63), i64::MIN as u64);
        assert_eq!(wrapping_pow(3, 5), 243);
    }

    #[test]
    fn locations_are_collected_and_a_missing_one_is_counted() {
        let module = test_support::sum_module();
        assert_eq!(locations(&module), ([(1, 1)].into_iter().collect(), 0));
        let mut moved = module;
        moved.functions[0].blocks[0].instrs[0].loc = SourceLoc::new(2, 3);
        assert_eq!(locations(&moved).0.len(), 2);
        moved.functions[0].loc = None;
        assert_eq!(locations(&moved).1, 1);
    }
}
