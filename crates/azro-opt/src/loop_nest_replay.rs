//! The independent replay of the loop-nest certificate (card AZ-0117).
//!
//! The replay reads the declaration of the pass (the function, the nest and
//! the two loops it interchanges) and nothing else from its output. The nest
//! is recognized again from the input, its dependences are computed again, the
//! legality of the interchange is asked again with the exact queries of the
//! crate, and the whole candidate module is built again from the input. The
//! candidate passes only when it is exactly that module: the rest of the
//! module is then preserved by construction.
//!
//! # What the replay refuses
//!
//! * FAIL `witness-invalid`: a witness that is not of the admitted shape; a
//!   function, a nest or a pair of loops that does not exist; an interchange
//!   that reverses a dependence of the recomputed nest; a candidate that
//!   differs from the rewriting rebuilt from the input.
//! * INCONCLUSIVE `missing-semantic-rule` (D-13): a nest with an integer
//!   reduction. The dependence test of `azro-loopnest` drops the dependences
//!   of `x = x + e`, `-` and `*` on the ground that the integer operations of
//!   Azro wrap and commute. That is a fact about the semantics of the Typed IR
//!   that no decision of the owner registers in the kernel: the replay
//!   installs nothing and the fact is requested from the owner. The same
//!   holds for a pair of lists whose identity the fast path would have to
//!   check at run time.
//!
//! The replay shares the pure functions of `azro-loopnest` (recognition,
//! dependence test, legality, emission) with the pass. What it never reads is
//! a result of the pass.

use crate::checker::SemanticFailure;
use crate::evidence::Outcome;
use crate::json::Json;
use azro_ir::Module;
use azro_ir::printer::print_module;
use azro_loopnest::emit::emit;
use azro_loopnest::recognize::recognize;
use azro_loopnest::{AliasPolicy, Limits, analyze, interchange};

/// Why the replay refuses: the outcome of the semantic check, its diagnostic
/// and the failing step of the const-fold replay (never one here: the unit of
/// this replay is a nest, not an instruction).
type Refusal = (Outcome, String, Option<SemanticFailure>);

/// The fact the reordering of an integer reduction rests on (D-13).
const REDUCTION_FACT: &str = "the nest holds an integer reduction: its updates may change order only because the integer operations of Azro wrap and commute, a fact the kernel does not hold; the fact is requested from the owner";

/// The fact the fast path of two lists of different classes rests on (D-13).
const IDENTITY_FACT: &str = "the nest holds two lists of different classes that the analysis did not prove distinct: their identity at run time is a fact of the runtime owner that the kernel does not hold; the fact is requested from the owner";

/// A claim that the candidate is wrong: FAIL with the diagnostic.
fn invalid(diagnostic: impl Into<String>) -> Refusal {
    (Outcome::Fail, diagnostic.into(), None)
}

/// A claim the checker cannot establish: INCONCLUSIVE with the diagnostic.
fn undecided(diagnostic: &str) -> Refusal {
    (Outcome::Inconclusive, diagnostic.to_owned(), None)
}

/// Replays the loop-nest witness against the candidate. The witness declares
/// at most one interchange of two loops of one nest of the input; everything
/// else is recomputed here and compared with the candidate.
pub(crate) fn replay(input: &Module, candidate: &Module, claims: &Json) -> Result<(), Refusal> {
    let Some(witness) = claims.get("witness") else {
        return Err(invalid("the claims hold no witness"));
    };
    let Some(list) = witness.get("claims").and_then(Json::as_array) else {
        return Err(invalid("the witness holds no list of claims"));
    };
    if list.len() > 1 {
        return Err(invalid(
            "the replay admits at most one transformation per module",
        ));
    }
    if list.is_empty() {
        // The witness declares nothing: the candidate must be the input.
        return if print_module(input) == print_module(candidate) {
            Ok(())
        } else {
            Err(invalid(
                "the witness declares no transformation and the candidate differs from the input",
            ))
        };
    }
    // The list holds exactly one claim.
    let claim = &list[0];
    let position = |name: &str| -> Result<usize, Refusal> {
        claim
            .get(name)
            .and_then(Json::as_int)
            .and_then(|k| usize::try_from(k).ok())
            .ok_or_else(|| invalid(format!("the `{name}` of the claim is not a position")))
    };
    let Some(name) = claim.get("function").and_then(Json::as_str) else {
        return Err(invalid("a claim names no function"));
    };
    let nest = position("nest")?;
    let p = position("p")?;
    let q = position("q")?;
    let Some(function) = input.functions.iter().find(|f| f.name.as_str() == name) else {
        return Err(invalid(
            "the claim names a function the input does not hold",
        ));
    };
    // The nest is recognized from the input, never read from the witness.
    let limits = Limits::default();
    let nests = recognize(function, &limits);
    let Some(found) = nests.get(nest) else {
        return Err(invalid(format!(
            "the claim names the nest {nest} and the function holds no such outermost nest"
        )));
    };
    let recognized = match found {
        Ok(recognized) => recognized,
        Err(refusal) => {
            return Err(invalid(format!(
                "the claimed nest is not recognized: {:?}",
                refusal.reason
            )));
        }
    };
    // The dependence distances are computed again from the recognized nest.
    let analysis = match analyze(&recognized.nest, &limits, AliasPolicy::Conservative) {
        Ok(analysis) => analysis,
        Err(refused) => {
            return Err(invalid(format!(
                "the dependence test does not decide the claimed nest: {refused:?}"
            )));
        }
    };
    if !analysis.reductions.is_empty() {
        return Err(undecided(REDUCTION_FACT));
    }
    if !analysis.guard_pairs.is_empty() {
        return Err(undecided(IDENTITY_FACT));
    }
    // The legality of the declared interchange is asked again.
    let depth = recognized.nest.depth();
    if p >= q || q >= depth {
        return Err(invalid(format!(
            "loops {p} and {q} are not two loops of the claimed nest, of depth {depth}"
        )));
    }
    let rewritten = match interchange(&recognized.nest, p, q, &limits, AliasPolicy::Conservative) {
        Ok(rewritten) => rewritten,
        Err(refused) => {
            return Err(invalid(format!(
                "the interchange of loops {p} and {q} is not legal for the dependences recomputed from the input: {refused:?}"
            )));
        }
    };
    // The whole candidate is built again from the input: the rewriting of the
    // nest, its guard and fallback, and everything the input holds around it.
    let rebuilt = match emit(input, &function.name, recognized, &rewritten) {
        Ok(module) => module,
        Err(refused) => {
            return Err(invalid(format!(
                "the emission of the declared rewriting is refused: {refused:?}"
            )));
        }
    };
    if print_module(&rebuilt) != print_module(candidate) {
        return Err(invalid(
            "the candidate is not the rewriting of the declared interchange of the input module",
        ));
    }
    Ok(())
}
