//! The loop-nest pass (card AZ-0117) behind the fail-closed gate.
//!
//! # What the pass proposes
//!
//! The pass reads the functions of the module in order and, in each one, the
//! outermost loop nests of the canonical shape that [`recognize`] builds from
//! the Typed IR. It proposes the first nest for which [`interchange`] of loops
//! 0 and 1 is legal for the dependence test of `azro-loopnest` and for which
//! [`emit`] writes a module that passes the structural verifier. The other
//! functions, the other nests and everything around the nest are preserved
//! unchanged. One nest is rewritten per module: a second one waits for a
//! replay that attributes several claims.
//!
//! # The first slice
//!
//! The interchange is the one transformation of the crate whose rewriting is
//! a permutation of the loops and of the counters: the checker replays its
//! legality with the exact lattice queries of the crate and rebuilds the whole
//! candidate from the input. Tiling and skewing change the shape of the
//! domain and carry bounds the replay would have to recompute; fusion and
//! fission rewrite two nests. They wait.
//!
//! # What the pass does not decide
//!
//! The pass takes no decision of the owner (D-13). It proposes every rewriting
//! the crate proves legal, the integer reductions included, and the checker of
//! the layer refuses the ones whose soundness rests on a fact the kernel does
//! not hold. The limits of the gate are applied by the gate itself: the pass
//! bounds its own work with the limits of the subset of the crate.

use crate::contract::{Context, Limits};
use crate::json::Json;
use crate::passes::{Pass, PassOutput};
use azro_ir::{FnName, Module};
use azro_loopnest::emit::emit;
use azro_loopnest::recognize::{Recognized, recognize};
use azro_loopnest::{AliasPolicy, Limits as NestLimits, interchange};

/// The bytes of `contracts/loop-nest.json`: their digest is the
/// `contract_digest` of every record of the pass (CT-09).
pub const CONTRACT: &str = include_str!("../../contracts/loop-nest.json");

/// The version of the witness the pass writes and the checker replays.
pub const WITNESS_VERSION: &str = "azro-loop-nest-certificate/1";

/// The loops the pass interchanges: the two outer ones.
pub const INTERCHANGE: (usize, usize) = (0, 1);

/// The pass: one interchange of the loops [`INTERCHANGE`] of the first nest of
/// the subset that the crate rewrites.
pub struct LoopNest {
    limits: NestLimits,
}

impl LoopNest {
    /// A pass with the bounds of the subset of `azro-loopnest`.
    pub fn new() -> Self {
        Self::with_limits(NestLimits::default())
    }

    /// A pass with other bounds of the subset: a nest outside them is not a
    /// candidate and the module comes back unchanged.
    pub fn with_limits(limits: NestLimits) -> Self {
        Self { limits }
    }
}

impl Default for LoopNest {
    fn default() -> Self {
        Self::new()
    }
}

/// The witness of the claims: the interchange `(p, q)` of the nest `nest` of
/// the function `function`, or no claim at all. The witness declares; the
/// checker recomputes the nest, its dependences and the rewriting.
pub fn witness(function: &str, nest: usize, p: usize, q: usize) -> Json {
    Json::object(vec![
        ("version", Json::string(WITNESS_VERSION)),
        (
            "claims",
            Json::Array(vec![Json::object(vec![
                ("function", Json::string(function)),
                ("nest", Json::Int(nest as i64)),
                ("p", Json::Int(p as i64)),
                ("q", Json::Int(q as i64)),
            ])]),
        ),
    ])
}

/// The witness of a run that claims nothing: the module is left as it is.
pub fn no_claim() -> Json {
    Json::object(vec![
        ("version", Json::string(WITNESS_VERSION)),
        ("claims", Json::Array(Vec::new())),
    ])
}

/// The claims of the pass around a `witness`: the strategy, the digest of the
/// context, the facts and the assumptions the pass requires (none) and the
/// witness itself.
pub fn certificate(context_digest: &str, witness: Json) -> Json {
    Json::object(vec![
        ("strategy", Json::string("certificate")),
        ("context_digest", Json::string(context_digest)),
        ("required_facts", Json::Array(Vec::new())),
        ("assumptions", Json::Array(Vec::new())),
        ("witness", witness),
    ])
}

/// The module of the interchange of the loops [`INTERCHANGE`] of `recognized`,
/// when the crate proves the interchange legal and the emission produces a
/// module that passes the structural verifier.
fn interchanged(
    input: &Module,
    function: &FnName,
    recognized: &Recognized,
    limits: &NestLimits,
) -> Option<Module> {
    let rewritten = interchange(
        &recognized.nest,
        INTERCHANGE.0,
        INTERCHANGE.1,
        limits,
        AliasPolicy::Conservative,
    )
    .ok()?;
    emit(input, function, recognized, &rewritten).ok()
}

impl Pass for LoopNest {
    fn run(&self, input: &Module, context: &Context, _limits: &Limits) -> PassOutput {
        let mut candidate = input.clone();
        let mut claim: Option<(FnName, usize)> = None;
        'search: for function in &input.functions {
            for (position, found) in recognize(function, &self.limits).into_iter().enumerate() {
                let Ok(recognized) = found else {
                    continue;
                };
                if let Some(module) =
                    interchanged(&candidate, &function.name, &recognized, &self.limits)
                {
                    candidate = module;
                    claim = Some((function.name.clone(), position));
                    break 'search;
                }
            }
        }
        let witness = match claim {
            Some((function, position)) => {
                witness(function.as_str(), position, INTERCHANGE.0, INTERCHANGE.1)
            }
            None => no_claim(),
        };
        PassOutput {
            candidate,
            claims: certificate(context.digest(), witness),
        }
    }

    fn contract_bytes(&self) -> &[u8] {
        CONTRACT.as_bytes()
    }
}
