//! The pass: rounds of rewriting inside limits, then the extraction.
//!
//! The pass is deterministic: the same region and the same limits give the
//! same candidate, as long as no time limit is set. It never certifies its
//! own result: the candidate it returns is untrusted until the independent
//! Verified Optimization Layer accepts it; the [`Outcome::witness`] is the
//! list of the rule instances that made two classes one, for that checker:
//! one instance of I13 per instruction the hash-consing merged, then one
//! instance per application of a rule or of the constant folding. The crate
//! holds no checker: [`crate::gate`] applies a candidate only behind the
//! validation record that the independent authority returns for it.

use std::time::{Duration, Instant};

use crate::egraph::{EGraph, Id};
use crate::extract::{self, CostModel, Extraction, Metrics};
use crate::rules::{self, Abort, RuleInstance};
use crate::term::{Region, RegionError};

/// The limits of the pass. Each one is above zero (obligation CT-07 of the
/// Verified Optimization Layer).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Limits {
    /// The largest number of e-nodes the graph may hold.
    pub max_nodes: usize,
    /// The number of rounds of rewriting at most. A round applies the
    /// constant folding, then every rule of the table once.
    pub max_rounds: u32,
    /// The largest accounting of the memory of the graph, in bytes.
    pub max_memory_bytes: usize,
    /// The time after which a round ends. `None` sets no limit: a round that
    /// ends on time ends at a point that depends on the machine, so a time
    /// limit can make two runs give different candidates.
    pub time_limit: Option<Duration>,
}

impl Limits {
    /// The limits proposed by section 8.4 of the research of AZ-0052:
    /// 10,000 e-nodes, 3 rounds and 256 MiB. The values are hypotheses to
    /// calibrate. No limit of time is set.
    pub const PROPOSED: Limits = Limits {
        max_nodes: 10_000,
        max_rounds: 3,
        max_memory_bytes: 256 << 20,
        time_limit: None,
    };
}

/// A limit that is not above zero.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ZeroLimit {
    /// The name of the limit.
    pub name: &'static str,
}

/// Why the search ended.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum StopReason {
    /// A round changed nothing: the graph is saturated.
    Saturated {
        /// The number of complete rounds.
        rounds: u32,
    },
    /// The last allowed round is complete.
    RoundsExhausted {
        /// The number of complete rounds.
        rounds: u32,
    },
    /// A limit was reached during a round; the candidate comes from the
    /// graph of the last complete round, or is the input when no round
    /// completed.
    Limit(Abort),
}

/// The rule that accepts a candidate.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Policy {
    /// The cost model.
    pub model: CostModel,
    /// The largest growth of the number of instructions, in percent, that a
    /// candidate of lower estimated runtime may have.
    pub max_code_growth_percent: u32,
}

impl Policy {
    /// The policy of the first version: the generic cost model and a growth
    /// of the code of at most 10 percent for a lower estimated runtime. The
    /// share is a hypothesis to calibrate.
    pub const PROPOSED: Policy = Policy {
        model: CostModel::GENERIC_64,
        max_code_growth_percent: 10,
    };

    /// Whether the candidate is better than the input: a lower estimated
    /// runtime, with a number of instructions at most the declared share
    /// above the input; or the same estimated runtime and fewer
    /// instructions.
    pub fn accepts(&self, candidate: &Metrics, input: &Metrics) -> bool {
        let estimate_candidate = candidate.estimate(&self.model);
        let estimate_input = input.estimate(&self.model);
        if estimate_candidate < estimate_input {
            let allowed = input.code_size * (100 + self.max_code_growth_percent as usize) / 100;
            candidate.code_size <= allowed
        } else {
            estimate_candidate == estimate_input && candidate.code_size < input.code_size
        }
    }
}

/// What the pass counted.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Statistics {
    /// The number of complete rounds.
    pub rounds: u32,
    /// The number of e-nodes of the graph the candidate was extracted from.
    pub nodes: usize,
    /// The number of e-nodes the pass added.
    pub nodes_added: usize,
    /// The number of equalities the rules made.
    pub applications: usize,
    /// The largest accounting of the memory of the graph, in bytes.
    pub peak_bytes: usize,
}

/// The result of the pass.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Outcome {
    /// The candidate, or the input when the pass has nothing better: the
    /// input region itself when no round completed, when the extraction
    /// failed or when the policy did not accept the candidate.
    pub candidate: Region,
    /// Whether the candidate differs from the input.
    pub rewritten: bool,
    /// Why the search ended.
    pub stop: StopReason,
    /// The rule instances that made two classes one, with canonical e-nodes:
    /// the instances of I13 first, then those of the rules.
    pub witness: Vec<RuleInstance>,
    /// The measures of the candidate.
    pub metrics: Metrics,
    /// What the pass counted.
    pub stats: Statistics,
}

/// Why the pass did not run.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PassError {
    /// The input is not a region of the subset.
    Region(RegionError),
    /// A limit is not above zero.
    ZeroLimit(ZeroLimit),
}

impl std::fmt::Display for PassError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Region(error) => write!(f, "the input is not a region of the subset: {error}"),
            Self::ZeroLimit(error) => write!(f, "the limit {} is not above zero", error.name),
        }
    }
}

impl std::error::Error for PassError {}

impl From<RegionError> for PassError {
    fn from(error: RegionError) -> Self {
        Self::Region(error)
    }
}

/// Rewrites a region inside the limits.
pub fn rewrite(region: &Region, limits: &Limits, policy: &Policy) -> Result<Outcome, PassError> {
    region.check()?;
    if limits.max_nodes == 0 {
        return Err(PassError::ZeroLimit(ZeroLimit { name: "max_nodes" }));
    }
    if limits.max_rounds == 0 {
        return Err(PassError::ZeroLimit(ZeroLimit { name: "max_rounds" }));
    }
    if limits.max_memory_bytes == 0 {
        return Err(PassError::ZeroLimit(ZeroLimit {
            name: "max_memory_bytes",
        }));
    }
    let (mut graph, instr_class, common) = EGraph::from_region_with_witness(region)?;
    let roots: Vec<Id> = region.roots.iter().map(|&root| instr_class[root]).collect();
    let input_metrics = Metrics::of(region, &policy.model);
    let unchanged = |stop: StopReason| Outcome {
        candidate: region.clone(),
        rewritten: false,
        stop,
        witness: Vec::new(),
        metrics: input_metrics,
        stats: Statistics::default(),
    };

    let start = Instant::now();
    let deadline = limits.time_limit.map(|limit| start + limit);
    let mut stats = Statistics::default();
    let mut witness: Vec<RuleInstance> = Vec::new();
    let mut best = graph.clone();
    let mut best_witness: Vec<RuleInstance> = Vec::new();
    let mut best_stats = Statistics::default();
    let mut rounds = 0;
    let mut stop = StopReason::RoundsExhausted { rounds: 0 };
    if graph.len() > limits.max_nodes {
        return Ok(unchanged(StopReason::Limit(Abort::Nodes)));
    }
    for _ in 0..limits.max_rounds {
        match rules::run_round(&mut graph, limits, deadline, &mut stats, &mut witness) {
            Ok(true) => {
                rounds += 1;
                stats.rounds = rounds;
                best = graph.clone();
                best_witness.clone_from(&witness);
                best_stats = stats;
                stop = StopReason::RoundsExhausted { rounds };
            }
            Ok(false) => {
                stop = StopReason::Saturated { rounds };
                break;
            }
            Err(abort) => {
                stop = StopReason::Limit(abort);
                break;
            }
        }
    }
    best_stats.nodes = best.len();
    best_stats.peak_bytes = stats.peak_bytes.max(best.accounted_bytes());

    let extraction = Extraction::of(&best, &policy.model);
    let Some(extracted) = extract::extract(&best, &extraction, &roots, &policy.model) else {
        return Ok(unchanged(stop));
    };
    if extracted.region.check().is_err() || !policy.accepts(&extracted.metrics, &input_metrics) {
        return Ok(unchanged(stop));
    }
    // The instances of I13 come first: the hash-consing built the graph the
    // rules then rewrote, and every entry is checked against the graph of the
    // last complete round.
    let witness: Vec<RuleInstance> = common
        .iter()
        .chain(best_witness.iter())
        .map(|instance| instance.canonicalized(&best))
        .collect();
    Ok(Outcome {
        candidate: extracted.region,
        rewritten: true,
        stop,
        witness,
        metrics: extracted.metrics,
        stats: best_stats,
    })
}
