//! The automatic analyses of a function, the `int` profile (item 3 of the
//! brief): at every site — a division, a modulo, a sum, a difference, a
//! product, a unary minus — the divisor is nonzero and the result does not
//! wrap. This module walks the blocks; the sites, their obligations, the
//! decision and the message live in [`crate::arithmetic`] (AZ-0207).
//!
//! Two passes decide a site, and neither can fail. The interval analysis of
//! [`crate::dataflow`] runs first: it covers every path at once and needs no
//! certificate, so a divisor whose interval excludes 0, or a result whose
//! mathematical range stays within `int`, is PROVEN by analysis. A site
//! that the intervals do not decide goes to the path summary
//! ([`crate::paths`]): on each path that reaches it, the kernel is asked for
//! a certificate that the divisor is positive, or negative, or that the
//! result is bounded; every path must answer for a PROVEN.
//!
//! A VIOLATION needs more than an interval equal to 0. It needs a
//! certificate, checked by the kernel, that on a path the divisor is 0 (or
//! that the result leaves the range of `int`), and a concrete assignment of
//! the parameters that satisfies every fact of that path: the proof that the
//! path is taken. Without the assignment the site is UNKNOWN.

use std::collections::HashMap;

use azro_ir::{Function, SourceLoc};
use azro_verify_kernel::Prop;

use crate::arithmetic;
use crate::cfg::Cfg;
use crate::dataflow;
use crate::vocabulary::{Finding, Limit, Outcome, Property};

/// The default budget of kernel checks for the refinement of one function.
pub const DEFAULT_STEPS: u64 = 200_000;
/// The default budget of blocks entered by the path summary.
pub const DEFAULT_PATH_STEPS: usize = 4_096;

/// The budgets of the automatic analyses of one function.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct OrdinaryOptions {
    /// The largest number of candidates given to the kernel.
    pub steps: u64,
    /// The largest number of blocks the path summary enters.
    pub path_steps: usize,
}

impl Default for OrdinaryOptions {
    fn default() -> Self {
        OrdinaryOptions {
            steps: DEFAULT_STEPS,
            path_steps: DEFAULT_PATH_STEPS,
        }
    }
}

/// What the ordinary analysis reads of a function beside its IR.
#[derive(Default)]
pub struct OrdinaryInput<'a> {
    /// The names of the parameters as the program writes them, by index;
    /// the names of the IR serve when the analysis has none.
    pub names: &'a [String],
    /// The `requires` clauses of the function as propositions: the
    /// hypotheses of every path (AZ-0207), as of its `ensures` clauses.
    pub hypotheses: &'a [Prop],
}

/// The findings of the automatic analyses of a function, with the default
/// budgets. The function is never modified and the analysis never fails.
pub fn analyze_ordinary(function: &Function) -> Vec<Finding> {
    analyze_ordinary_with(function, &OrdinaryOptions::default())
}

/// The findings of the automatic analyses of a function, with explicit
/// budgets. Beyond a budget a site is UNKNOWN.
pub fn analyze_ordinary_with(function: &Function, options: &OrdinaryOptions) -> Vec<Finding> {
    analyze_ordinary_in(function, options, &OrdinaryInput::default())
}

/// The findings of the automatic analyses of a function, with explicit
/// budgets and what it reads beside the IR: the names of the parameters as
/// the program writes them and the `requires` clauses as hypotheses of
/// every path.
pub fn analyze_ordinary_in(
    function: &Function,
    options: &OrdinaryOptions,
    input: &OrdinaryInput<'_>,
) -> Vec<Finding> {
    let name = function.name.to_string();
    let cfg = Cfg::of(function);
    let mut findings: Vec<Finding> = Vec::new();
    let mut refine: Vec<(usize, usize)> = Vec::new();
    let max_rounds = cfg.block_count + 2;
    let fixpoint = dataflow::forward_fixpoint(
        &cfg,
        dataflow::entry_state(),
        max_rounds,
        |b, state| dataflow::transfer_block(&function.blocks[b], state),
        dataflow::flow,
    );
    match fixpoint {
        Ok(states) => {
            for b in 0..cfg.block_count {
                let mut state = states[b].clone();
                for (index, instr) in function.blocks[b].instrs.iter().enumerate() {
                    if let Some(kind) = arithmetic::site_kind(instr) {
                        let decided = match kind {
                            crate::paths::SiteKind::Division => {
                                arithmetic::division(&state, instr, &name, &mut findings)
                            }
                            crate::paths::SiteKind::Arithmetic => {
                                arithmetic::arithmetic(&state, instr, &name, &mut findings)
                            }
                        };
                        if !decided {
                            refine.push((b, index));
                        }
                    }
                    state = dataflow::apply(&state, instr);
                }
            }
        }
        Err(reached) => {
            for instr in function.blocks.iter().flat_map(|b| b.instrs.iter()) {
                if arithmetic::site_kind(instr).is_some() {
                    findings.push(Finding::unknown(
                        &name,
                        Property::Int,
                        Some(instr.loc),
                        Limit::Budget(format!(
                            "rounds of the interval analysis: the states still change after {} rounds",
                            reached.rounds
                        )),
                    ));
                }
            }
        }
    }
    // A site the intervals left open, or a `raise` of an arithmetic code
    // the function holds: the path summary decides.
    if !refine.is_empty() || arithmetic::has_arithmetic_raise(function) {
        findings.extend(arithmetic::decide(function, &refine, options, &name, input));
    }
    merge(findings)
}

/// Keeps one finding per property and position: the worst outcome.
fn merge(findings: Vec<Finding>) -> Vec<Finding> {
    let rank = |outcome: &Outcome| match outcome {
        Outcome::Violation { .. } => 0,
        Outcome::Unknown { .. } => 1,
        Outcome::Proven { .. } => 2,
        Outcome::NotApplicable { .. } => 3,
    };
    let mut worst: HashMap<(Property, Option<String>), Finding> = HashMap::new();
    for finding in findings {
        let key = (finding.property, finding.position.map(|p| p.to_string()));
        let keep = match worst.get(&key) {
            None => true,
            Some(current) => rank(&finding.outcome) < rank(&current.outcome),
        };
        if keep {
            worst.insert(key, finding);
        }
    }
    let mut kept: Vec<Finding> = worst.into_values().collect();
    kept.sort_by_key(|f| (f.property.name(), f.position.map(position_key)));
    kept
}

/// The line and the column of a position, for the order of the findings.
fn position_key(position: SourceLoc) -> (u32, u32) {
    (position.line, position.column)
}
