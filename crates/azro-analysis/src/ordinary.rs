//! The automatic analyses of an ordinary function (item 3 of the brief):
//! at every `ifloor_div` and `imod` the divisor is a nonzero constant on
//! every path, and at every `iadd`, `isub` and `imul` (with a constant
//! operand) the result does not wrap.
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

use azro_ir::{BinaryOp, Function, Instruction, Op, SourceLoc, Type as IrType};
use azro_verify_kernel::{Expr, Prop, add, eq, le, lt, mul, sub};

use crate::cfg::Cfg;
use crate::dataflow::{self, State};
use crate::paths::{self, Site, SiteKind, Sym};
use crate::synth::{Proof, Prover, Witness, witness};
use crate::vocabulary::{Diagnostic, Evidence, Finding, Limit, Outcome, Property};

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

/// The findings of the automatic analyses of a function, with the default
/// budgets. The function is never modified and the analysis never fails.
pub fn analyze_ordinary(function: &Function) -> Vec<Finding> {
    analyze_ordinary_with(function, &OrdinaryOptions::default())
}

/// The findings of the automatic analyses of a function, with explicit
/// budgets. Beyond a budget a site is UNKNOWN.
pub fn analyze_ordinary_with(function: &Function, options: &OrdinaryOptions) -> Vec<Finding> {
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
                    if let Some(kind) = site_kind(instr) {
                        let decided = match kind {
                            SiteKind::Division => division(&state, instr, &name, &mut findings),
                            SiteKind::Arithmetic => arithmetic(&state, instr, &name, &mut findings),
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
                if site_kind(instr).is_some() {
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
    if !refine.is_empty() {
        refine_sites(function, &refine, options, &name, &mut findings);
    }
    merge(findings)
}

/// Whether an instruction is a site of the automatic analyses.
fn site_kind(instr: &Instruction) -> Option<SiteKind> {
    if let Op::Binary { op, .. } = &instr.op {
        return match op {
            BinaryOp::IFloorDiv | BinaryOp::IMod => Some(SiteKind::Division),
            BinaryOp::IAdd | BinaryOp::ISub | BinaryOp::IMul => Some(SiteKind::Arithmetic),
            _ => None,
        };
    }
    None
}

fn operands(instr: &Instruction) -> Option<(&azro_ir::ValueId, &azro_ir::ValueId)> {
    match &instr.op {
        Op::Binary { lhs, rhs, .. } => Some((lhs, rhs)),
        _ => None,
    }
}

/// Decides a division with the intervals. Returns whether the site is
/// decided; a divisor equal to 0 is left to the path summary, which alone
/// can establish a violation.
fn division(state: &State, instr: &Instruction, name: &str, findings: &mut Vec<Finding>) -> bool {
    let divisor = operands(instr).and_then(|(_, rhs)| dataflow::lookup(state, rhs));
    let Some(divisor) = divisor else {
        return false;
    };
    if divisor.constant_value() == Some(0) {
        return false;
    }
    if divisor.contains(0) {
        return false;
    }
    findings.push(Finding::by_analysis(
        name,
        Property::Int,
        Some(instr.loc),
        "interval analysis",
        format!(
            "the divisor is within {} on every path, which excludes 0",
            divisor.describe()
        ),
    ));
    true
}

/// Decides a sum, a difference or a product with the intervals.
fn arithmetic(state: &State, instr: &Instruction, name: &str, findings: &mut Vec<Finding>) -> bool {
    let Some(((lhs, rhs), Op::Binary { op, .. })) = operands(instr).map(|o| (o, &instr.op)) else {
        return false;
    };
    let (Some(a), Some(b)) = (dataflow::lookup(state, lhs), dataflow::lookup(state, rhs)) else {
        return false;
    };
    let Some((lo, hi)) = dataflow::arith_range(*op, a, b) else {
        return false;
    };
    let (min, max) = (i128::from(i64::MIN), i128::from(i64::MAX));
    if lo >= min && hi <= max {
        findings.push(Finding::by_analysis(
            name,
            Property::Int,
            Some(instr.loc),
            "interval analysis",
            format!(
                "the mathematical result is within [{lo}, {hi}] on every path, inside the range of int"
            ),
        ));
        return true;
    }
    false
}

/// What the path summary decides for a site on one path.
enum Decision {
    Proven(Vec<Evidence>),
    Violation(Box<Proof>, Witness),
    Unknown(Limit),
}

/// Refines the sites that the intervals did not decide with the path
/// summary and the kernel.
/// The blocks on a cycle or reached from one: when a path summary dropped
/// paths, those blocks were seen on the first iteration only.
fn after_cycles(cfg: &crate::cfg::Cfg) -> Vec<bool> {
    let mut seen = cfg.on_cycle.clone();
    let mut stack: Vec<usize> = (0..cfg.block_count).filter(|&b| seen[b]).collect();
    while let Some(b) = stack.pop() {
        for &s in cfg.successors(b) {
            if !seen[s] {
                seen[s] = true;
                stack.push(s);
            }
        }
    }
    seen
}

fn refine_sites(
    function: &Function,
    refine: &[(usize, usize)],
    options: &OrdinaryOptions,
    name: &str,
    findings: &mut Vec<Finding>,
) {
    let types: Vec<IrType> = function.params.iter().map(|p| p.ty.clone()).collect();
    // The names of the parameters as the analysis knows them: those of the
    // IR function, which the translation derives from the names of the program.
    let names: Vec<String> = function
        .params
        .iter()
        .map(|p| p.name.as_str().to_owned())
        .collect();
    let mut prover = Prover::new(options.steps, None);
    let summary = paths::summarize(function, &[], &mut prover, options.path_steps);
    let loops = after_cycles(&crate::cfg::Cfg::of(function));
    for &(block, index) in refine {
        let in_loop = summary.dropped > 0 && loops[block];
        let instr = &function.blocks[block].instrs[index];
        let position = Some(instr.loc);
        let kind = site_kind(instr).unwrap_or(SiteKind::Division);
        let sites: Vec<&Site> = summary
            .sites
            .iter()
            .filter(|s| s.block == block && s.index == index)
            .collect();
        let outcome = if in_loop {
            Outcome::Unknown {
                limit: Limit::AbsentInvariant(paths::LOOP.to_owned()),
            }
        } else if sites.is_empty() {
            if summary.complete && summary.dropped == 0 {
                Outcome::Proven {
                    evidence: Evidence::Vacuous {
                        detail: "no path from the entry reaches the instruction".to_owned(),
                    },
                }
            } else {
                Outcome::Unknown {
                    limit: summary.budget_limit(),
                }
            }
        } else {
            let decisions: Vec<Decision> = sites
                .iter()
                .map(|site| decide_site(site, kind, &types, &mut prover))
                .collect();
            combine(decisions, &names)
        };
        findings.push(Finding::new(name, Property::Int, position, outcome));
    }
}

/// Decides a site on one path.
fn decide_site(site: &Site, kind: SiteKind, types: &[IrType], prover: &mut Prover) -> Decision {
    let ctx = site.path.check_ctx();
    let proof = |prover: &mut Prover, goal: Prop| prover.prove(&goal, &ctx);
    match kind {
        SiteKind::Division => {
            let Sym::Int(d) = &site.rhs else {
                return tainted(&site.rhs);
            };
            if let Ok(zero) = proof(prover, eq(d.clone(), Expr::Int(0))) {
                return reachable(zero, eq(d.clone(), Expr::Int(0)), &site.path, types);
            }
            let (positive, negative) = (
                proof(prover, lt(Expr::Int(0), d.clone())),
                proof(prover, lt(d.clone(), Expr::Int(0))),
            );
            match (positive, negative) {
                (Ok(p), _) | (_, Ok(p)) => Decision::Proven(vec![p.evidence]),
                (Err(a), Err(b)) => Decision::Unknown(first_limit(a, b)),
            }
        }
        SiteKind::Arithmetic => {
            let (Sym::Int(a), Sym::Int(b)) = (&site.lhs, &site.rhs) else {
                return match (&site.lhs, &site.rhs) {
                    (Sym::Tainted(why), _) | (_, Sym::Tainted(why)) => {
                        tainted(&Sym::Tainted(why.clone()))
                    }
                    _ => Decision::Unknown(Limit::Unsupported(
                        "an operand that is not an integer".to_owned(),
                    )),
                };
            };
            let expression = match site.op {
                BinaryOp::IAdd => add(a.clone(), b.clone()),
                BinaryOp::ISub => sub(a.clone(), b.clone()),
                BinaryOp::IMul if !has_vars(a) || !has_vars(b) => mul(a.clone(), b.clone()),
                _ => {
                    return Decision::Unknown(Limit::Nonlinear);
                }
            };
            let (min, max) = (Expr::Int(i64::MIN), Expr::Int(i64::MAX));
            for overflow in [
                lt(max.clone(), expression.clone()),
                lt(expression.clone(), min.clone()),
            ] {
                if let Ok(too_large) = proof(prover, overflow.clone()) {
                    return reachable(too_large, overflow, &site.path, types);
                }
            }
            match (
                proof(prover, le(min, expression.clone())),
                proof(prover, le(expression, max)),
            ) {
                (Ok(low), Ok(high)) => Decision::Proven(vec![low.evidence, high.evidence]),
                (Err(a), Err(b)) => Decision::Unknown(first_limit(a, b)),
                (Err(limit), _) | (_, Err(limit)) => Decision::Unknown(limit),
            }
        }
    }
}

fn tainted(value: &Sym) -> Decision {
    match value {
        Sym::Tainted(why) => Decision::Unknown(paths::taint_limit(why)),
        Sym::Int(_) | Sym::Bool(_) => Decision::Unknown(Limit::Unsupported(
            "an operand outside the fragment".to_owned(),
        )),
    }
}

/// Whether a path where the kernel certified a fact is reachable: every
/// decision of the path must be determined, and an assignment of the
/// parameters must satisfy every fact of the path together with the fact
/// certified.
fn reachable(proof: Proof, fact: Prop, path: &paths::Path, types: &[IrType]) -> Decision {
    if path.undetermined > 0 {
        return Decision::Unknown(Limit::Reachability);
    }
    let mut facts = path.facts.clone();
    facts.push(fact);
    match witness(&facts, types) {
        Some(assignment) => Decision::Violation(Box::new(proof), assignment),
        None => Decision::Unknown(Limit::Reachability),
    }
}

/// The limit that stopped the strategies first, the budget before the
/// others.
fn first_limit(a: Limit, b: Limit) -> Limit {
    match (&a, &b) {
        (Limit::Budget(_), _) | (_, Limit::Budget(_)) => {
            Limit::Budget("steps of the synthesis".to_owned())
        }
        _ => a,
    }
}

/// Combines the decisions of the paths that reach a site: one violation is
/// a violation, one unknown is an unknown, and every path must be proven
/// for a proof. A violation names its path as a representative path of the
/// analysis, by [`Witness::representative_path`] with `names`, the names of
/// the parameters of the IR function: a number of the path is a choice of
/// the analysis, never a value of the program.
fn combine(decisions: Vec<Decision>, names: &[String]) -> Outcome {
    for decision in &decisions {
        if let Decision::Violation(proof, assignment) = decision {
            let (code, what) = match &proof.goal {
                Prop::Lt(_, _) => ("AZ-V-INT-OVERFLOW", "integer overflow"),
                _ => ("AZ-V-DIV-ZERO", "division by zero"),
            };
            let Evidence::Certificate { digest, via, .. } = &proof.evidence else {
                return Outcome::Unknown {
                    limit: Limit::Kernel("the certificate has no digest".to_owned()),
                };
            };
            return Outcome::Violation {
                diagnostic: Diagnostic::new(
                    code,
                    format!(
                        "{what}: {} reaches the instruction; certificate {digest} ({via}) checked by the kernel",
                        assignment.representative_path(names),
                    ),
                ),
            };
        }
    }
    for decision in &decisions {
        if let Decision::Unknown(limit) = decision {
            return Outcome::Unknown {
                limit: limit.clone(),
            };
        }
    }
    let evidence: Vec<Evidence> = decisions
        .iter()
        .filter_map(|d| match d {
            Decision::Proven(parts) => Some(parts.clone()),
            _ => None,
        })
        .flatten()
        .collect();
    Outcome::Proven {
        evidence: Evidence::Set(evidence),
    }
}

/// Whether an expression has a variable.
fn has_vars(e: &Expr) -> bool {
    match e {
        Expr::Int(_) | Expr::Bool(_) => false,
        Expr::Var(_) => true,
        Expr::Neg(a) | Expr::Not(a) => has_vars(a),
        Expr::Add(a, b) | Expr::Sub(a, b) | Expr::Mul(a, b) | Expr::And(a, b) | Expr::Or(a, b) => {
            has_vars(a) || has_vars(b)
        }
    }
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
