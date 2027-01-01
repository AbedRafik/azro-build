//! The `int` profile of a function, decided in one place (AZ-0207): the
//! sites, their obligations, the decision on a site and the message of its
//! fault.
//!
//! A site is an `ifloor_div`, an `imod`, an `iadd`, an `isub`, an `imul` or
//! an `ineg`, the unary minus read as the difference `0 - x`. Its obligation
//! is that no path faults there: a divisor of zero, a result outside the
//! range of `int`. The `requires` clauses of the function are the
//! hypotheses of every path, as they are of its `ensures` clauses (the
//! decision (567), D6). A path on which the kernel certifies the fault, and
//! for which an assignment of the parameters satisfies every fact, is a
//! VIOLATION at the position of the instruction. When no fact bounds a
//! parameter the fault sits at the bounds of `int`, or at their neighbours:
//! the search of the assignment takes its candidates there, and the kernel
//! certifies the fault of the value the parameter takes at a bound (D3).
//!
//! A `raise` of an arithmetic code that a path reaches is the fault of the
//! instruction its guard stands for, at the position of the raise: the path
//! that reaches the raise of a guard is the fault, never a discharge of it.
//! The `RaiseValue` of an explicit `raise` and the other codes are never
//! arithmetic. The guards of the run time stay: a call the proof does not
//! cover may still reach them.
//!
//! [`crate::dataflow`] decides first what the intervals can; what they leave
//! open comes here.

use azro_ir::{
    BinaryOp, ErrorCode, Function, Instruction, Op, Terminator, Type as IrType, UnaryOp,
};
use azro_verify_kernel::{Expr, Level, Prop, add, eq, le, lt, mul, sub};

use crate::cfg::Cfg;
use crate::dataflow::{self, State};
use crate::ordinary::{OrdinaryInput, OrdinaryOptions};
use crate::paths::{self, Path, Site, SiteKind, Summary, Sym};
use crate::synth::{Proof, Prover, Witness, witness};
use crate::vocabulary::{Diagnostic, Evidence, Finding, Limit, Outcome, Property};

/// Whether an instruction is a site of the `int` profile, and of which kind.
pub(crate) fn site_kind(instr: &Instruction) -> Option<SiteKind> {
    match &instr.op {
        Op::Binary {
            op: BinaryOp::IFloorDiv | BinaryOp::IMod,
            ..
        } => Some(SiteKind::Division),
        Op::Binary {
            op: BinaryOp::IAdd | BinaryOp::ISub | BinaryOp::IMul,
            ..
        }
        | Op::Unary {
            op: UnaryOp::INeg, ..
        } => Some(SiteKind::Arithmetic),
        _ => None,
    }
}

/// Records on the path the site an instruction is: the operation the
/// obligation reads and the symbolic operands.
pub(crate) fn push_site(
    summary: &mut Summary,
    path: &Path,
    block: usize,
    index: usize,
    instr: &Instruction,
) {
    let Some(kind) = site_kind(instr) else {
        return;
    };
    let (op, lhs, rhs) = match &instr.op {
        Op::Binary { op, lhs, rhs, .. } => (*op, path.sym(lhs), path.sym(rhs)),
        // The unary minus is the difference `0 - x`.
        Op::Unary { operand, .. } => (BinaryOp::ISub, Sym::Int(Expr::Int(0)), path.sym(operand)),
        _ => return,
    };
    summary.sites.push(Site {
        block,
        index,
        kind,
        op,
        lhs,
        rhs,
        path: path.clone(),
    });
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
pub(crate) fn division(
    state: &State,
    instr: &Instruction,
    name: &str,
    findings: &mut Vec<Finding>,
) -> bool {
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
pub(crate) fn arithmetic(
    state: &State,
    instr: &Instruction,
    name: &str,
    findings: &mut Vec<Finding>,
) -> bool {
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

/// The codes of a `raise` that is the fault of an arithmetic instruction:
/// codes 1 to 4 of the run time.
pub(crate) fn is_arithmetic_code(code: ErrorCode) -> bool {
    matches!(
        code,
        ErrorCode::DivByZero
            | ErrorCode::IntDivOverflow
            | ErrorCode::ModByZero
            | ErrorCode::IntModOverflow
    )
}

/// Whether a block of the function ends on a `raise` of an arithmetic code.
pub(crate) fn has_arithmetic_raise(function: &Function) -> bool {
    function.blocks.iter().any(|b| {
        matches!(
            &b.term,
            Terminator::Raise { code, .. } if is_arithmetic_code(*code)
        )
    })
}

/// The fault a `raise` of an arithmetic code names: the code of the
/// verification and the text of the run time.
fn raised_fault(code: ErrorCode) -> (&'static str, &'static str) {
    match code {
        ErrorCode::DivByZero => ("AZ-V-DIV-ZERO", "division by zero"),
        ErrorCode::ModByZero => ("AZ-V-DIV-ZERO", "modulo by zero"),
        ErrorCode::IntDivOverflow => ("AZ-V-INT-OVERFLOW", "integer division overflow"),
        ErrorCode::IntModOverflow => ("AZ-V-INT-OVERFLOW", "integer modulo overflow"),
        _ => unreachable!("a raise of an arithmetic code"),
    }
}

/// What the path summary decides for a site on one path.
enum Decision {
    Proven(Vec<Evidence>),
    /// The fault `what`; its code is read from the goal certified. `case`
    /// names the case of a hypothesis under which the fault was certified,
    /// when the site was decided under its cases.
    Violation(Box<Proof>, Witness, &'static str, Option<String>),
    Unknown(Limit),
}

/// Decides with the path summary and the kernel the sites that the intervals
/// left open (`refine`), and the `raise` terminators of arithmetic codes the
/// paths reach. `input` carries the names of the parameters as the program
/// writes them and the hypotheses of every path.
pub(crate) fn decide(
    function: &Function,
    refine: &[(usize, usize)],
    options: &OrdinaryOptions,
    name: &str,
    input: &OrdinaryInput<'_>,
) -> Vec<Finding> {
    let types: Vec<IrType> = function.params.iter().map(|p| p.ty.clone()).collect();
    // The names of the parameters as the program writes them; those of the
    // IR when the analysis has none.
    let names: Vec<String> = if input.names.is_empty() {
        function
            .params
            .iter()
            .map(|p| p.name.as_str().to_owned())
            .collect()
    } else {
        input.names.to_vec()
    };
    let mut prover = Prover::new(options.steps, None);
    let summary = paths::summarize(function, input.hypotheses, &mut prover, options.path_steps);
    let mut findings = raises(&summary, name, &types, &names);
    let loops = after_cycles(&Cfg::of(function));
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
                .map(|site| under_the_cases(site, kind, &types, &mut prover, &names))
                .collect();
            combine(decisions, &names)
        };
        findings.push(Finding::new(name, Property::Int, position, outcome));
    }
    findings
}

/// The `raise` terminators of arithmetic codes the paths reach: a fault at
/// the position of the raise when every decision of the path is determined
/// and an assignment of the parameters satisfies its facts; UNKNOWN
/// otherwise, never PROVEN by silence.
fn raises(summary: &Summary, name: &str, types: &[IrType], names: &[String]) -> Vec<Finding> {
    summary
        .raises
        .iter()
        .map(|raised| {
            let outcome = if raised.path.undetermined > 0 {
                Outcome::Unknown {
                    limit: Limit::Reachability,
                }
            } else {
                match witness(&raised.path.facts, types) {
                    Some(assignment) => {
                        let (code, what) = raised_fault(raised.code);
                        Outcome::Violation {
                            diagnostic: Diagnostic::new(
                                code,
                                format!(
                                    "{what}: {} reaches the raise of the guard",
                                    assignment.representative_path(names)
                                ),
                            ),
                        }
                    }
                    None => Outcome::Unknown {
                        limit: Limit::Reachability,
                    },
                }
            };
            Finding::new(name, Property::Int, Some(raised.position), outcome)
        })
        .collect()
}

/// The blocks on a cycle or reached from one: when a path summary dropped
/// paths, those blocks were seen on the first iteration only.
fn after_cycles(cfg: &Cfg) -> Vec<bool> {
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

/// Decides a site on one path: the kernel under the facts of the path
/// certifies the fault, then proves the obligation; what neither settles
/// goes to the bounds of `int`.
fn decide_site(site: &Site, kind: SiteKind, types: &[IrType], prover: &mut Prover) -> Decision {
    let ctx = site.path.check_ctx();
    let proof = |prover: &mut Prover, goal: Prop| prover.prove(&goal, &ctx);
    match kind {
        SiteKind::Division => {
            let Sym::Int(d) = &site.rhs else {
                return tainted(&site.rhs);
            };
            let what = match site.op {
                BinaryOp::IMod => "modulo by zero",
                _ => "division by zero",
            };
            if let Ok(zero) = proof(prover, eq(d.clone(), Expr::Int(0))) {
                return reachable(zero, eq(d.clone(), Expr::Int(0)), &site.path, types, what);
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
                    return reachable(too_large, overflow, &site.path, types, "integer overflow");
                }
            }
            let (low, high) = (
                proof(prover, le(min, expression.clone())),
                proof(prover, le(expression.clone(), max)),
            );
            if !matches!((&low, &high), (Ok(_), Ok(_)))
                && let Some(violation) = at_the_bounds(&expression, &site.path, types, prover)
            {
                return violation;
            }
            match (low, high) {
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
fn reachable(
    proof: Proof,
    fact: Prop,
    path: &Path,
    types: &[IrType],
    what: &'static str,
) -> Decision {
    if path.undetermined > 0 {
        return Decision::Unknown(Limit::Reachability);
    }
    let mut facts = path.facts.clone();
    facts.push(fact);
    match witness(&facts, types) {
        Some(assignment) => Decision::Violation(Box::new(proof), assignment, what, None),
        None => Decision::Unknown(Limit::Reachability),
    }
}

/// The candidates of a parameter at the bounds of `int`: the greatest and
/// the smallest, then their neighbours, in the order of the search.
const BOUNDS: [i64; 4] = [i64::MAX, i64::MIN, i64::MAX - 1, i64::MIN + 1];

/// The fault of an expression at the bounds of `int` (D3, completed by the
/// decision (570)): when the facts of the path bound no parameter, the
/// fault sits at the smallest or the greatest int, or at their neighbours.
/// An expression that reads two parameters is grounded at each pair of
/// bounds of the two, sixteen at most; then each parameter takes a bound in
/// turn, the others the value 0. When the kernel certifies the fault of the
/// value so obtained, and an assignment of the parameters at those values
/// satisfies every fact of the path, the fault is a violation. A parameter
/// more than two keeps the second rule alone: a limit by name.
fn at_the_bounds(
    expression: &Expr,
    path: &Path,
    types: &[IrType],
    prover: &mut Prover,
) -> Option<Decision> {
    let read = levels(expression);
    let int_params: Vec<bool> = types.iter().map(|t| *t == IrType::Int).collect();
    if let [first, _] = read.as_slice() {
        for &left in &BOUNDS {
            for &right in &BOUNDS {
                let value_of = |l: Level| if l == *first { left } else { right };
                if let Some(violation) = at_a_grounding(
                    expression,
                    &read,
                    path,
                    types,
                    prover,
                    &int_params,
                    value_of,
                ) {
                    return Some(violation);
                }
            }
        }
    }
    for &level in &read {
        for bound in BOUNDS {
            let value_of = |l: Level| if l == level { bound } else { 0 };
            if let Some(violation) = at_a_grounding(
                expression,
                &read,
                path,
                types,
                prover,
                &int_params,
                value_of,
            ) {
                return Some(violation);
            }
        }
    }
    None
}

/// The fault of the expression grounded under `value_of`: the kernel
/// certifies it, and an assignment of the parameters at those values
/// satisfies every fact of the path.
fn at_a_grounding(
    expression: &Expr,
    read: &[Level],
    path: &Path,
    types: &[IrType],
    prover: &mut Prover,
    int_params: &[bool],
    value_of: impl Fn(Level) -> i64 + Copy,
) -> Option<Decision> {
    let grounded = substitute(expression, value_of);
    let ctx = path.check_ctx();
    for fault in [
        lt(Expr::Int(i64::MAX), grounded.clone()),
        lt(grounded.clone(), Expr::Int(i64::MIN)),
    ] {
        let Ok(proof) = prover.prove(&fault, &ctx) else {
            continue;
        };
        let mut pinned = path.clone();
        for &l in read {
            pinned.add_fact(eq(Expr::Var(l), Expr::Int(value_of(l))), int_params);
        }
        if let violation @ Decision::Violation(..) =
            reachable(proof, fault, &pinned, types, "integer overflow")
        {
            return Some(violation);
        }
    }
    None
}

/// The two sides of a hypothesis `a != b` over the integers: the encoding
/// of the elaboration, `a <= b -> a < b`, read back. Its two cases are
/// `b < a` and `a < b`.
fn disequality(fact: &Prop) -> Option<(Expr, Expr)> {
    if let Prop::Implies(low, high) = fact
        && let Prop::Le(a, b) = low.as_ref()
        && let Prop::Lt(c, d) = high.as_ref()
        && a == c
        && b == d
    {
        Some(((**a).clone(), (**b).clone()))
    } else {
        None
    }
}

/// Decides a site under the cases of a hypothesis of its path (the decision
/// (570)): a `requires y != 0` is two hypotheses, `0 < y` and `y < 0`, and a
/// site whose obligation reads a parameter of the disequality is decided
/// once under each — PROVEN only when both cases are proven, a VIOLATION
/// when the kernel certifies the fault in either, and the message names the
/// case. Without such a hypothesis the site is decided as it stands.
fn under_the_cases(
    site: &Site,
    kind: SiteKind,
    types: &[IrType],
    prover: &mut Prover,
    names: &[String],
) -> Decision {
    let read_of = |value: &Sym| match value {
        Sym::Int(e) => levels(e),
        Sym::Bool(_) | Sym::Tainted(_) => Vec::new(),
    };
    let read: Vec<Level> = match kind {
        SiteKind::Division => read_of(&site.rhs),
        SiteKind::Arithmetic => [read_of(&site.lhs), read_of(&site.rhs)].concat(),
    };
    let sides = |(a, b): &(Expr, Expr)| [levels(a), levels(b)].concat();
    let Some((a, b)) = site.path.facts.iter().find_map(|fact| {
        disequality(fact).filter(|pair| sides(pair).iter().any(|l| read.contains(l)))
    }) else {
        return decide_site(site, kind, types, prover);
    };
    let cases = [
        (
            lt(b.clone(), a.clone()),
            format!("{} < {}", show(&b, names), show(&a, names)),
        ),
        (
            lt(a.clone(), b.clone()),
            format!("{} < {}", show(&a, names), show(&b, names)),
        ),
    ];
    let int_params: Vec<bool> = types.iter().map(|t| *t == IrType::Int).collect();
    let mut evidence: Vec<Evidence> = Vec::new();
    let mut unknown: Option<Limit> = None;
    for (case, named) in cases {
        let mut cased = site.clone();
        cased.path.add_fact(case, &int_params);
        match in_case(decide_site(&cased, kind, types, prover), Some(named)) {
            violation @ Decision::Violation(..) => return violation,
            Decision::Proven(parts) => evidence.extend(parts),
            Decision::Unknown(limit) => unknown = Some(limit),
        }
    }
    match unknown {
        Some(limit) => Decision::Unknown(limit),
        None => Decision::Proven(evidence),
    }
}

/// A decision under a case: a violation names it.
fn in_case(decision: Decision, case: Option<String>) -> Decision {
    match decision {
        Decision::Violation(proof, assignment, what, _) => {
            Decision::Violation(proof, assignment, what, case)
        }
        other => other,
    }
}

/// An expression as a message reads it, with the names of the parameters.
fn show(e: &Expr, names: &[String]) -> String {
    match e {
        Expr::Int(v) => v.to_string(),
        Expr::Bool(b) => b.to_string(),
        Expr::Var(l) => names
            .get(*l as usize)
            .cloned()
            .unwrap_or_else(|| format!("parameter of index {l}")),
        Expr::Neg(a) => format!("-{}", show(a, names)),
        Expr::Not(a) => format!("not {}", show(a, names)),
        Expr::Add(a, b) => format!("{} + {}", show(a, names), show(b, names)),
        Expr::Sub(a, b) => format!("{} - {}", show(a, names), show(b, names)),
        Expr::Mul(a, b) => format!("{} * {}", show(a, names), show(b, names)),
        Expr::And(a, b) => format!("{} and {}", show(a, names), show(b, names)),
        Expr::Or(a, b) => format!("{} or {}", show(a, names), show(b, names)),
    }
}

/// The expression with its parameters replaced by their values under
/// `value_of`.
fn substitute(e: &Expr, value_of: impl Fn(Level) -> i64 + Copy) -> Expr {
    match e {
        Expr::Int(_) | Expr::Bool(_) => e.clone(),
        Expr::Var(l) => Expr::Int(value_of(*l)),
        Expr::Neg(a) => Expr::Neg(Box::new(substitute(a, value_of))),
        Expr::Not(a) => Expr::Not(Box::new(substitute(a, value_of))),
        Expr::Add(a, b) => Expr::Add(
            Box::new(substitute(a, value_of)),
            Box::new(substitute(b, value_of)),
        ),
        Expr::Sub(a, b) => Expr::Sub(
            Box::new(substitute(a, value_of)),
            Box::new(substitute(b, value_of)),
        ),
        Expr::Mul(a, b) => Expr::Mul(
            Box::new(substitute(a, value_of)),
            Box::new(substitute(b, value_of)),
        ),
        Expr::And(a, b) => Expr::And(
            Box::new(substitute(a, value_of)),
            Box::new(substitute(b, value_of)),
        ),
        Expr::Or(a, b) => Expr::Or(
            Box::new(substitute(a, value_of)),
            Box::new(substitute(b, value_of)),
        ),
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

/// The levels of the parameters an expression reads, each once.
fn levels(e: &Expr) -> Vec<Level> {
    fn walk(e: &Expr, read: &mut Vec<Level>) {
        match e {
            Expr::Int(_) | Expr::Bool(_) => {}
            Expr::Var(l) => {
                if !read.contains(l) {
                    read.push(*l);
                }
            }
            Expr::Neg(a) | Expr::Not(a) => walk(a, read),
            Expr::Add(a, b)
            | Expr::Sub(a, b)
            | Expr::Mul(a, b)
            | Expr::And(a, b)
            | Expr::Or(a, b) => {
                walk(a, read);
                walk(b, read);
            }
        }
    }
    let mut read = Vec::new();
    walk(e, &mut read);
    read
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
/// the parameters as the program writes them: a number of the path is a
/// choice of the analysis, never a value of the program.
fn combine(decisions: Vec<Decision>, names: &[String]) -> Outcome {
    for decision in &decisions {
        if let Decision::Violation(proof, assignment, what, case) = decision {
            let code = match &proof.goal {
                Prop::Lt(_, _) => "AZ-V-INT-OVERFLOW",
                _ => "AZ-V-DIV-ZERO",
            };
            let Evidence::Certificate { digest, via, .. } = &proof.evidence else {
                return Outcome::Unknown {
                    limit: Limit::Kernel("the certificate has no digest".to_owned()),
                };
            };
            let under = match case {
                Some(case) => format!(", under the case `{case}`"),
                None => String::new(),
            };
            return Outcome::Violation {
                diagnostic: Diagnostic::new(
                    code,
                    format!(
                        "{what}: {} reaches the instruction; certificate {digest} ({via}) checked by the kernel{under}",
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
