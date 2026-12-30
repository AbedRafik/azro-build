//! The e-graph pass of the Verified Optimization Layer (AZ-0093, third
//! part): the crate `azro-egraph` behind the [`Pass`] trait, as an untrusted
//! component of the layer.
//!
//! The pass cuts every block into regions of the forms that never raise of
//! the bounded subset of the Typed IR ([`azro_egraph::term`]). A region is a
//! run of consecutive instructions that each lower to a node of the subset
//! without adding an instruction to the block: the three constants, `truthy`,
//! `ineg`, `bnot`, `b2i`, `fneg`, the arithmetic and comparison operators the
//! crate shares with the IR, a shift whose count is a constant of at most 63
//! defined anywhere in the function, `ifloor_div` and `imod` whose divisor is
//! a constant of the same region other than 0 and -1, `fdiv` whose divisor is
//! a constant of the same region other than `0.0` and `-0.0`, and `ipow`
//! whose exponent is a constant of at least 0. Any other instruction ends the
//! region before it; the pass records it in its claims with the reason.
//!
//! # The witness, and why nothing is installed today
//!
//! The pass runs the search ([`rewrite`]) on each region and reports in its
//! claims the rule instances of the witness of the crate, by family, and the
//! reason the search stopped. A candidate of a region enters the module only
//! through [`apply`], the gate of the crate, which installs it only behind a
//! [`ValidationRecord`] of the authority `azro-verify-kernel` that accepts
//! exactly that input and that candidate. The layer has no producer of that
//! record yet: the registry of axioms of the kernel is empty (decision D-13),
//! so the checker cannot validate a witness. The pass hands the gate no
//! record: every region it rewrote comes back unchanged and its claim says
//! `rewritten`, `applied` false, `refusal` `no-validation-record`. The pass
//! fails closed: it never installs a candidate on its own.
//!
//! # The binding to the rule table
//!
//! The contract names the rule table it was written for in its `version`:
//! `1.0.0+azro-egraph-rules.<version>.<digest>`, where the digest is
//! [`Egraph::rule_table_digest`], the SHA-256 of the version and of the
//! table the crate holds. The pass compares the two at every run
//! ([`Egraph::table_is_bound`]); when the crate changes its table, no region
//! is searched until the contract is written again, so every evidence
//! record, which carries the digest of the contract, names one rule table.

use std::collections::HashMap;

use azro_egraph::gate::apply;
use azro_egraph::pass::{Limits as SearchLimits, Outcome, Policy, StopReason, rewrite};
use azro_egraph::rules::{Abort, RULE_TABLE_VERSION, RuleInstance, table};
use azro_egraph::term::{BinOp, Float, Node, Region, ShiftOp, Ty, UnOp};
use azro_egraph::{PASS_VERSION, Refusal, ValidationRecord, Verdict};
use azro_ir::{
    BinaryOp, Block, Function, Instruction, Module, Op, SourceLoc, Type, UnaryOp, ValueId,
};

use crate::contract::{Context, Limits};
use crate::json::Json;
use crate::passes::{Pass, PassOutput};
use crate::sha256::sha256_hex;

/// The version of the witness of the pass, as the claims name it.
pub const WITNESS_VERSION: &str = "azro-egraph-witness/1";

/// The strategy of the contract: the claims carry a witness the checker replays.
const STRATEGY: &str = "certificate";

/// The rule table the contract names: the version of the pass, then the
/// version and the digest of the rule table of the crate.
pub const BOUND_VERSION: &str =
    "1.0.0+azro-egraph-rules.2.1bb79e44c0737c9f259917c3bc6282c0afc41e432d8bb63243fadfa6ea6924d8";

/// The refusal of a rewritten region while the pass has no record of the
/// authority to hand to the gate of the crate.
const NO_RECORD: &str = "no-validation-record";

/// The pass `azro.egraph`: equality saturation over the regions of the forms
/// that never raise, behind the gate of the crate.
///
/// The pass is an untrusted component: everything it says is in its claims.
/// It installs a candidate only through [`apply`], with the record of the
/// authority for exactly that input and that candidate.
#[derive(Clone, Copy, Debug)]
pub struct Egraph {
    /// The limits of the search.
    search: SearchLimits,
}

impl Default for Egraph {
    fn default() -> Self {
        Self::new()
    }
}

impl Egraph {
    /// The bytes of the contract of the pass.
    pub const CONTRACT: &'static str = include_str!("../../contracts/egraph.json");

    /// The pass under the limits proposed by the crate
    /// (`SearchLimits::PROPOSED`).
    #[must_use]
    pub const fn new() -> Self {
        Self {
            search: SearchLimits::PROPOSED,
        }
    }

    /// The pass under other limits of the search. The memory stays bounded by
    /// the limit the contract declares. A limit of time makes the candidate
    /// of a region depend on the machine: set none unless a test needs it.
    #[must_use]
    pub const fn with_search_limits(search: SearchLimits) -> Self {
        Self { search }
    }

    /// The digest of the rule table the crate holds: the SHA-256 of the
    /// version and of the table.
    #[must_use]
    pub fn rule_table_digest() -> String {
        sha256_hex(format!("azro-egraph-rules/{RULE_TABLE_VERSION}\n{:?}", table()).as_bytes())
    }

    /// The version of the contract that names the rule table the crate holds.
    #[must_use]
    pub fn bound_version() -> String {
        format!(
            "1.0.0+azro-egraph-rules.{RULE_TABLE_VERSION}.{}",
            Self::rule_table_digest()
        )
    }

    /// Whether the contract of the pass names the rule table the crate holds.
    #[must_use]
    pub fn table_is_bound() -> bool {
        Self::new().contract().version() == Self::bound_version()
    }

    /// The limits of the search: those of the pass, the memory under the
    /// limit the contract declares.
    fn search_limits(&self, limits: &Limits) -> SearchLimits {
        let mut search = self.search;
        if let Some(memory) = limits.get("pass_memory_bytes")
            && memory > 0
        {
            search.max_memory_bytes = search.max_memory_bytes.min(memory as usize);
        }
        search
    }
}

impl Pass for Egraph {
    fn run(&self, input: &Module, context: &Context, limits: &Limits) -> PassOutput {
        let search = self.search_limits(limits);
        let bound = Self::table_is_bound();
        let mut blocks = Vec::new();
        let mut candidate: Option<Module> = None;
        let mut rewritten = 0usize;
        let mut installed = 0usize;
        let mut instances = 0usize;
        for (function_index, function) in input.functions.iter().enumerate() {
            let values = Values::of(function);
            let fresh = fresh_prefix(function);
            for (block_index, block) in function.blocks.iter().enumerate() {
                // No record of the authority exists in the layer (see the
                // module documentation): the pass hands none to the gate.
                let (entries, edits) = search_block(block, &values, &fresh, &search, bound, None);
                if !edits.is_empty() {
                    // The edits of a block, the last first: every index is an
                    // index of the block as it was read.
                    let module = candidate.get_or_insert_with(|| input.clone());
                    let target = &mut module.functions[function_index].blocks[block_index].instrs;
                    for edit in edits.iter().rev() {
                        target.splice(
                            edit.start..edit.start + edit.count,
                            edit.instructions.iter().cloned(),
                        );
                    }
                }
                for entry in &entries {
                    if entry.get("status").and_then(Json::as_str) == Some("rewritten") {
                        rewritten += 1;
                        instances += entry
                            .get("instances")
                            .and_then(Json::as_array)
                            .map_or(0, <[Json]>::len);
                    }
                    if entry.get("applied").and_then(Json::as_bool) == Some(true) {
                        installed += 1;
                    }
                }
                blocks.push(Json::object(vec![
                    ("function", Json::Int(function_index as i64)),
                    ("block", Json::Int(block_index as i64)),
                    ("regions", Json::Array(entries)),
                ]));
            }
        }
        let claims = Json::object(vec![
            ("strategy", Json::string(STRATEGY)),
            ("context_digest", Json::string(context.digest())),
            ("required_facts", Json::Array(Vec::new())),
            ("assumptions", Json::Array(Vec::new())),
            (
                "witness",
                Json::object(vec![
                    ("version", Json::string(WITNESS_VERSION)),
                    (
                        "rule_table_version",
                        Json::Int(i64::from(RULE_TABLE_VERSION)),
                    ),
                    ("rule_table_digest", Json::string(Self::rule_table_digest())),
                    ("rule_table_bound", Json::Bool(bound)),
                    ("crate_version", Json::string(PASS_VERSION)),
                    ("module", Json::string(input.name.clone())),
                    ("regions_rewritten", Json::Int(rewritten as i64)),
                    ("regions_installed", Json::Int(installed as i64)),
                    ("instances", Json::Int(instances as i64)),
                    ("blocks", Json::Array(blocks)),
                ]),
            ),
        ]);
        PassOutput {
            candidate: candidate.unwrap_or_else(|| input.clone()),
            claims,
        }
    }

    fn contract_bytes(&self) -> &[u8] {
        Self::CONTRACT.as_bytes()
    }
}

/// The instructions that replace the original instructions
/// `start..start + count` of a block.
struct Edit {
    start: usize,
    count: usize,
    instructions: Vec<Instruction>,
}

/// Cuts one block into regions and searches each one. Returns the claim of
/// each entry (a region or an instruction outside the subset) and the edits
/// of the regions whose candidate the gate of the crate installed.
fn search_block<'a>(
    block: &'a Block,
    values: &'a Values<'a>,
    fresh: &str,
    search: &SearchLimits,
    bound: bool,
    record: Option<&ValidationRecord>,
) -> (Vec<Json>, Vec<Edit>) {
    let mut entries = Vec::new();
    let mut edits = Vec::new();
    let mut builder: Option<Builder<'a>> = None;
    let mut index = 0usize;
    while index < block.instrs.len() {
        if builder.is_none() {
            builder = Some(Builder::new(values, index));
        }
        let current = builder.as_mut().expect("a builder was set above");
        if let Err(outside) = current.lower(&block.instrs[index]) {
            let builder = builder.take().expect("a region is under construction");
            flush(
                builder,
                fresh,
                search,
                bound,
                record,
                &mut entries,
                &mut edits,
            );
            entries.push(Json::object(vec![
                ("index", Json::Int(index as i64)),
                ("status", Json::string("outside")),
                ("reason", Json::string(outside.kind)),
                ("detail", Json::string(outside.detail)),
            ]));
        }
        index += 1;
    }
    if let Some(builder) = builder.take() {
        flush(
            builder,
            fresh,
            search,
            bound,
            record,
            &mut entries,
            &mut edits,
        );
    }
    (entries, edits)
}

/// Searches one region under construction and records what became of it.
fn flush(
    builder: Builder<'_>,
    fresh: &str,
    search: &SearchLimits,
    bound: bool,
    record: Option<&ValidationRecord>,
    entries: &mut Vec<Json>,
    edits: &mut Vec<Edit>,
) {
    // The fresh names of the region carry the index of its first
    // instruction: two regions of a function never write the same name.
    let prefix = format!("{fresh}r{}", builder.start);
    if let Some((entry, edit)) = finish(builder, &prefix, search, bound, record) {
        entries.push(entry);
        edits.extend(edit);
    }
}

/// Searches one region: the claim of the region, and the edit of its
/// candidate when the gate of the crate installed it. `None` for a region
/// without original instruction.
fn finish(
    builder: Builder<'_>,
    prefix: &str,
    search: &SearchLimits,
    bound: bool,
    record: Option<&ValidationRecord>,
) -> Option<(Json, Option<Edit>)> {
    let Builder {
        region,
        names,
        locs,
        input_names,
        count,
        start,
        ..
    } = builder;
    if count == 0 {
        return None;
    }
    let (status, refusal, instances, stop, edit) = if !bound {
        // The contract names another rule table: nothing is searched.
        (
            "not-searched",
            Some(Json::string("rule-table-unbound")),
            Vec::new(),
            Json::Null,
            None,
        )
    } else {
        match rewrite(&region, search, &Policy::PROPOSED) {
            // An error of the crate: a limit of zero, or a region the crate
            // refuses. The region stays as it is.
            Err(error) => (
                "failed",
                Some(Json::string(error.to_string())),
                Vec::new(),
                Json::Null,
                None,
            ),
            Ok(outcome) => {
                let stop = stop_json(&outcome.stop);
                if !outcome.rewritten {
                    ("unchanged", None, Vec::new(), stop, None)
                } else {
                    // The candidate is untrusted: it enters the block only
                    // through the gate of the crate.
                    let installed = match record {
                        None => Err(NO_RECORD),
                        Some(record) => install(
                            &region,
                            &outcome,
                            record,
                            &input_names,
                            &names,
                            &locs,
                            prefix,
                        ),
                    };
                    match installed {
                        Ok(instructions) => (
                            "rewritten",
                            None,
                            outcome.witness,
                            stop,
                            Some(Edit {
                                start,
                                count,
                                instructions,
                            }),
                        ),
                        Err(code) => (
                            "rewritten",
                            Some(Json::string(code)),
                            outcome.witness,
                            stop,
                            None,
                        ),
                    }
                }
            }
        }
    };
    let entry = Json::object(vec![
        ("start", Json::Int(start as i64)),
        ("count", Json::Int(count as i64)),
        ("status", Json::string(status)),
        ("applied", Json::Bool(edit.is_some())),
        ("stop", stop),
        (
            "instances",
            Json::Array(instances.iter().map(instance_json).collect()),
        ),
        ("refusal", refusal.unwrap_or(Json::Null)),
    ]);
    Some((entry, edit))
}

/// Installs the candidate of a region through the gate of the crate: only a
/// record of the authority that accepts exactly this input and this
/// candidate lets the candidate into the block.
fn install(
    region: &Region,
    outcome: &Outcome,
    record: &ValidationRecord,
    input_names: &[&str],
    names: &[Option<&str>],
    locs: &[Option<&SourceLoc>],
    prefix: &str,
) -> Result<Vec<Instruction>, &'static str> {
    let decision = apply(region, outcome, record);
    if !decision.installed {
        return Err(match decision.refusal {
            Some(Refusal::Verdict(Verdict::Pass)) => "record-pass",
            Some(Refusal::Verdict(Verdict::Fail)) => "record-verdict-fail",
            Some(Refusal::Verdict(Verdict::Inconclusive)) => "record-verdict-inconclusive",
            Some(Refusal::Checker) => "record-checker",
            Some(Refusal::PassVersion) => "record-pass-version",
            Some(Refusal::RuleTableVersion) => "record-rule-table-version",
            Some(Refusal::Input) => "record-input",
            Some(Refusal::Candidate) => "record-candidate",
            None => "record-refused",
        });
    }
    emit(
        &outcome.candidate,
        &region.roots,
        input_names,
        names,
        locs,
        prefix,
    )
}

/// The claim of the reason the search stopped.
fn stop_json(stop: &StopReason) -> Json {
    let (reason, rounds) = match stop {
        StopReason::Saturated { rounds } => ("saturated", Some(i64::from(*rounds))),
        StopReason::RoundsExhausted { rounds } => ("rounds-exhausted", Some(i64::from(*rounds))),
        StopReason::Limit(Abort::Nodes) => ("limit-nodes", None),
        StopReason::Limit(Abort::Memory) => ("limit-memory", None),
        StopReason::Limit(Abort::Time) => ("limit-time", None),
    };
    Json::object(vec![
        ("reason", Json::string(reason)),
        ("rounds", rounds.map_or(Json::Null, Json::Int)),
    ])
}

/// The claim of one rule instance of the witness of the crate. The e-nodes
/// are written as the crate names them: a reading for the checker, not a
/// value it checks today.
fn instance_json(instance: &RuleInstance) -> Json {
    let RuleInstance {
        rule,
        matched,
        built,
    } = instance;
    Json::object(vec![
        ("rule", Json::string(format!("{rule:?}"))),
        ("family", Json::string(rule.source())),
        (
            "matched",
            Json::Array(
                matched
                    .iter()
                    .map(|node| Json::string(format!("{node:?}")))
                    .collect(),
            ),
        ),
        (
            "built",
            built
                .as_ref()
                .map_or(Json::Null, |node| Json::string(format!("{node:?}"))),
        ),
    ])
}

/// The `const.int` instructions the written instructions need for a shift
/// count or an exponent, by value.
struct Constants<'a> {
    /// The name of an instruction of the candidate that holds the value.
    names: HashMap<i64, String>,
    /// The location of the first original instruction of the region.
    first: &'a SourceLoc,
}

impl Constants<'_> {
    fn declare(&mut self, value: i64, name: String) {
        self.names.entry(value).or_insert(name);
    }

    /// The value that holds `value`: an instruction of the candidate, or a
    /// constant the pass writes before the instruction.
    fn materialize(&mut self, value: i64, out: &mut Vec<Instruction>, prefix: &str) -> ValueId {
        if let Some(name) = self.names.get(&value) {
            return ValueId::new(name.clone());
        }
        let fresh = format!("{prefix}c{value:x}");
        self.names.insert(value, fresh.clone());
        out.push(Instruction {
            result: Some(ValueId::new(fresh.clone())),
            ty: None,
            op: Op::ConstInt(value),
            loc: copy_loc(self.first),
        });
        ValueId::new(fresh)
    }
}

/// Writes a candidate region back as instructions. Every instruction whose
/// value is a root keeps its original name and location; an intermediate
/// value gets a fresh name and the location of the first original
/// instruction of the region, so the module invents no location. `root-is-input` when the value of a root is an input of the region: the Typed
/// IR of slice 0 has no copy instruction.
fn emit(
    candidate: &Region,
    input_roots: &[usize],
    input_names: &[&str],
    names: &[Option<&str>],
    locs: &[Option<&SourceLoc>],
    prefix: &str,
) -> Result<Vec<Instruction>, &'static str> {
    let count = candidate.instrs.len();
    let first = locs.iter().flatten().next().copied().ok_or("no-location")?;
    let mut name: Vec<Option<String>> = vec![None; count];
    let mut loc: Vec<&SourceLoc> = vec![first; count];
    for (root, original) in candidate.roots.iter().zip(input_roots) {
        if matches!(candidate.instrs[*root], Node::Input(_)) {
            return Err("root-is-input");
        }
        name[*root] = names[*original].map(str::to_owned);
        loc[*root] = locs[*original].ok_or("no-location")?;
    }
    let mut used = vec![false; count];
    for node in &candidate.instrs {
        for child in node.children().into_iter().flatten() {
            used[child] = true;
        }
    }
    let mut constants = Constants {
        names: HashMap::new(),
        first,
    };
    let mut types: Vec<Ty> = Vec::with_capacity(count);
    let mut out = Vec::new();
    for index in 0..count {
        let node = candidate.instrs[index];
        types.push(node_ty(node, &types, &candidate.inputs).ok_or("untyped")?);
        // An input of the region is a value defined outside the region.
        if let Node::Input(input) = node {
            let external = input_names.get(input as usize).ok_or("unknown-input")?;
            name[index] = Some((*external).to_owned());
        }
        if let Node::ConstInt(value) = node
            && let Some(known) = &name[index]
        {
            constants.declare(value, known.clone());
        }
        if name[index].is_none() && used[index] {
            name[index] = Some(format!("{prefix}t{index}"));
        }
        let Some(current) = name[index].clone() else {
            continue;
        };
        let operand =
            |at: usize| ValueId::new(name[at].clone().expect("a used instruction has a name"));
        let result = ValueId::new(current);
        let (op, result_ty) = match node {
            Node::ConstInt(value) => (Op::ConstInt(value), None),
            Node::ConstBool(value) => (Op::ConstBool(value), None),
            Node::ConstFloat(value) => (Op::ConstFloat(value.get()), None),
            Node::Input(_) => continue,
            Node::Unary {
                op: UnOp::Truthy,
                operand: at,
            } => (
                Op::Truthy {
                    operand: operand(at),
                },
                Some(Type::Bool),
            ),
            Node::Unary { op, operand: at } => (
                Op::Unary {
                    op: ir_un_op(op),
                    operand: operand(at),
                },
                Some(ir_type(types[index])),
            ),
            Node::Binary { op, lhs, rhs } => (
                Op::Binary {
                    op: ir_bin_op(op),
                    lhs: operand(lhs),
                    rhs: operand(rhs),
                },
                Some(ir_type(types[index])),
            ),
            Node::Shift {
                op,
                operand: at,
                count,
            } => (
                Op::Binary {
                    op: if matches!(op, ShiftOp::Left) {
                        BinaryOp::IShl
                    } else {
                        BinaryOp::IShr
                    },
                    lhs: operand(at),
                    rhs: constants.materialize(i64::from(count), &mut out, prefix),
                },
                Some(Type::Int),
            ),
            Node::IPow { base, exponent } => (
                Op::Binary {
                    op: BinaryOp::IPow,
                    lhs: operand(base),
                    rhs: constants.materialize(
                        i64::try_from(exponent).map_err(|_| "exponent-too-large")?,
                        &mut out,
                        prefix,
                    ),
                },
                Some(Type::Int),
            ),
        };
        out.push(Instruction {
            result: Some(result),
            ty: result_ty,
            op,
            loc: copy_loc(loc[index]),
        });
    }
    Ok(out)
}

/// The type of a node of a candidate, from the types of its operands.
fn node_ty(node: Node<usize>, types: &[Ty], inputs: &[Ty]) -> Option<Ty> {
    match node {
        Node::ConstInt(_) | Node::Shift { .. } | Node::IPow { .. } => Some(Ty::Int),
        Node::ConstBool(_) => Some(Ty::Bool),
        Node::ConstFloat(_) => Some(Ty::Float),
        Node::Input(input) => inputs.get(input as usize).copied(),
        Node::Unary { op, operand } => op.result_ty(types.get(operand).copied()?),
        Node::Binary { op, lhs, rhs } => {
            op.result_ty(types.get(lhs).copied()?, types.get(rhs).copied()?)
        }
    }
}

/// A copy of a location, field by field.
fn copy_loc(loc: &SourceLoc) -> SourceLoc {
    SourceLoc::new(loc.line, loc.column)
}

/// Why an instruction stays outside the regions of a block.
#[derive(Debug)]
struct Outside {
    /// The kind of the reason: `op`, `no-result`, `operand-type`,
    /// `shift-count`, `divisor` or `exponent`.
    kind: &'static str,
    /// The detail: the operator, or the name of the value.
    detail: String,
}

fn outside(kind: &'static str, detail: impl Into<String>) -> Outside {
    Outside {
        kind,
        detail: detail.into(),
    }
}

/// The types of the values of a function in the subset, and the integer
/// constants they hold.
struct Values<'a> {
    types: HashMap<&'a str, Ty>,
    ints: HashMap<&'a str, i64>,
}

impl<'a> Values<'a> {
    fn of(function: &'a Function) -> Self {
        let mut values = Self {
            types: HashMap::new(),
            ints: HashMap::new(),
        };
        for param in &function.params {
            values.declare(&param.name, &param.ty);
        }
        for param in function.blocks.iter().flat_map(|block| &block.params) {
            values.declare(&param.name, &param.ty);
        }
        for block in &function.blocks {
            for instruction in &block.instrs {
                let Some(result) = &instruction.result else {
                    continue;
                };
                let ty = match &instruction.op {
                    Op::ConstInt(value) => {
                        values.ints.entry(result.as_str()).or_insert(*value);
                        Some(Ty::Int)
                    }
                    Op::ConstBool(_) => Some(Ty::Bool),
                    Op::ConstFloat(_) => Some(Ty::Float),
                    _ => instruction.ty.as_ref().and_then(subset_ty),
                };
                if let Some(ty) = ty {
                    values.types.entry(result.as_str()).or_insert(ty);
                }
            }
        }
        values
    }

    fn declare(&mut self, name: &'a ValueId, ty: &Type) {
        if let Some(ty) = subset_ty(ty) {
            self.types.entry(name.as_str()).or_insert(ty);
        }
    }

    fn int_const(&self, name: &str) -> Option<i64> {
        self.ints.get(name).copied()
    }
}

/// The start of the fresh names of a function: no name of the function starts
/// with it.
fn fresh_prefix(function: &Function) -> String {
    let names = || {
        function
            .params
            .iter()
            .map(|param| &param.name)
            .chain(function.blocks.iter().flat_map(|block| {
                block.params.iter().map(|param| &param.name).chain(
                    block
                        .instrs
                        .iter()
                        .filter_map(|instruction| instruction.result.as_ref()),
                )
            }))
    };
    let mut prefix = "egraph".to_owned();
    while names().any(|name| name.as_str().starts_with(prefix.as_str())) {
        prefix = format!("e{prefix}");
    }
    prefix
}

/// One region of a block under construction.
struct Builder<'a> {
    values: &'a Values<'a>,
    region: Region,
    /// The result of each original instruction, by region index; `None`
    /// for an input.
    names: Vec<Option<&'a str>>,
    /// The location of each original instruction, by region index.
    locs: Vec<Option<&'a SourceLoc>>,
    /// The external value of each input of the region, by input index.
    input_names: Vec<&'a str>,
    /// The region index of the input of each external value.
    inputs_of: HashMap<&'a str, usize>,
    /// The region index of the definition of each value of the region.
    defined: HashMap<&'a str, usize>,
    /// The number of original instructions.
    count: usize,
    /// The index of the first original instruction in the block.
    start: usize,
}

impl<'a> Builder<'a> {
    fn new(values: &'a Values<'a>, start: usize) -> Self {
        Self {
            values,
            region: Region {
                inputs: Vec::new(),
                instrs: Vec::new(),
                roots: Vec::new(),
            },
            names: Vec::new(),
            locs: Vec::new(),
            input_names: Vec::new(),
            inputs_of: HashMap::new(),
            defined: HashMap::new(),
            count: 0,
            start,
        }
    }

    /// Adds one instruction of the block to the region, or says why it
    /// stays outside: nothing of it stays in the region.
    fn lower(&mut self, instruction: &'a Instruction) -> Result<(), Outside> {
        let Some(result) = &instruction.result else {
            return Err(outside("no-result", short(&instruction.op)));
        };
        let marks = (self.region.inputs.len(), self.region.instrs.len());
        let node = self.node(instruction).inspect_err(|_outside| {
            let (inputs, instrs) = marks;
            self.region.inputs.truncate(inputs);
            self.input_names.truncate(inputs);
            self.region.instrs.truncate(instrs);
            self.names.truncate(instrs);
            self.locs.truncate(instrs);
            self.inputs_of.retain(|_, at| *at >= instrs);
        })?;
        let at = self.region.instrs.len();
        self.region.instrs.push(node);
        self.names.push(Some(result.as_str()));
        self.locs.push(Some(&instruction.loc));
        self.defined.insert(result.as_str(), at);
        self.region.roots.push(at);
        self.count += 1;
        Ok(())
    }

    /// The node of one instruction of the subset, or why it stays outside.
    fn node(&mut self, instruction: &'a Instruction) -> Result<Node<usize>, Outside> {
        Ok(match &instruction.op {
            Op::ConstInt(value) => Node::ConstInt(*value),
            Op::ConstBool(value) => Node::ConstBool(*value),
            Op::ConstFloat(value) => Node::ConstFloat(Float::of(*value)),
            Op::Truthy { operand } => {
                let operand = self
                    .operand(operand)
                    .ok_or_else(|| outside("operand-type", operand.as_str()))?;
                Node::Unary {
                    op: UnOp::Truthy,
                    operand,
                }
            }
            Op::Unary { op, operand } => {
                let op = un_op(op).ok_or_else(|| outside("op", format!("{op:?}")))?;
                let operand = self
                    .operand(operand)
                    .ok_or_else(|| outside("operand-type", operand.as_str()))?;
                Node::Unary { op, operand }
            }
            Op::Binary { op, lhs, rhs } => {
                let lhs = self
                    .operand(lhs)
                    .ok_or_else(|| outside("operand-type", lhs.as_str()))?;
                match op {
                    BinaryOp::IShl | BinaryOp::IShr => {
                        // The count is a constant of at most 63, defined anywhere in the function.
                        let count = self
                            .values
                            .int_const(rhs.as_str())
                            .filter(|count| (0..=63).contains(count))
                            .ok_or_else(|| outside("shift-count", rhs.as_str()))?;
                        Node::Shift {
                            op: if matches!(op, BinaryOp::IShl) {
                                ShiftOp::Left
                            } else {
                                ShiftOp::Right
                            },
                            operand: lhs,
                            count: count as u32,
                        }
                    }
                    BinaryOp::IFloorDiv | BinaryOp::IMod => {
                        // The divisor is a constant of this region, other than 0 and -1.
                        let rhs = self
                            .divisor_int(rhs.as_str())
                            .ok_or_else(|| outside("divisor", rhs.as_str()))?;
                        Node::Binary {
                            op: if matches!(op, BinaryOp::IFloorDiv) {
                                BinOp::IFloorDiv
                            } else {
                                BinOp::IMod
                            },
                            lhs,
                            rhs,
                        }
                    }
                    BinaryOp::FDiv => {
                        let rhs = self
                            .divisor_float(rhs.as_str())
                            .ok_or_else(|| outside("divisor", rhs.as_str()))?;
                        Node::Binary {
                            op: BinOp::FDiv,
                            lhs,
                            rhs,
                        }
                    }
                    BinaryOp::IPow => {
                        // The exponent is a constant of at least 0.
                        let exponent = self
                            .values
                            .int_const(rhs.as_str())
                            .filter(|exponent| *exponent >= 0)
                            .ok_or_else(|| outside("exponent", rhs.as_str()))?;
                        Node::IPow {
                            base: lhs,
                            exponent: exponent as u64,
                        }
                    }
                    _ => {
                        let op = bin_op(op).ok_or_else(|| outside("op", format!("{op:?}")))?;
                        let rhs = self
                            .operand(rhs)
                            .ok_or_else(|| outside("operand-type", rhs.as_str()))?;
                        Node::Binary { op, lhs, rhs }
                    }
                }
            }
            _ => return Err(outside("op", short(&instruction.op))),
        })
    }

    /// The region index of the operand of a node: its definition in the
    /// region, or an input of the region. `None` for a value outside the subset.
    fn operand(&mut self, value: &'a ValueId) -> Option<usize> {
        if let Some(&at) = self.defined.get(value.as_str()) {
            return Some(at);
        }
        if let Some(&at) = self.inputs_of.get(value.as_str()) {
            return Some(at);
        }
        let ty = *self.values.types.get(value.as_str())?;
        let input = u32::try_from(self.region.inputs.len()).ok()?;
        let at = self.region.instrs.len();
        self.region.inputs.push(ty);
        self.input_names.push(value.as_str());
        self.region.instrs.push(Node::Input(input));
        self.names.push(None);
        self.locs.push(None);
        self.inputs_of.insert(value.as_str(), at);
        Some(at)
    }

    /// The region index of a constant divisor other than 0 and -1.
    fn divisor_int(&self, name: &str) -> Option<usize> {
        let at = *self.defined.get(name)?;
        matches!(self.region.instrs[at], Node::ConstInt(divisor) if divisor != 0 && divisor != -1)
            .then_some(at)
    }

    /// The region index of a constant divisor other than `0.0` and `-0.0`.
    fn divisor_float(&self, name: &str) -> Option<usize> {
        let at = *self.defined.get(name)?;
        matches!(self.region.instrs[at], Node::ConstFloat(divisor) if !divisor.is_zero_divisor())
            .then_some(at)
    }
}

/// The operator of an instruction, short enough for a claim.
fn short(op: &Op) -> String {
    format!("{op:?}").chars().take(120).collect()
}

fn subset_ty(ty: &Type) -> Option<Ty> {
    match ty {
        Type::Int => Some(Ty::Int),
        Type::Float => Some(Ty::Float),
        Type::Bool => Some(Ty::Bool),
        _ => None,
    }
}

fn ir_type(ty: Ty) -> Type {
    match ty {
        Ty::Int => Type::Int,
        Ty::Bool => Type::Bool,
        Ty::Float => Type::Float,
    }
}

fn un_op(op: &UnaryOp) -> Option<UnOp> {
    Some(match op {
        UnaryOp::INeg => UnOp::INeg,
        UnaryOp::BNot => UnOp::BNot,
        UnaryOp::B2I => UnOp::B2I,
        UnaryOp::FNeg => UnOp::FNeg,
        UnaryOp::I2F | UnaryOp::FSqrt => return None,
    })
}

fn ir_un_op(op: UnOp) -> UnaryOp {
    match op {
        UnOp::INeg => UnaryOp::INeg,
        UnOp::BNot => UnaryOp::BNot,
        UnOp::B2I => UnaryOp::B2I,
        UnOp::FNeg => UnaryOp::FNeg,
        UnOp::Truthy => unreachable!("truthy is written as its own instruction"),
    }
}

fn bin_op(op: &BinaryOp) -> Option<BinOp> {
    Some(match op {
        BinaryOp::IAdd => BinOp::IAdd,
        BinaryOp::ISub => BinOp::ISub,
        BinaryOp::IMul => BinOp::IMul,
        BinaryOp::BAnd => BinOp::BAnd,
        BinaryOp::BOr => BinOp::BOr,
        BinaryOp::BXor => BinOp::BXor,
        BinaryOp::BEq => BinOp::BEq,
        BinaryOp::BNe => BinOp::BNe,
        BinaryOp::IFloorDiv => BinOp::IFloorDiv,
        BinaryOp::IMod => BinOp::IMod,
        BinaryOp::FAdd => BinOp::FAdd,
        BinaryOp::FSub => BinOp::FSub,
        BinaryOp::FMul => BinOp::FMul,
        BinaryOp::FDiv => BinOp::FDiv,
        BinaryOp::IEq => BinOp::IEq,
        BinaryOp::INe => BinOp::INe,
        BinaryOp::ILt => BinOp::ILt,
        BinaryOp::ILe => BinOp::ILe,
        BinaryOp::IGt => BinOp::IGt,
        BinaryOp::IGe => BinOp::IGe,
        BinaryOp::FEq => BinOp::FEq,
        BinaryOp::FNe => BinOp::FNe,
        BinaryOp::FLt => BinOp::FLt,
        BinaryOp::FLe => BinOp::FLe,
        BinaryOp::FGt => BinOp::FGt,
        BinaryOp::FGe => BinOp::FGe,
        _ => return None,
    })
}

fn ir_bin_op(op: BinOp) -> BinaryOp {
    match op {
        BinOp::IAdd => BinaryOp::IAdd,
        BinOp::ISub => BinaryOp::ISub,
        BinOp::IMul => BinaryOp::IMul,
        BinOp::BAnd => BinaryOp::BAnd,
        BinOp::BOr => BinaryOp::BOr,
        BinOp::BXor => BinaryOp::BXor,
        BinOp::BEq => BinaryOp::BEq,
        BinOp::BNe => BinaryOp::BNe,
        BinOp::IFloorDiv => BinaryOp::IFloorDiv,
        BinOp::IMod => BinaryOp::IMod,
        BinOp::FAdd => BinaryOp::FAdd,
        BinOp::FSub => BinaryOp::FSub,
        BinOp::FMul => BinaryOp::FMul,
        BinOp::FDiv => BinaryOp::FDiv,
        BinOp::IEq => BinaryOp::IEq,
        BinOp::INe => BinaryOp::INe,
        BinOp::ILt => BinaryOp::ILt,
        BinOp::ILe => BinaryOp::ILe,
        BinOp::IGt => BinaryOp::IGt,
        BinOp::IGe => BinaryOp::IGe,
        BinOp::FEq => BinaryOp::FEq,
        BinOp::FNe => BinaryOp::FNe,
        BinOp::FLt => BinaryOp::FLt,
        BinOp::FLe => BinaryOp::FLe,
        BinOp::FGt => BinaryOp::FGt,
        BinOp::FGe => BinaryOp::FGe,
    }
}

#[cfg(test)]
mod tests {
    use azro_ir::{Label, Terminator};

    use super::*;

    fn value(name: &str) -> ValueId {
        ValueId::new(name.to_owned())
    }

    fn loc() -> SourceLoc {
        SourceLoc::new(1, 1)
    }

    fn instruction(result: Option<&str>, ty: Option<Type>, op: Op) -> Instruction {
        Instruction {
            result: result.map(value),
            ty,
            op,
            loc: loc(),
        }
    }

    fn add_zero() -> Block {
        Block {
            label: Label::new("entry".to_owned()),
            params: Vec::new(),
            instrs: vec![
                instruction(Some("1"), None, Op::ConstInt(0)),
                instruction(
                    Some("2"),
                    Some(Type::Int),
                    Op::Binary {
                        op: BinaryOp::IAdd,
                        lhs: value("a"),
                        rhs: value("1"),
                    },
                ),
            ],
            term: Terminator::Ret {
                value: Some(value("2")),
                loc: loc(),
            },
        }
    }

    fn folded() -> Vec<Instruction> {
        vec![
            instruction(Some("1"), None, Op::ConstInt(3)),
            instruction(Some("2"), None, Op::ConstInt(4)),
            instruction(
                Some("3"),
                Some(Type::Int),
                Op::Binary {
                    op: BinaryOp::IAdd,
                    lhs: value("1"),
                    rhs: value("2"),
                },
            ),
        ]
    }

    /// What one lowered region gave: whether the search rewrote, and the
    /// instructions of its candidate.
    struct Searched {
        rewritten: bool,
        written: Result<Vec<Instruction>, &'static str>,
    }

    /// Lowers the instructions as the pass does, searches, and writes the
    /// candidate back, all in one scope.
    fn searched(instrs: &[Instruction], ints: &[(&str, i64)]) -> Searched {
        let values = Values {
            types: HashMap::from([("a", Ty::Int)]),
            ints: ints.iter().copied().collect(),
        };
        let mut builder = Builder::new(&values, 0);
        for instruction in instrs {
            builder.lower(instruction).expect("the instruction lowers");
        }
        let Builder {
            region,
            names,
            locs,
            ..
        } = builder;
        let outcome =
            rewrite(&region, &SearchLimits::PROPOSED, &Policy::PROPOSED).expect("the search runs");
        Searched {
            rewritten: outcome.rewritten,
            written: emit(
                &outcome.candidate,
                &region.roots,
                &["a"],
                &names,
                &locs,
                "x",
            ),
        }
    }

    #[test]
    fn bound_version_is_pinned() {
        assert_eq!(Egraph::rule_table_digest().len(), 64);
        assert_eq!(
            Egraph::bound_version(),
            BOUND_VERSION,
            "the pinned rule table"
        );
    }

    #[test]
    fn an_unbound_rule_table_searches_nothing() {
        let values = Values {
            types: HashMap::from([("a", Ty::Int)]),
            ints: HashMap::new(),
        };
        let block = add_zero();
        let (entries, edits) =
            search_block(&block, &values, "e", &SearchLimits::PROPOSED, false, None);
        assert_eq!(
            entries[0].get("status").and_then(Json::as_str),
            Some("not-searched")
        );
        assert_eq!(
            entries[0].get("refusal").and_then(Json::as_str),
            Some("rule-table-unbound")
        );
        assert!(edits.is_empty());
    }

    #[test]
    fn a_root_whose_value_is_an_input_is_not_written() {
        let searched = searched(&add_zero().instrs, &[("1", 0)]);
        assert!(searched.rewritten, "a + 0 is a");
        assert_eq!(searched.written, Err("root-is-input"));
    }

    #[test]
    fn a_folded_region_is_written_with_its_original_names() {
        let searched = searched(&folded(), &[("1", 3), ("2", 4)]);
        assert!(searched.rewritten, "3 + 4 is 7");
        let written = searched.written.expect("the candidate is written");
        assert_eq!(written.len(), 3, "the three values keep an instruction");
        let Instruction {
            result: Some(name),
            op: Op::ConstInt(7),
            ..
        } = &written[2]
        else {
            panic!("the third value is the constant 7");
        };
        assert_eq!(name.as_str(), "3");
    }
}
