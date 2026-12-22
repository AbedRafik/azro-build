//! The extraction: one e-node chosen in every class, and the region the
//! chosen e-nodes form.
//!
//! The choice follows the comparison order of section 8 of the research of
//! AZ-0052: the estimated runtime first, with a penalty on register pressure
//! above the registers of the target; then the size of the code, which may
//! not grow by more than the declared share when the runtime improves. The
//! subset has no load and no store, so its memory traffic is the spill that
//! the penalty approximates; the compilation cost is counted by the pass and
//! bounded by its limits.
//!
//! The choice is greedy: a class takes the e-node of least cost, the cost of
//! an e-node being its own cost plus the cost of the class of each operand.
//! The result is exact for the cost of a tree; when two uses share a class,
//! the greedy count charges the class twice and the result is an
//! approximation, which the first version accepts.

use crate::egraph::{EGraph, Id, NodeId};
use crate::term::{BinOp, Instr, Node, Region};

/// The cost model: the estimated cost of an instruction and the register
/// pressure of the target.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct CostModel {
    /// The number of registers the target can allocate to the values of a
    /// region. The estimate is a proxy: LLVM allocates the registers after
    /// the lowering.
    pub registers: usize,
    /// The penalty of a value that lives beyond the registers: a spill.
    pub spill_penalty: u32,
    /// The cost of a division or a remainder, integer or float, in units of
    /// an addition. Version 2 adds it for `ifloor_div`, `imod` and `fdiv`;
    /// the value is a hypothesis of the order of magnitude of an integer
    /// division on a 64-bit target and was not calibrated.
    pub division_cost: u32,
}

impl CostModel {
    /// The model of a 64-bit target with sixteen general registers.
    pub const GENERIC_64: Self = Self {
        registers: 16,
        spill_penalty: 4,
        division_cost: 10,
    };

    /// The estimated runtime cost of an instruction. Constants and inputs
    /// cost nothing; a multiplication costs three times an addition or a
    /// bitwise instruction; a shift costs as a bitwise instruction; a
    /// division or a remainder costs `division_cost`; a float addition,
    /// subtraction, multiplication, negation or comparison costs as its
    /// integer counterpart; `ipow` costs one multiplication per
    /// multiplication of its square-and-multiply.
    pub fn node_cost(&self, node: &Node<Id>) -> u32 {
        match node {
            Node::Input(_) | Node::ConstInt(_) | Node::ConstBool(_) | Node::ConstFloat(_) => 0,
            Node::Unary { .. } | Node::Shift { .. } => 1,
            Node::Binary {
                op: BinOp::IMul, ..
            } => 3,
            Node::Binary {
                op: BinOp::IFloorDiv | BinOp::IMod | BinOp::FDiv,
                ..
            } => self.division_cost,
            Node::Binary { .. } => 1,
            Node::IPow { exponent, .. } => {
                let multiplications = if *exponent == 0 {
                    0
                } else {
                    (u64::BITS - 1 - exponent.leading_zeros()) + exponent.count_ones()
                };
                (3 * multiplications).max(1)
            }
        }
    }
}

/// The e-node chosen in every class, with the cost of the class.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Extraction {
    cost: Vec<u32>,
    best: Vec<Option<NodeId>>,
}

impl Extraction {
    /// Chooses the e-node of least cost in every canonical class. Classes
    /// and e-nodes are visited in the order of their identifiers, so a tie
    /// goes to the e-node of least identifier and two runs give the same
    /// choice. A class whose every e-node needs the class itself (as `a + 0`
    /// needs `a`) takes the e-node that needs nothing, here an input or a
    /// constant.
    pub fn of(graph: &EGraph, model: &CostModel) -> Self {
        let slots = graph.class_slots();
        let mut cost = vec![u32::MAX; slots];
        let mut best: Vec<Option<NodeId>> = vec![None; slots];
        loop {
            let mut changed = false;
            for class in 0..slots {
                if !graph.is_canonical(class) {
                    continue;
                }
                for &node_id in graph.members(class) {
                    let node = graph.node(node_id);
                    let mut total = model.node_cost(&node);
                    let mut ready = true;
                    for operand in node.children().into_iter().flatten() {
                        if cost[operand] == u32::MAX {
                            ready = false;
                            break;
                        }
                        total += cost[operand];
                    }
                    if ready && total < cost[class] {
                        cost[class] = total;
                        best[class] = Some(node_id);
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
        Self { cost, best }
    }

    /// The cost of a class, when the class has an e-node to choose.
    pub fn cost_of(&self, class: Id) -> Option<u32> {
        (self.cost[class] != u32::MAX).then_some(self.cost[class])
    }

    /// The e-node chosen in a class, when the class has one to choose.
    pub fn best(&self, class: Id) -> Option<NodeId> {
        self.best[class]
    }
}

/// The measures of a region that the comparison of section 8 uses.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Metrics {
    /// The sum of the estimated runtime cost of its instructions.
    pub runtime_cost: u32,
    /// The number of its instructions.
    pub code_size: usize,
    /// The largest number of its values live at one point.
    pub max_live: usize,
}

impl Metrics {
    /// The measures of a region.
    pub fn of(region: &Region, model: &CostModel) -> Self {
        let runtime_cost = region
            .instrs
            .iter()
            .map(|node| model.node_cost(&node.map(|_| 0)))
            .sum();
        Self {
            runtime_cost,
            code_size: region.instrs.len(),
            max_live: max_live(region),
        }
    }

    /// The estimated runtime with the penalty of the values that live beyond
    /// the registers of the target.
    pub fn estimate(&self, model: &CostModel) -> u32 {
        self.runtime_cost
            + model.spill_penalty * self.max_live.saturating_sub(model.registers) as u32
    }
}

/// The largest number of values of the region live at one point. A value is
/// live from its instruction to its last use; a root is live to the end of
/// the region, where its value leaves. An instruction that reads a value
/// more than once (`a * a`) frees it once.
fn max_live(region: &Region) -> usize {
    let count = region.instrs.len();
    let is_root: Vec<bool> = region
        .roots
        .iter()
        .fold(vec![false; count], |mut roots, &root| {
            if root < count {
                roots[root] = true;
            }
            roots
        });
    let mut last_use: Vec<Instr> = (0..count).collect();
    for (instr, node) in region.instrs.iter().enumerate() {
        for operand in node.children().into_iter().flatten() {
            last_use[operand] = last_use[operand].max(instr);
        }
    }
    let mut live = vec![false; count];
    let mut current = 0;
    let mut largest = 0;
    for instr in 0..count {
        for operand in region.instrs[instr].children().into_iter().flatten() {
            if last_use[operand] == instr && !is_root[operand] && live[operand] {
                live[operand] = false;
                current -= 1;
            }
        }
        live[instr] = true;
        current += 1;
        largest = largest.max(current);
    }
    largest
}

/// The region built from the chosen e-nodes, with its measures.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Extracted {
    /// The region: an instruction per class on a path from a root, in an
    /// order where every operand precedes its use.
    pub region: Region,
    /// The measures of the region.
    pub metrics: Metrics,
}

/// Builds the region of the roots: for each root, the tree of the e-node
/// chosen in its class, a class shared by two paths being one instruction.
/// Returns `None` when a class on a path has no e-node to choose.
pub fn extract(
    graph: &EGraph,
    extraction: &Extraction,
    roots: &[Id],
    model: &CostModel,
) -> Option<Extracted> {
    let mut region = Region {
        inputs: graph.input_types().to_vec(),
        instrs: Vec::new(),
        roots: Vec::with_capacity(roots.len()),
    };
    let mut placed: Vec<Option<Instr>> = vec![None; graph.class_slots()];
    for &root in roots {
        let root = emit(
            graph,
            extraction,
            graph.find(root),
            &mut region.instrs,
            &mut placed,
        )?;
        region.roots.push(root);
    }
    let metrics = Metrics::of(&region, model);
    Some(Extracted { region, metrics })
}

fn emit(
    graph: &EGraph,
    extraction: &Extraction,
    class: Id,
    instrs: &mut Vec<Node<Instr>>,
    placed: &mut [Option<Instr>],
) -> Option<Instr> {
    if let Some(instr) = placed[class] {
        return Some(instr);
    }
    let node_id = extraction.best(class)?;
    let node = graph
        .node(node_id)
        .try_map(|operand| emit(graph, extraction, operand, instrs, placed).ok_or(()))
        .ok()?;
    let instr = instrs.len();
    instrs.push(node);
    placed[class] = Some(instr);
    Some(instr)
}
