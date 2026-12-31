//! The control-flow graph of a function of the Typed IR (item 2 of the
//! brief): the successors and the predecessors of every block, the arguments
//! of every edge, the blocks that lie on a cycle and the normal exits.

use std::collections::HashMap;

use azro_ir::{FnName, Function, Label, Op, Terminator, ValueId};

/// An edge of the graph: its target and the arguments passed to the parameters
/// of the target block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CfgEdge {
    /// The index of the target block.
    pub target: usize,
    /// One argument per parameter of the target block.
    pub args: Vec<ValueId>,
}

/// The control-flow graph of a [`Function`]. Block `i` of the graph is
/// `function.blocks[i]`; block `0` is the entry.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Cfg {
    /// The number of blocks.
    pub block_count: usize,
    /// The successors of every block, without a duplicate.
    pub succ: Vec<Vec<usize>>,
    /// The predecessors of every block, without a duplicate.
    pub pred: Vec<Vec<usize>>,
    /// The edges of every block: those of the terminator, in its order, then
    /// one to the catch target of each guarded call of the block, without
    /// arguments.
    pub edges: Vec<Vec<CfgEdge>>,
    /// For every block, one entry per instruction: the catch target of a
    /// guarded call whose label names a block of the function, `None` for
    /// every other instruction.
    pub catch: Vec<Vec<Option<usize>>>,
    /// The values defined by the parameters of every block.
    pub params: Vec<Vec<ValueId>>,
    /// Whether a block lies on a cycle, that is, reaches itself.
    pub on_cycle: Vec<bool>,
    /// The blocks that end with `ret`: the normal exits.
    pub normal_exits: Vec<usize>,
}

impl Cfg {
    /// The graph of a function. An edge to a label that no block has is left
    /// out: the verifier of the Typed IR reports it.
    pub fn of(function: &Function) -> Cfg {
        let n = function.blocks.len();
        let labels: HashMap<&Label, usize> = function
            .blocks
            .iter()
            .enumerate()
            .map(|(i, b)| (&b.label, i))
            .collect();
        let mut catch: Vec<Vec<Option<usize>>> = function
            .blocks
            .iter()
            .map(|b| vec![None; b.instrs.len()])
            .collect();
        let mut edges: Vec<Vec<CfgEdge>> = Vec::with_capacity(n);
        let mut normal_exits = Vec::new();
        for (i, block) in function.blocks.iter().enumerate() {
            let targets: Vec<(&Label, &Vec<ValueId>)> = match &block.term {
                Terminator::Jump { target, args, .. } => vec![(target, args)],
                Terminator::Br {
                    then_edge,
                    else_edge,
                    ..
                } => vec![
                    (&then_edge.target, &then_edge.args),
                    (&else_edge.target, &else_edge.args),
                ],
                Terminator::Ret { .. } => {
                    normal_exits.push(i);
                    Vec::new()
                }
                Terminator::RetErr
                | Terminator::Raise { .. }
                | Terminator::RaiseType { .. }
                | Terminator::RaiseUndefined { .. }
                | Terminator::RaiseErr { .. }
                | Terminator::RaiseValue { .. } => Vec::new(),
            };
            let mut list = Vec::new();
            for (label, args) in targets {
                if let Some(&target) = labels.get(label) {
                    list.push(CfgEdge {
                        target,
                        args: args.clone(),
                    });
                }
            }
            edges.push(list);
            // The catch target of a guarded call is a successor of the block
            // of the call (AZ-0162): the error of the call enters it with no
            // argument.
            for (index, instr) in block.instrs.iter().enumerate() {
                if let Op::Call {
                    catch: Some(label), ..
                } = &instr.op
                    && let Some(&target) = labels.get(label)
                {
                    catch[i][index] = Some(target);
                    edges[i].push(CfgEdge {
                        target,
                        args: Vec::new(),
                    });
                }
            }
        }
        let mut succ = vec![Vec::new(); n];
        let mut pred = vec![Vec::new(); n];
        for (from, list) in edges.iter().enumerate() {
            for edge in list {
                if !succ[from].contains(&edge.target) {
                    succ[from].push(edge.target);
                }
                if !pred[edge.target].contains(&from) {
                    pred[edge.target].push(from);
                }
            }
        }
        let params: Vec<Vec<ValueId>> = function
            .blocks
            .iter()
            .map(|b| b.params.iter().map(|p| p.name.clone()).collect())
            .collect();
        let on_cycle: Vec<bool> = (0..n).map(|start| reaches(start, &succ)).collect();
        Cfg {
            block_count: n,
            succ,
            pred,
            edges,
            catch,
            params,
            on_cycle,
            normal_exits,
        }
    }

    /// The successors of a block.
    pub fn successors(&self, block: usize) -> &[usize] {
        &self.succ[block]
    }

    /// The predecessors of a block.
    pub fn predecessors(&self, block: usize) -> &[usize] {
        &self.pred[block]
    }

    /// The name of a function, as the findings print it.
    pub fn function_name(function: &Function) -> FnName {
        function.name.clone()
    }
}

/// Whether `start` reaches itself along the successors.
fn reaches(start: usize, succ: &[Vec<usize>]) -> bool {
    let mut seen = vec![false; succ.len()];
    let mut stack: Vec<usize> = succ[start].clone();
    while let Some(b) = stack.pop() {
        if b == start {
            return true;
        }
        if seen[b] {
            continue;
        }
        seen[b] = true;
        stack.extend_from_slice(&succ[b]);
    }
    false
}
