//! The control-flow graph of a body: its points, its edges and the scopes
//! each edge leaves.
//!
//! A point is the entry of a statement of a block; the index equal to the
//! number of statements of the block is the entry of its terminator. Only the
//! blocks reachable from the entry are kept: the code that follows a return
//! or a `fail` stays in the body but is never analysed.

use crate::facts::{BlockId, Body, ScopeId, TerminatorKind};
use std::fmt;

/// A point of the control flow.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Point {
    pub block: BlockId,
    pub index: usize,
}

impl Point {
    /// The point of the statement of index `index` of `block`, or of its
    /// terminator when `index` is the number of its statements.
    pub fn new(block: BlockId, index: usize) -> Self {
        Self { block, index }
    }
}

impl fmt::Display for Point {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "bb{}@{}", self.block.0, self.index)
    }
}

/// The kind of an exit of the function (research document 03, section 3.6).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExitKind {
    /// `ret`: a return of a value.
    Return,
    /// `ret_err` in an ordinary block: the return of an error, as `fail(...)`.
    ReturnError,
    /// The implicit error edge of a statement that may fail (a call, an
    /// allocation), which reaches the block of error handling.
    ErrorBlock,
    /// A jump whose target lies outside the scope of its source.
    ScopeExit,
}

/// The four exits of the function, in the order of research document 03.
pub const ALL_EXITS: [ExitKind; 4] = [
    ExitKind::Return,
    ExitKind::ReturnError,
    ExitKind::ErrorBlock,
    ExitKind::ScopeExit,
];

impl ExitKind {
    pub fn name(self) -> &'static str {
        match self {
            ExitKind::Return => "return",
            ExitKind::ReturnError => "return of an error",
            ExitKind::ErrorBlock => "block of error handling",
            ExitKind::ScopeExit => "jump that leaves a scope",
        }
    }
}

impl fmt::Display for ExitKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// The kind of an edge: after the statement of its source, or before it for
/// the implicit error edge of a statement that may fail.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EdgeKind {
    After,
    Before,
}

/// An edge of the control flow.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Edge {
    pub from: Point,
    pub to: Point,
    pub kind: EdgeKind,
    /// The exit this edge is, when it leaves the function or a scope.
    pub exit: Option<ExitKind>,
    /// The scopes the edge leaves, from the innermost to the outermost.
    pub left_scopes: Vec<ScopeId>,
    /// The position of the source construct that the edge leaves (the return,
    /// the `fail`, the closing brace or the statement that may fail).
    pub position: crate::facts::Position,
}

/// The control-flow graph of a body.
#[derive(Debug, Clone)]
pub struct Cfg {
    /// The first point of the entry block.
    pub entry: Point,
    pub points: Vec<Point>,
    /// For each block: the index in `points` of the entry of each statement,
    /// and of its terminator.
    pub point_of: Vec<Vec<usize>>,
    pub reachable: Vec<bool>,
    pub edges: Vec<Edge>,
    /// The edges that leave each point.
    pub out_edges: Vec<Vec<usize>>,
    /// The points whose edge enters each point, with the kind of the edge.
    pub predecessors: Vec<Vec<(usize, EdgeKind)>>,
}

impl Cfg {
    /// Builds the graph of the reachable part of `body`.
    pub fn new(body: &Body) -> Self {
        let mut reachable = vec![false; body.blocks.len()];
        let mut stack = vec![body.entry];
        reachable[body.entry.0] = true;
        while let Some(block) = stack.pop() {
            for next in body.successors(block) {
                if !reachable[next.0] {
                    reachable[next.0] = true;
                    stack.push(next);
                }
            }
        }
        if let Some(error) = body.error_block {
            reachable[error.0] = true;
        }
        let mut points = Vec::new();
        let mut point_of = vec![Vec::new(); body.blocks.len()];
        for (index, block) in body.blocks.iter().enumerate() {
            if !reachable[index] {
                continue;
            }
            for statement in 0..=block.statements.len() {
                point_of[index].push(points.len());
                points.push(Point {
                    block: BlockId(index),
                    index: statement,
                });
            }
        }
        let mut cfg = Cfg {
            entry: Point {
                block: body.entry,
                index: 0,
            },
            points: points.clone(),
            point_of,
            reachable: reachable.clone(),
            edges: Vec::new(),
            out_edges: vec![Vec::new(); points.len()],
            predecessors: vec![Vec::new(); points.len()],
        };
        for (index, block) in body.blocks.iter().enumerate() {
            if !reachable[index] {
                continue;
            }
            let block_id = BlockId(index);
            let scope = block.scope;
            for statement in 0..block.statements.len() {
                let from = Point {
                    block: block_id,
                    index: statement,
                };
                cfg.add_edge(Edge {
                    from,
                    to: Point {
                        block: block_id,
                        index: statement + 1,
                    },
                    kind: EdgeKind::After,
                    exit: None,
                    left_scopes: Vec::new(),
                    position: block.statements[statement].position,
                });
                // The implicit error edge of a statement that may fail: a
                // call, or an allocation whose service may fail. It leaves
                // the point of the statement, with the state the owners have
                // entering it (AZ-0145, the error edges of an allocation).
                if block.statements[statement].kind.can_fail() {
                    if let Some(error) = body.error_block {
                        cfg.add_edge(Edge {
                            from,
                            to: Point {
                                block: error,
                                index: 0,
                            },
                            kind: EdgeKind::Before,
                            exit: Some(ExitKind::ErrorBlock),
                            left_scopes: cfg_leaving_function(body, scope),
                            position: block.statements[statement].position,
                        });
                    }
                }
            }
            let from = Point {
                block: block_id,
                index: block.statements.len(),
            };
            let terminator = &block.terminator;
            let (exit, targets): (Option<ExitKind>, Vec<BlockId>) = match &terminator.kind {
                TerminatorKind::Jump(target) => (None, vec![*target]),
                TerminatorKind::Branch {
                    then_block,
                    else_block,
                    ..
                } => (None, vec![*then_block, *else_block]),
                TerminatorKind::Return(_) => (Some(ExitKind::Return), Vec::new()),
                TerminatorKind::ReturnError => (Some(ExitKind::ReturnError), Vec::new()),
            };
            if let Some(exit) = exit {
                cfg.edges.push(Edge {
                    from,
                    to: from,
                    kind: EdgeKind::After,
                    exit: Some(exit),
                    left_scopes: cfg_leaving_function(body, scope),
                    position: terminator.position,
                });
                continue;
            }
            for target in targets {
                let target_scope = body.blocks[target.0].scope;
                let left_scopes = body.scopes_left(scope, target_scope);
                let exit = (!left_scopes.is_empty()).then_some(ExitKind::ScopeExit);
                cfg.add_edge(Edge {
                    from,
                    to: Point {
                        block: target,
                        index: 0,
                    },
                    kind: EdgeKind::After,
                    exit,
                    left_scopes,
                    position: terminator.position,
                });
            }
        }
        cfg
    }

    fn add_edge(&mut self, edge: Edge) {
        let index = self.edges.len();
        let from = edge.from.point_index(self);
        let to = edge.to.point_index(self);
        self.out_edges[from].push(index);
        self.predecessors[to].push((index, edge.kind));
        self.edges.push(edge);
    }

    /// The point of a statement of a block, or of its terminator.
    pub fn point(&self, block: BlockId, index: usize) -> Point {
        Point { block, index }
    }

    /// The index of `point` in `points`.
    pub fn index_of(&self, point: Point) -> usize {
        self.point_of[point.block.0][point.index]
    }

    /// The entry point of the error block, if the function has one.
    pub fn error_entry(&self) -> Option<Point> {
        self.edges
            .iter()
            .find(|edge| edge.exit == Some(ExitKind::ErrorBlock))
            .map(|edge| edge.to)
    }
}

fn cfg_leaving_function(body: &Body, scope: ScopeId) -> Vec<ScopeId> {
    let mut left = Vec::new();
    let mut current = Some(scope);
    while let Some(id) = current {
        left.push(id);
        current = body.scopes[id.0].parent;
    }
    left
}

impl Point {
    /// The index of the point in the vector of points of the graph.
    fn point_index(self, cfg: &Cfg) -> usize {
        cfg.point_of[self.block.0][self.index]
    }
}
