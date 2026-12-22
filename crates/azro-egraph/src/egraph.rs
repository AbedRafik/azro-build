//! An e-graph over the nodes of the subset: hash-consing, union and rebuild.
//!
//! An e-graph holds e-nodes whose operands are e-classes. Two e-nodes built
//! the same way on equal e-classes are made equal by [`EGraph::rebuild`],
//! the congruence closure that restores the invariants of the graph after
//! unions. The structures are ordered (`Vec` and `BTreeMap`), so that two
//! runs on the same input give the same graph: nothing depends on the order
//! of a hash table.
//!
//! An e-class has one type, [`Ty::Int`] or [`Ty::Bool`]; a union of two
//! classes of different types is a defect of a rule and panics.

use std::collections::BTreeMap;

use crate::rules::{RuleId, RuleInstance};
use crate::term::{Node, Region, RegionError, Ty, Value};

/// The identifier of an e-class. After a union the class of the smaller
/// identifier is the one that stays, so the identifier of a class never
/// depends on the order of the unions.
pub type Id = usize;

/// The identifier of an e-node.
pub type NodeId = usize;

/// An e-graph over [`Node`]`<`[`Id`]`>`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EGraph {
    /// The e-nodes, in the order of their creation.
    nodes: Vec<Node<Id>>,
    /// The class of each e-node as of the last rebuild; the class now is
    /// `find(node_class[n])`.
    node_class: Vec<Id>,
    /// The union-find: `parent[c]`. A class is canonical when it is its own
    /// parent.
    parent: Vec<Id>,
    /// The type of each class.
    ty: Vec<Ty>,
    /// The e-nodes of each canonical class. A union moves the e-nodes of the
    /// class that leaves to the class that stays; a rebuild puts them back
    /// in the order of their identifiers.
    members: Vec<Vec<NodeId>>,
    /// The constant of each canonical class, when one of its e-nodes is one.
    constants: Vec<Option<Value>>,
    /// The canonical e-node of each e-node, by identifier of the e-node. The
    /// table can be stale between a union and the next rebuild: a lookup that
    /// misses then only adds an e-node that the next rebuild merges.
    index: BTreeMap<Node<Id>, NodeId>,
    /// The types of the inputs of the region the graph was built from.
    input_tys: Vec<Ty>,
}

impl EGraph {
    /// An empty graph whose inputs have the given types, by input index.
    pub fn with_input_types(input_tys: Vec<Ty>) -> Self {
        Self {
            nodes: Vec::new(),
            node_class: Vec::new(),
            parent: Vec::new(),
            ty: Vec::new(),
            members: Vec::new(),
            constants: Vec::new(),
            index: BTreeMap::new(),
            input_tys,
        }
    }

    /// An empty graph without inputs.
    pub fn new() -> Self {
        Self::with_input_types(Vec::new())
    }

    /// Builds the graph of a region: one e-node per instruction, the operands
    /// of an instruction replaced by the class of the instruction that
    /// defines them. Two equal instructions on equal operands fall in one
    /// class (the common subexpression I13). Returns the graph and the class
    /// of every instruction, in textual order.
    pub fn from_region(region: &Region) -> Result<(Self, Vec<Id>), RegionError> {
        let (graph, instr_class, _) = Self::from_region_with_witness(region)?;
        Ok((graph, instr_class))
    }

    /// Builds the graph of a region as [`EGraph::from_region`] does, and
    /// records one instance of I13 for every instruction the hash-consing
    /// merged into an earlier one: the e-node it shares, which is both the
    /// left side and the right side of the instance. An instruction whose
    /// e-node was new records nothing; a constant or an input that comes
    /// twice is hash-consed without an instance, as I13 is the rule of the
    /// instructions.
    pub fn from_region_with_witness(
        region: &Region,
    ) -> Result<(Self, Vec<Id>, Vec<RuleInstance>), RegionError> {
        region.check()?;
        let mut graph = Self::with_input_types(region.inputs.clone());
        for input in 0..region.inputs.len() {
            graph.add(Node::Input(input as u32));
        }
        let mut instr_class = Vec::with_capacity(region.instrs.len());
        let mut witness = Vec::new();
        for instr in &region.instrs {
            let (node_id, is_new) = graph.add(instr.map(|operand| instr_class[operand]));
            // An input or a constant that comes twice is hash-consed like an
            // instruction, but I13 is the rule of the instructions; the
            // instance names the instruction the later one shares.
            if !is_new && instr.children()[0].is_some() {
                let shared = graph.canonical_node(node_id);
                witness.push(RuleInstance {
                    rule: RuleId::CommonSubexpression,
                    matched: vec![shared],
                    built: Some(shared),
                });
            }
            instr_class.push(graph.class_of_node(node_id));
        }
        graph.rebuild();
        Ok((graph, instr_class, witness))
    }

    /// The number of e-nodes of the graph.
    pub fn len(&self) -> usize {
        self.nodes.len()
    }

    /// The types of the inputs of the region the graph was built from, by
    /// input index.
    pub fn input_types(&self) -> &[Ty] {
        &self.input_tys
    }

    /// Whether the graph holds no e-node.
    pub fn is_empty(&self) -> bool {
        self.nodes.is_empty()
    }

    /// The number of canonical classes.
    pub fn class_count(&self) -> usize {
        (0..self.parent.len())
            .filter(|&c| self.is_canonical(c))
            .count()
    }

    /// The number of class slots, canonical or merged; a class created later
    /// gets the next slot.
    pub fn class_slots(&self) -> usize {
        self.parent.len()
    }

    /// Whether the class is its own parent.
    pub fn is_canonical(&self, class: Id) -> bool {
        self.parent[class] == class
    }

    /// The canonical class of a class.
    pub fn find(&self, mut class: Id) -> Id {
        while self.parent[class] != class {
            class = self.parent[class];
        }
        class
    }

    fn find_mut(&mut self, mut class: Id) -> Id {
        while self.parent[class] != class {
            let next = self.parent[class];
            self.parent[class] = self.parent[next];
            class = next;
        }
        class
    }

    /// Whether two classes are one class.
    pub fn are_equal(&self, a: Id, b: Id) -> bool {
        self.find(a) == self.find(b)
    }

    /// The type of a class.
    pub fn class_ty(&self, class: Id) -> Ty {
        self.ty[self.find(class)]
    }

    /// The constant a class holds, when one of its e-nodes is a constant.
    pub fn constant(&self, class: Id) -> Option<Value> {
        self.constants[self.find(class)]
    }

    /// The e-nodes of a class, in the order of their identifiers after a
    /// rebuild.
    pub fn members(&self, class: Id) -> &[NodeId] {
        &self.members[self.find(class)]
    }

    /// The e-node as the graph stores it; its operands are canonical only
    /// after a rebuild.
    pub fn node(&self, node: NodeId) -> Node<Id> {
        self.nodes[node]
    }

    /// The e-node with its operands replaced by their canonical classes.
    pub fn canonical_node(&self, node: NodeId) -> Node<Id> {
        self.nodes[node].map(|class| self.find(class))
    }

    /// The canonical class of an e-node.
    pub fn class_of_node(&self, node: NodeId) -> Id {
        self.find(self.node_class[node])
    }

    /// The e-node with each operand replaced by its canonical class.
    pub fn canonicalize(&self, node: Node<Id>) -> Node<Id> {
        node.map(|class| self.find(class))
    }

    /// The class that holds the e-node, when the graph holds it.
    pub fn class_of(&self, node: &Node<Id>) -> Option<Id> {
        let canonical = self.canonicalize(*node);
        self.index
            .get(&canonical)
            .map(|&found| self.class_of_node(found))
    }

    /// Adds an e-node and returns its identifier and whether the e-node was
    /// new. An e-node whose operands are unknown classes, or whose operands
    /// have the wrong kinds, is a defect of the caller and panics.
    pub fn add(&mut self, node: Node<Id>) -> (NodeId, bool) {
        let canonical = self.canonicalize(node);
        if let Some(&found) = self.index.get(&canonical) {
            return (found, false);
        }
        let ty = canonical
            .ty(&|class| Some(self.ty[self.find(class)]), &|input| {
                self.input_tys.get(input as usize).copied()
            })
            .expect(
                "an e-node was added with an operand of the wrong kind or an input without a type",
            );
        let class = self.parent.len();
        let node_id = self.nodes.len();
        self.parent.push(class);
        self.ty.push(ty);
        self.members.push(vec![node_id]);
        self.constants.push(canonical.as_const());
        self.nodes.push(canonical);
        self.node_class.push(class);
        self.index.insert(canonical, node_id);
        (node_id, true)
    }

    /// Makes two classes one. Returns whether they were distinct. The class
    /// of the smaller identifier stays.
    pub fn union(&mut self, a: Id, b: Id) -> bool {
        let ra = self.find_mut(a);
        let rb = self.find_mut(b);
        if ra == rb {
            return false;
        }
        assert!(
            self.ty[ra] == self.ty[rb],
            "a class of {} was merged with a class of {}",
            self.ty[ra],
            self.ty[rb]
        );
        let (keep, leave) = if ra < rb { (ra, rb) } else { (rb, ra) };
        self.parent[leave] = keep;
        let moved = std::mem::take(&mut self.members[leave]);
        self.members[keep].extend(moved);
        if let (None, Some(value)) = (self.constants[keep], self.constants[leave]) {
            self.constants[keep] = Some(value);
        }
        true
    }

    /// Restores the invariants of the graph after unions: the operands of
    /// every e-node are canonical, two e-nodes built the same way on equal
    /// classes are in one class, and the list of the e-nodes of each class is
    /// in the order of their identifiers.
    pub fn rebuild(&mut self) {
        loop {
            let mut index = BTreeMap::new();
            let mut merged = false;
            for node_id in 0..self.nodes.len() {
                let canonical = self.nodes[node_id].map(|class| self.find(class));
                self.nodes[node_id] = canonical;
                if let Some(&first) = index.get(&canonical) {
                    if self.union(self.node_class[first], self.node_class[node_id]) {
                        merged = true;
                    }
                } else {
                    index.insert(canonical, node_id);
                }
            }
            self.index = index;
            if !merged {
                break;
            }
        }
        for class in 0..self.parent.len() {
            self.parent[class] = self.find(class);
        }
        for node_class in &mut self.node_class {
            *node_class = self.parent[*node_class];
        }
        self.members = vec![Vec::new(); self.parent.len()];
        for node_id in 0..self.nodes.len() {
            let class = self.node_class[node_id];
            self.members[class].push(node_id);
        }
        self.constants = vec![None; self.parent.len()];
        for node_id in 0..self.nodes.len() {
            if let Some(value) = self.nodes[node_id].as_const() {
                let class = self.node_class[node_id];
                if let Some(held) = self.constants[class] {
                    assert!(
                        held == value,
                        "a class holds two different constants, {held} and {value}"
                    );
                }
                self.constants[class] = Some(value);
            }
        }
    }

    /// An estimate of the bytes the graph holds: the size of its entries,
    /// with the spare capacity of the lists counted as their length. It is an
    /// accounting, not a measurement of the allocator.
    pub fn accounted_bytes(&self) -> usize {
        let entries = self.nodes.len() * std::mem::size_of::<Node<Id>>()
            + (self.node_class.len() + self.parent.len()) * std::mem::size_of::<Id>()
            + self.ty.len() * std::mem::size_of::<Ty>()
            + self.constants.len() * std::mem::size_of::<Option<Value>>()
            + self.members.len() * std::mem::size_of::<Vec<NodeId>>()
            + self.input_tys.len() * std::mem::size_of::<Ty>();
        let members: usize = self
            .members
            .iter()
            .map(|list| list.len() * std::mem::size_of::<NodeId>())
            .sum();
        let index = self
            .index
            .len()
            .saturating_mul(2 * (std::mem::size_of::<Node<Id>>() + std::mem::size_of::<NodeId>()));
        entries + members + index
    }

    /// Checks the invariants of the graph; the message names the first one
    /// that fails.
    pub fn check(&self) -> Result<(), String> {
        for class in 0..self.parent.len() {
            let root = self.find(class);
            if self.ty[class] != self.ty[root] {
                return Err(format!("class {class} and its root have different types"));
            }
            if !self.is_canonical(class) && !self.members[class].is_empty() {
                return Err(format!("merged class {class} still lists e-nodes"));
            }
            if self.is_canonical(class) && self.members[class].is_empty() {
                return Err(format!("canonical class {class} holds no e-node"));
            }
        }
        let mut listed = vec![false; self.nodes.len()];
        for class in 0..self.parent.len() {
            for &node_id in &self.members[class] {
                if listed[node_id] || self.class_of_node(node_id) != class {
                    return Err(format!(
                        "e-node {node_id} is listed wrongly in class {class}"
                    ));
                }
                listed[node_id] = true;
            }
        }
        for node_id in 0..self.nodes.len() {
            let node = self.nodes[node_id];
            for operand in node.children().into_iter().flatten() {
                if operand != self.find(operand) {
                    return Err(format!("e-node {node_id} has a stale operand"));
                }
            }
            let class = self.class_of_node(node_id);
            if self.node_class[node_id] != class || !listed[node_id] {
                return Err(format!("e-node {node_id} is not in its class"));
            }
            let ty = node
                .ty(&|operand| Some(self.ty[operand]), &|input| {
                    self.input_tys.get(input as usize).copied()
                })
                .ok_or_else(|| format!("e-node {node_id} is not well typed"))?;
            if ty != self.ty[class] {
                return Err(format!("e-node {node_id} has not the type of its class"));
            }
            match self.index.get(&node) {
                Some(&found) if self.class_of_node(found) == class => {}
                _ => return Err(format!("e-node {node_id} is not in the index")),
            }
            if let Some(value) = node.as_const()
                && self.constants[class] != Some(value)
            {
                return Err(format!("the constant of class {class} is not recorded"));
            }
        }
        Ok(())
    }
}

impl Default for EGraph {
    fn default() -> Self {
        Self::new()
    }
}
