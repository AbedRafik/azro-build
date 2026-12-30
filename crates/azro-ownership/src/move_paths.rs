//! The move paths of a function body (research document 01, section 4).
//!
//! A move path is a place that the analysis tracks for initialization: the
//! local itself and each of its parts that a statement initializes, moves or
//! releases. The paths form a tree under each local: the initialization of
//! `rec.a` leaves `rec` uninitialized as a whole, and a move of `rec` makes
//! `rec.a` unusable. A place that goes through a reference (`*m.x`) has no
//! move path: the storage it designates belongs to the borrowed place.

use crate::facts::{Argument, Body, LocalId, Operand, Place, StatementKind, TerminatorKind};
use std::collections::HashMap;

/// The index of a move path.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct MovePathId(pub usize);

/// One move path.
#[derive(Debug, Clone)]
pub struct MovePath {
    pub place: Place,
    pub parent: Option<MovePathId>,
    pub children: Vec<MovePathId>,
}

/// The move paths of a body.
#[derive(Debug, Clone)]
pub struct MovePaths {
    pub paths: Vec<MovePath>,
    /// The path of each local itself.
    pub root: Vec<MovePathId>,
    index: HashMap<Place, MovePathId>,
}

impl MovePaths {
    /// Builds the tree of the paths that appear in `body`, with every
    /// intermediate place between a local and a part of it.
    pub fn new(body: &Body) -> Self {
        let mut paths = MovePaths {
            paths: Vec::new(),
            root: vec![MovePathId(usize::MAX); body.locals.len()],
            index: HashMap::new(),
        };
        for local in 0..body.locals.len() {
            let id = paths.insert(Place::local(LocalId(local)));
            paths.root[local] = id;
        }
        for block in &body.blocks {
            for statement in &block.statements {
                paths.record_statement(&statement.kind);
            }
            if let TerminatorKind::Return(operand) = &block.terminator.kind {
                paths.record_operand(operand);
            }
        }
        paths
    }

    fn record_statement(&mut self, kind: &StatementKind) {
        match kind {
            StatementKind::Init { target, .. }
            | StatementKind::Write { target }
            | StatementKind::Read { place: target }
            | StatementKind::Release { place: target } => {
                self.record_place(target);
            }
            StatementKind::Move { target, source } | StatementKind::Copy { target, source } => {
                self.record_place(target);
                self.record_place(source);
            }
            StatementKind::SharedBorrow { place, .. }
            | StatementKind::ExclusiveBorrow { place, .. } => {
                self.record_place(place);
            }
            StatementKind::Call { arguments, .. } => {
                for argument in arguments {
                    if let Argument::Move(place)
                    | Argument::Read(place)
                    | Argument::Borrow { place, .. } = argument
                    {
                        self.record_place(place);
                    }
                }
            }
        }
    }

    fn record_operand(&mut self, operand: &Operand) {
        match operand {
            Operand::None => {}
            Operand::Place(place) => self.record_place(place),
            Operand::Borrow { place, .. } => self.record_place(place),
        }
    }

    /// Records `place` and every prefix of it, unless it goes through a
    /// reference.
    pub fn record_place(&mut self, place: &Place) {
        if place.through_reference() {
            return;
        }
        let mut current = Place::local(place.base);
        self.insert(current.clone());
        for projection in &place.projections {
            current = current.append(std::slice::from_ref(projection));
            self.insert(current.clone());
        }
    }

    /// The path of `place`, inserting it and its prefixes when it is new.
    pub fn insert(&mut self, place: Place) -> MovePathId {
        if let Some(id) = self.index.get(&place) {
            return *id;
        }
        let id = MovePathId(self.paths.len());
        self.paths.push(MovePath {
            place: place.clone(),
            parent: None,
            children: Vec::new(),
        });
        self.index.insert(place.clone(), id);
        let parent = if place.projections.is_empty() {
            None
        } else {
            let mut prefix = place.clone();
            prefix.projections.pop();
            let parent = self.insert(prefix);
            self.paths[parent.0].children.push(id);
            Some(parent)
        };
        self.paths[id.0].parent = parent;
        id
    }

    /// The path of `place`, when it has one.
    pub fn get(&self, place: &Place) -> Option<MovePathId> {
        self.index.get(place).copied()
    }

    /// The path of `place` itself or of its longest prefix that has one.
    pub fn prefix_of(&self, place: &Place) -> Option<MovePathId> {
        let mut current = place.clone();
        loop {
            if let Some(id) = self.index.get(&current) {
                return Some(*id);
            }
            current.projections.pop()?;
        }
    }

    /// `path` and every path below it.
    pub fn descendants_or_self(&self, path: MovePathId) -> Vec<MovePathId> {
        let mut result = vec![path];
        let mut stack = vec![path];
        while let Some(current) = stack.pop() {
            for child in &self.paths[current.0].children {
                result.push(*child);
                stack.push(*child);
            }
        }
        result
    }

    /// The paths from the local of `path` down to `path`.
    pub fn ancestors_or_self(&self, path: MovePathId) -> Vec<MovePathId> {
        let mut result = vec![path];
        let mut current = self.paths[path.0].parent;
        while let Some(parent) = current {
            result.push(parent);
            current = self.paths[parent.0].parent;
        }
        result.reverse();
        result
    }

    /// Whether no path lies below `path`.
    pub fn is_leaf(&self, path: MovePathId) -> bool {
        self.paths[path.0].children.is_empty()
    }

    /// The leaf paths below `path`, `path` itself when it is a leaf.
    pub fn leaves(&self, path: MovePathId) -> Vec<MovePathId> {
        self.descendants_or_self(path)
            .into_iter()
            .filter(|path| self.is_leaf(*path))
            .collect()
    }

    /// The paths that lie below `path`, without `path` itself.
    pub fn strict_descendants(&self, path: MovePathId) -> Vec<MovePathId> {
        let mut all = self.descendants_or_self(path);
        all.remove(0);
        all
    }

    /// Whether `path` lies below or at `other`.
    pub fn is_at_or_below(&self, path: MovePathId, other: MovePathId) -> bool {
        self.ancestors_or_self(path).contains(&other)
    }
}
