//! The model of the releases of a body on every path from the entry to an
//! exit: the test T-S1-11 of decision D-AZ-0142-1, the proof obligation as a
//! test.
//!
//! The model executes the tables the analysis published, as the lowering
//! will: a last-use site at the entry of its point, an assignment under its
//! published mode, an explicit release, and the cleanup of the exit edge,
//! each release guarded by its drop flag when its mode says so. On every
//! path it checks that each release frees an owner that holds a value (no
//! double release, no release of an owner never allocated), that each exit
//! leaves no owner holding a value in the scopes it leaves (no leak), and
//! that each use of a reference finds the owner it refers to (no use after
//! the release). An initialization of an owner is therefore released exactly
//! once, moved out or returned on every path.
//!
//! The walk explores every path, with both arms of every branch and every
//! number of iterations of every loop; a state already met at a point ends
//! the walk. The value of an owner is identified by the point of its
//! initialization, so a loop converges.

use super::*;
use azro_ownership::cfg::{Cfg, EdgeKind};
use azro_ownership::move_paths::{MovePathId, MovePaths};
use std::cell::RefCell;
use std::collections::{BTreeSet, HashMap, HashSet};

/// The value of an owner on a path.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
enum Owner {
    /// Never initialized on the path, or released and not initialized again.
    Empty,
    /// Holds the value initialized at the point of this index.
    Held(usize),
    /// Moved out, returned or released: nothing to free.
    Gone,
}

/// What the walk needs of an outgoing edge: its target, its kind, the exit
/// it is, its source, its position and the scopes it leaves.
type OutEdge = (
    Point,
    EdgeKind,
    Option<ExitKind>,
    Point,
    Position,
    Vec<ScopeId>,
);

/// The state of a path at a point.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
struct State {
    owners: Vec<Owner>,
    /// Whether each move path holds a value: what the drop flags track.
    held: Vec<bool>,
    flags: Vec<bool>,
    /// For each local that may hold a reference: the owner it refers to and
    /// the point of the initialization of the value it borrowed; `None` for
    /// a reference of the caller or a local that holds none.
    refs: Vec<Option<(LocalId, usize)>>,
}

struct Model<'a> {
    name: &'a str,
    body: &'a Body,
    cfg: Cfg,
    analysis: &'a Analysis,
    paths: MovePaths,
    leaf_by_name: HashMap<String, MovePathId>,
    flag_of: HashMap<MovePathId, usize>,
    sites_at: HashMap<Point, Vec<&'a LastUseRelease>>,
    implicit_at: HashMap<Point, Vec<&'a ImplicitRelease>>,
    trace: Vec<String>,
    /// The releases executed on the path being walked.
    releases: usize,
    /// The events of the path in the alphabet of the native programs of
    /// `azro-codegen/tests/last_use_release.rs`: `a2` allocates owner 2,
    /// `r2` releases it, `u2` uses it, `u?` uses a reference of the caller,
    /// `u!` a reference that holds none, `E` the exit of an error, `F` the
    /// exit of a fail, `L2` the owners still allocated at the exit.
    compact: String,
    /// The trace of every complete path, from the entry to an exit.
    complete: BTreeSet<String>,
    /// Whether a use records no event: a borrow takes a reference and reads
    /// no block.
    quiet: bool,
}

/// Walks every path of `body` with the tables of `analysis`.
pub fn check(name: &str, body: &Body, analysis: &Analysis) {
    let cfg = Cfg::new(body);
    let paths = MovePaths::new(body);
    let leaf_by_name: HashMap<String, MovePathId> = paths
        .paths
        .iter()
        .enumerate()
        .map(|(index, path)| {
            (
                azro_ownership::access::place_name(body, &path.place),
                MovePathId(index),
            )
        })
        .collect();
    let flag_of: HashMap<MovePathId, usize> = analysis
        .drop_flags
        .iter()
        .filter_map(|flag| Some((*leaf_by_name.get(&flag.place)?, flag.id)))
        .collect();
    let mut sites_at: HashMap<Point, Vec<&LastUseRelease>> = HashMap::new();
    for site in &analysis.last_use_releases {
        sites_at.entry(site.point).or_default().push(site);
    }
    let mut implicit_at: HashMap<Point, Vec<&ImplicitRelease>> = HashMap::new();
    for release in &analysis.implicit_releases {
        implicit_at.entry(release.point).or_default().push(release);
    }
    let mut model = Model {
        name,
        body,
        cfg,
        analysis,
        paths,
        leaf_by_name,
        flag_of,
        sites_at,
        implicit_at,
        trace: Vec::new(),
        releases: 0,
        compact: String::new(),
        complete: BTreeSet::new(),
        quiet: false,
    };
    let owners = (0..body.locals.len())
        .map(|index| {
            if body.locals[index].is_parameter && body.locals[index].kind.needs_release() {
                Owner::Held(usize::MAX)
            } else {
                Owner::Empty
            }
        })
        .collect();
    let state = State {
        owners,
        held: vec![false; model.paths.paths.len()],
        flags: vec![false; analysis.drop_flags.len()],
        refs: vec![None; body.locals.len()],
    };
    // A reference parameter holds a reference of the caller.
    let mut state = state;
    for (index, local) in body.locals.iter().enumerate() {
        if local.is_parameter && local.kind.is_reference() {
            state.refs[index] = Some((LocalId(index), usize::MAX));
        }
    }
    let mut visited = HashSet::new();
    model.step(model.cfg.index_of(model.cfg.entry), state, &mut visited);
    assert!(!visited.is_empty(), "{name}: the walk visited a state");
    // The compact traces of the complete paths, for the tests that name them.
    PATHS.with(|paths| *paths.borrow_mut() = model.complete.clone());
}

thread_local! {
    /// The traces of the last walk, read by [`paths`].
    static PATHS: RefCell<BTreeSet<String>> = const { RefCell::new(BTreeSet::new()) };
}

/// The compact traces of every complete path of the last walk.
pub fn paths() -> BTreeSet<String> {
    PATHS.with(|paths| paths.borrow().clone())
}

impl Model<'_> {
    fn owner(&self, local: LocalId) -> bool {
        self.body.locals[local.0].kind.needs_release()
    }

    #[allow(clippy::too_many_lines)]
    fn fail(&self, message: &str) -> ! {
        panic!(
            "{}: {message}\n  path:\n    {}",
            self.name,
            self.trace.join("\n    ")
        )
    }

    /// The leaves below an owner.
    fn leaves(&self, local: LocalId) -> Vec<MovePathId> {
        self.paths.leaves(self.paths.root[local.0])
    }

    fn record(&mut self, event: String) {
        self.trace.push(event);
    }

    /// Releases the owner of `leaf`: it must hold a value.
    fn release(&mut self, local: LocalId, leaf: MovePathId, state: &mut State, what: &str) {
        if !state.held[leaf.0] {
            self.fail(&format!("{what}: `{}` holds no value", self.name_of(leaf)));
        }
        match state.owners[local.0] {
            Owner::Held(_) => {}
            Owner::Empty | Owner::Gone => self.fail(&format!(
                "{what}: `{}` holds no value",
                self.body.locals[local.0].name
            )),
        }
        self.record(format!("{what} `{}`", self.body.locals[local.0].name));
        self.compact.push_str(&format!("r{}", local.0));
        state.owners[local.0] = Owner::Gone;
        for below in self.leaves(local) {
            state.held[below.0] = false;
            if let Some(flag) = self.flag_of.get(&below) {
                state.flags[*flag] = false;
            }
        }
        self.releases += 1;
    }

    fn name_of(&self, leaf: MovePathId) -> String {
        azro_ownership::access::place_name(self.body, &self.paths.paths[leaf.0].place)
    }

    /// Executes one published release of a leaf under its mode.
    fn published(
        &mut self,
        local: LocalId,
        leaf: MovePathId,
        mode: ReleaseMode,
        state: &mut State,
        what: &str,
    ) {
        match mode {
            ReleaseMode::Always => self.release(local, leaf, state, what),
            ReleaseMode::IfFlag(flag) => {
                if state.flags[flag] {
                    self.release(local, leaf, state, what);
                } else if state.held[leaf.0] {
                    self.fail(&format!(
                        "{what}: the flag is clear and `{}` holds a value",
                        self.name_of(leaf)
                    ));
                } else {
                    self.record(format!("{what} skipped: the flag is clear"));
                }
            }
        }
    }

    /// The owner a place refers to, for a reference that borrows it.
    fn borrowed(&self, place: &Place, state: &State) -> Option<(LocalId, usize)> {
        if place.through_reference() {
            return state.refs[place.base.0];
        }
        match state.owners[place.base.0] {
            Owner::Held(at) if self.owner(place.base) => Some((place.base, at)),
            _ => None,
        }
    }

    /// A use of a place: the owner it designates must hold a value, and a
    /// reference must refer to a value that is still held.
    fn use_place(&mut self, place: &Place, moves_out: bool, state: &mut State) {
        if place.through_reference() {
            self.use_reference(place.base, state);
            self.check_reference(place.base, state);
            return;
        }
        let base = place.base;
        if self.owner(base) {
            if !self.quiet {
                self.compact.push_str(&format!("u{}", base.0));
            }
            if !matches!(state.owners[base.0], Owner::Held(_)) {
                self.fail(&format!(
                    "use of `{}` that holds no value",
                    self.body.locals[base.0].name
                ));
            }
            if moves_out {
                self.record(format!("move out of `{}`", self.body.locals[base.0].name));
                state.owners[base.0] = Owner::Gone;
                for below in self.leaves(base) {
                    state.held[below.0] = false;
                    if let Some(flag) = self.flag_of.get(&below) {
                        state.flags[*flag] = false;
                    }
                }
            }
            return;
        }
        if self.body.locals[base.0].kind.is_reference() {
            self.use_reference(base, state);
            self.check_reference(base, state);
            if moves_out {
                state.refs[base.0] = None;
            }
        }
    }

    /// The event of a use through the reference local `reference`.
    fn use_reference(&mut self, reference: LocalId, state: &State) {
        if self.quiet {
            return;
        }
        match state.refs[reference.0] {
            None => self.compact.push_str("u!"),
            Some((_, usize::MAX)) => self.compact.push_str("u?"),
            Some((owner, _)) => self.compact.push_str(&format!("u{}", owner.0)),
        }
    }

    fn check_reference(&mut self, reference: LocalId, state: &State) {
        if let Some((owner, at)) = state.refs[reference.0]
            && owner != reference
            && state.owners[owner.0] != Owner::Held(at)
        {
            self.fail(&format!(
                "use of `{}` into `{}` after its release",
                self.body.locals[reference.0].name, self.body.locals[owner.0].name
            ));
        }
    }

    /// A definition of `target` at the point of index `index`: the published
    /// releases of the old value run first, then the new value is stored.
    fn define(&mut self, index: usize, target: &Place, state: &mut State) {
        if let Some(path) = self.paths.get(target) {
            let below = self.paths.descendants_or_self(path);
            let releases: Vec<(LocalId, MovePathId, ReleaseMode)> = self
                .implicit_at
                .get(&self.cfg.points[index])
                .into_iter()
                .flatten()
                .copied()
                .filter_map(|release| {
                    let leaf = *self.leaf_by_name.get(&release.place)?;
                    below
                        .contains(&leaf)
                        .then(|| (self.paths.paths[leaf.0].place.base, leaf, release.mode))
                })
                .collect();
            for (local, leaf, mode) in releases {
                self.published(local, leaf, mode, state, "assignment release");
            }
        }
        if target.through_reference() || !self.owner(target.base) {
            return;
        }
        state.owners[target.base.0] = Owner::Held(index);
        for leaf in self.leaves(target.base) {
            state.held[leaf.0] = true;
            if let Some(flag) = self.flag_of.get(&leaf) {
                state.flags[*flag] = true;
            }
        }
        self.record(format!(
            "initialize `{}`",
            self.body.locals[target.base.0].name
        ));
        self.compact.push_str(&format!("a{}", target.base.0));
    }

    fn statement(&mut self, index: usize, state: &mut State) {
        let point = self.cfg.points[index];
        let block = &self.body.blocks[point.block.0];
        let kind = &block.statements[point.index].kind;
        let position = block.statements[point.index].position.line;
        self.record(format!("line {position}"));
        match kind {
            StatementKind::Init { target } => self.define(index, target, state),
            StatementKind::Move { target, source } => {
                let moved = self.source_value(source, state);
                self.use_place(source, true, state);
                self.define(index, target, state);
                self.store(target, moved, state);
            }
            StatementKind::Copy { target, source } => {
                let copied = self.source_value(source, state);
                self.use_place(source, false, state);
                self.define(index, target, state);
                self.store(target, copied, state);
            }
            StatementKind::Write { target } => self.use_place(target, false, state),
            StatementKind::Read { place } => self.use_place(place, false, state),
            StatementKind::Release { place } => {
                let leaf = self
                    .paths
                    .get(place)
                    .or_else(|| self.paths.prefix_of(place))
                    .unwrap_or_else(|| self.paths.root[place.base.0]);
                if self.owner(place.base) {
                    self.release(place.base, leaf, state, "release");
                }
            }
            StatementKind::SharedBorrow { result, place }
            | StatementKind::ExclusiveBorrow { result, place } => {
                // A borrow statement reads no block: it takes a reference.
                self.quiet = true;
                self.use_place(place, false, state);
                self.quiet = false;
                state.refs[result.0] = self.borrowed(place, state);
            }
            StatementKind::Call { arguments, .. } => {
                for argument in arguments {
                    match argument {
                        Argument::Move(place) => self.use_place(place, true, state),
                        Argument::Read(place) => self.use_place(place, false, state),
                        Argument::Borrow { place, .. } => self.use_place(place, false, state),
                        Argument::Ref(local) => self.use_place(&Place::local(*local), false, state),
                    }
                }
            }
        }
    }

    /// What a source holds, to carry it into the target of a move or a copy.
    fn source_value(&self, source: &Place, state: &State) -> Option<(LocalId, usize)> {
        if source.through_reference() {
            return None;
        }
        match state.owners[source.base.0] {
            Owner::Held(at) if self.owner(source.base) => Some((source.base, at)),
            _ => state.refs[source.base.0],
        }
    }

    /// Stores what a move or a copy carried into a reference local.
    fn store(&mut self, target: &Place, value: Option<(LocalId, usize)>, state: &mut State) {
        if target.is_plain_local() && self.body.locals[target.base.0].kind.is_reference() {
            state.refs[target.base.0] = value;
        }
    }

    fn terminator(&mut self, block_index: usize, state: &mut State) {
        let block = &self.body.blocks[block_index];
        match &block.terminator.kind {
            TerminatorKind::Jump(_) => {}
            TerminatorKind::Branch { condition, .. } => {
                self.use_place(&Place::local(*condition), false, state)
            }
            TerminatorKind::Return(operand) => match operand {
                Operand::None => {}
                Operand::Place(place) => self.use_place(place, true, state),
                Operand::Borrow { place, .. } => self.use_place(place, false, state),
            },
            TerminatorKind::ReturnError => {}
        }
    }

    /// The cleanup of an exit edge: every action runs under its mode, then no
    /// owner declared in the scopes the edge leaves may hold a value.
    fn exit_cleanup(
        &mut self,
        exit: ExitKind,
        cleanup: Option<&Cleanup>,
        left: &[ScopeId],
        state: &mut State,
        ends: bool,
    ) {
        if let Some(cleanup) = cleanup {
            for action in &cleanup.actions {
                let leaf = self.leaf_by_name[&action.place];
                let local = self.paths.paths[leaf.0].place.base;
                let mode = action.mode;
                self.published(local, leaf, mode, state, "exit release");
            }
        }
        for scope in left {
            for local in self.body.locals_of_scope_rev(*scope) {
                if self.owner(local) && matches!(state.owners[local.0], Owner::Held(_)) {
                    self.fail(&format!(
                        "`{}` holds a value at the exit",
                        self.body.locals[local.0].name
                    ));
                }
            }
        }
        let live = state
            .owners
            .iter()
            .filter(|owner| matches!(owner, Owner::Held(_)))
            .count();
        if ends {
            match exit {
                ExitKind::ReturnError => self.compact.push('F'),
                ExitKind::ErrorBlock => self.compact.push('E'),
                _ => {}
            }
            self.complete.insert(format!("{}L{live};", self.compact));
        }
        for scope in left {
            for local in self.body.locals_of_scope_rev(*scope) {
                if self.owner(local) {
                    state.owners[local.0] = Owner::Empty;
                    for leaf in self.leaves(local) {
                        state.held[leaf.0] = false;
                        if let Some(flag) = self.flag_of.get(&leaf) {
                            state.flags[*flag] = false;
                        }
                    }
                }
            }
        }
    }

    fn step(&mut self, index: usize, state: State, visited: &mut HashSet<(usize, State)>) {
        if !visited.insert((index, state.clone())) {
            return;
        }
        let trace = self.trace.len();
        let compact = self.compact.clone();
        let point = self.cfg.points[index];
        let block = &self.body.blocks[point.block.0];
        let position = block
            .statements
            .get(point.index)
            .map_or(block.terminator.position.line, |s| s.position.line);
        self.record(format!("at {point} (line {position})"));
        let mut state = state;
        // The last-use sites of the point run at its entry.
        let sites: Vec<(LocalId, MovePathId, ReleaseMode)> = self
            .sites_at
            .get(&point)
            .into_iter()
            .flatten()
            .map(|site| (site.local, self.leaf_by_name[&site.place], site.mode))
            .collect();
        for (local, leaf, mode) in sites {
            self.published(local, leaf, mode, &mut state, "site release");
        }
        // The error edge of a call that may fail leaves after the sites of
        // the point and before its statement.
        let entering = state.clone();
        if point.index < block.statements.len() {
            self.statement(index, &mut state);
        } else {
            self.terminator(point.block.0, &mut state);
        }
        // Every edge of the point, the edges of the returns included, which
        // the graph records without adding them to the outgoing edges.
        let edges: Vec<OutEdge> = self
            .cfg
            .edges
            .iter()
            .filter(|edge| edge.from == point)
            .map(|edge| {
                (
                    edge.to,
                    edge.kind,
                    edge.exit,
                    edge.from,
                    edge.position,
                    edge.left_scopes.clone(),
                )
            })
            .collect();
        for (to, kind, exit, from, position, left_scopes) in edges {
            let mut next = if kind == EdgeKind::Before {
                entering.clone()
            } else {
                state.clone()
            };
            if let Some(exit) = exit {
                let cleanup = self.analysis.cleanup.iter().find(|cleanup| {
                    cleanup.exit == exit && cleanup.point == from && cleanup.position == position
                });
                // The ladder of the block of error handling serves every
                // call that may fail.
                let cleanup = cleanup.or_else(|| {
                    (exit == ExitKind::ErrorBlock).then(|| {
                        self.analysis
                            .cleanup
                            .iter()
                            .find(|cleanup| cleanup.exit == ExitKind::ErrorBlock)
                    })?
                });
                // A return, an error return or the error block ends the
                // path; a jump that leaves a scope continues to its target.
                let ends = matches!(
                    exit,
                    ExitKind::Return | ExitKind::ReturnError | ExitKind::ErrorBlock
                );
                self.exit_cleanup(exit, cleanup, &left_scopes, &mut next, ends);
                if ends {
                    continue;
                }
            }
            if !left_scopes.is_empty() {
                // A local declared in a scope left is a fresh declaration.
                for scope in &left_scopes {
                    for local in self.body.locals_of_scope_rev(*scope) {
                        if self.owner(local) {
                            next.owners[local.0] = Owner::Empty;
                            for leaf in self.leaves(local) {
                                next.held[leaf.0] = false;
                                if let Some(flag) = self.flag_of.get(&leaf) {
                                    next.flags[*flag] = false;
                                }
                            }
                        }
                    }
                }
            }
            self.step(self.cfg.index_of(to), next, visited);
        }
        self.trace.truncate(trace);
        self.compact = compact;
    }
}
