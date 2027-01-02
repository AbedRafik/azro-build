//! The plan of the releases of a `mem explicit` function (AZ-0145, slice 1;
//! `docs/architecture/EXPLICIT_DOMAIN_WIRING_PLAN.md`, sections 1.4 and 3,
//! under the amendments A1 and A2 of its section 7): the analysis, free of
//! LLVM, that decides where the lowering emits a release of an owner, under
//! which drop flag, and where the flags are set and cleared. The lowering
//! follows the plan, so the tests without LLVM bind it through the plan.
//!
//! The plan is built from three things the pipeline publishes for the
//! function: its Typed IR, the side tables of the ownership analysis of its
//! body, and the correspondence between the positions of those tables and the
//! points of the IR (A1). Every table of the analysis names a position; a
//! position that falls inside a statement resolves to the `after` point of
//! that statement, the smallest one that holds it. The header of a
//! conditional is a statement of its own (A7): its `after` point is the
//! entry of the terminator of the block of its condition, where a site that
//! follows a last use in the header is released, before the branch. A
//! position inside no statement is an error of the compiler, except the end
//! position of the function, which resolves to the point after its last
//! statement. The assignment releases resolve to the `at` point of their
//! statement, before its first instruction. A point in a block no edge
//! reaches is refused. A last use that is a read inside the statement that
//! allocates a new value of its owner (`a = alloc int(*a)`) is released
//! before that allocation and after its read ([`before_allocation`]): the
//! `after` of the statement would release the new block. A last use at the
//! definition of a value of the owner (`own a = alloc int(1)`, then `a = alloc
//! int(c)`) is released after its statement, where it stands.
//!
//! What the plan holds:
//!
//! | Table of the analysis | Point of the IR | Where the lowering emits it |
//! |---|---|---|
//! | a last-use site ([`LastUseRelease`]) | `after` of the statement after which the release runs; before a statement that may fail of the same block (A8, `before_raise`), before its instruction; at the end of the block of the last use (A8, `at_terminator`), the entry of its terminator | before the instruction of that index, or before the terminator |
//! | a last-use site whose last use is a read inside the statement that allocates a new value of its owner, after the allocation instruction (AZ-0145, BACKEND-75) | before that `mem.block.alloc` instruction, after the read of the statement | before the instruction of that index |
//! | an assignment release ([`ImplicitRelease`]) | `at` of the assignment | before its first instruction |
//! | the cleanup of a `Return` exit ([`Cleanup`]) | `after` of the `return`, or the end of the function | before the return, at the terminator of that block |
//! | the ladder, the cleanup of the exit `ErrorBlock` ([`Cleanup`]) | the entry of the `err` block, whatever the position of the table | first in that block, before its `ret_err` |
//! | the sets and clears of a drop flag ([`DropFlag`]) | `after` of the statement that sets or clears it | a store of the flag |
//!
//! The ladder of the block of error handling (AZ-0145, slice 2; F6 of the
//! findings of TYPES-14): the analysis builds one table for every call that
//! may fail, executed on each error edge with the state the owners had
//! entering the call. The table names the position of the last call that may
//! fail, a point of the ordinary path where nothing is released, so the plan
//! places its releases at the entry of the `err` block alone, where every
//! error edge arrives; it resolves no position of the table. An action is
//! [`ReleaseMode::Always`] when every error edge releases its path
//! unconditionally, and [`ReleaseMode::IfFlag`] otherwise, under the one drop
//! flag of its path: a flag the ladder alone may read, which the plan sets
//! and clears like every other, since the path holds a value where its flag
//! is set and never where it is clear. The block is bare (`TYPED_IR.md`,
//! V6): its entry is the entry of its `ret_err`, and the function returns
//! right after the ladder, so an unconditional action clears no flag. A
//! function whose `err` block no raising instruction or terminator reaches
//! publishes a ladder the lowering would never emit: refused like a point in
//! a block no edge reaches.
//!
//! A release clears every drop flag of its owner that the tables list at its
//! position ([`ReleaseEntry::clears`]; TYPES-12, F6), and a clear whose
//! position is a release of its owner is dropped from the flag stores: the
//! lowering emits it with that release, once. At one point the lowering
//! emits the sets first, so that a release
//! under the flag reads the value of the path, then the releases of the
//! sites, then the clears, then the assignment releases of the statement
//! that starts there.
//!
//! One slot per owner local (A2): the plan names an owner by its local, and
//! the lowering keeps one frame slot for it, whatever the allocations that
//! filled it. One layout per owner local (A5): the release recomputes the
//! layout from the element type the translation fixed for the local.
//!
//! The refusals of the plan are errors of the compiler, never a silent
//! omission: a position that resolves to a point the IR does not hold, a
//! place of the tables that is not an owner local of the function or that
//! projects into one, and a cleanup of an exit the lowering does not lower:
//! a jump that leaves the scope of its source (`ScopeExit`) and the return
//! of an error in an ordinary block (`ReturnError`). The exits by `return`
//! and the ladder of the block of error handling are lowered (AZ-0145).

use std::collections::{BTreeMap, BTreeSet, HashSet};

use azro_ir::{Function, Op, Type, ValueId};
use azro_ownership::{ExitKind, Position, ReleaseMode};
use azro_verify_pipeline::{ExplicitFunction, IrPoint, StatementPoint};

/// The label of the block of error handling of the Typed IR: the one a
/// raising instruction has an error edge to (`TYPED_IR.md`, section 5; V6).
const ERROR_BLOCK: &str = "err";

/// The name of the module body in the Typed IR: the function whose body the
/// program entry lowers. The temporaries of the module body alone are
/// released at the end of their statement ([`temporary_releases`]).
const MODULE_BODY: &str = "module";

/// The size in bytes of one element of a block of the first slice: `int` and
/// `float` are 8 bytes (ABI 3.1: an `int` is an `i64`, a `float` an `f64`).
/// The constant of the ABI ([`crate::abi::ELEMENT_SIZE`]), which the lowering
/// gives R20 and R21.
pub use crate::abi::ELEMENT_SIZE;

/// One owner released at a release point: the local and the layout of its
/// block, with the mode of the release.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReleaseEntry {
    /// The owner local released, by name.
    pub owner: String,
    /// The element type of its block: with the alignment, the layout R21
    /// needs, recomputed from the type.
    pub element: Type,
    /// The alignment of the block.
    pub align: u32,
    /// Whether the owner holds a value on every path that reaches the point,
    /// or under its drop flag only.
    pub mode: ReleaseMode,
    /// The drop flags of the owner the release clears, as the tables list
    /// them: every flag of the owner whose `clear_at` holds the position of
    /// the release, the flag of its leaf and the flags of its other leaves
    /// (TYPES-12, F6: a site names a leaf, but the flag of the owner itself
    /// is cleared too). The lowering clears them after the release; the
    /// mode alone decides which flag guards it.
    pub clears: Vec<usize>,
}

/// The releases of one release point, emitted at `point` before the
/// instruction of its index, or before the terminator of the block when the
/// index is the number of its instructions.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReleasesAt {
    pub point: IrPoint,
    pub entries: Vec<ReleaseEntry>,
}

/// An owner local of the function and the values of the IR bound to it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlanOwner {
    pub name: String,
    pub element: Type,
    pub align: u32,
    /// The values of the IR whose content the slot of the local holds where
    /// they are defined.
    pub values: Vec<ValueId>,
}

/// A drop flag of the function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PlanFlag {
    /// The index the analysis gave the flag.
    pub id: usize,
    /// The owner local whose leaf the flag tracks.
    pub owner: String,
}

/// The plan of the releases of one `mem explicit` function.
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ReleasePlan {
    /// The owner locals, in the order of their declaration.
    pub owners: Vec<PlanOwner>,
    /// The drop flags, by their index.
    pub flags: Vec<PlanFlag>,
    /// The last-use sites, in the order of the points.
    pub sites: Vec<ReleasesAt>,
    /// The assignment releases, at the first instruction of their statement.
    pub assignments: Vec<ReleasesAt>,
    /// The cleanup of each exit by `return`: the block whose terminator
    /// returns and the releases that precede it.
    pub exits: Vec<ReleasesAt>,
    /// The ladder of the block of error handling (AZ-0145, slice 2): the
    /// cleanup of the exit `ErrorBlock`, at the entry of the `err` block,
    /// executed by every error edge of a call that may fail with the state
    /// entering the call. `None` when the analysis publishes none: a function
    /// without a call that may fail, or that holds no owner there.
    pub ladder: Option<ReleasesAt>,
    /// The drop flags set on entry to the function (AZ-0147): those of the
    /// owner parameters, which hold their block from the entry and that no
    /// statement of the body initializes. Their `DropFlag::id`, as every flag
    /// of the plan, in the order of `Analysis::flags_on_entry`. The lowering
    /// stores `1` into each after the zero stores of the prologue.
    pub on_entry: Vec<usize>,
    /// The flags set at a point, before the releases of that point.
    pub sets: BTreeMap<IrPoint, Vec<usize>>,
    /// The flags cleared at a point, after the releases of that point.
    pub clears: BTreeMap<IrPoint, Vec<usize>>,
    /// The number of releases the lowering emits: one call of R21 per entry
    /// of a site, an assignment, an exit or the ladder. The comparison the
    /// card asks for reads it: the calls of R21 in the lowered text are as
    /// many.
    pub release_count: usize,
}

impl ReleasePlan {
    /// Whether the function releases nothing.
    pub fn is_empty(&self) -> bool {
        self.release_count == 0 && self.owners.is_empty()
    }

    /// The releases of the sites at `point`, if it holds any.
    pub fn sites_at(&self, point: &IrPoint) -> &[ReleaseEntry] {
        self.sites
            .iter()
            .find(|at| &at.point == point)
            .map_or(&[], |at| at.entries.as_slice())
    }

    /// The assignment releases at `point`, if it holds any.
    pub fn assignments_at(&self, point: &IrPoint) -> &[ReleaseEntry] {
        self.assignments
            .iter()
            .find(|at| &at.point == point)
            .map_or(&[], |at| at.entries.as_slice())
    }

    /// The cleanup of the exit whose block ends at `point`, if it holds one.
    pub fn exit_at(&self, point: &IrPoint) -> &[ReleaseEntry] {
        self.exits
            .iter()
            .find(|at| &at.point == point)
            .map_or(&[], |at| at.entries.as_slice())
    }

    /// The releases of the ladder of the block of error handling, when
    /// `point` is the entry of that block (AZ-0145, slice 2): empty at every
    /// other point, and everywhere when the function has no ladder.
    pub fn ladder_at(&self, point: &IrPoint) -> &[ReleaseEntry] {
        self.ladder
            .as_ref()
            .filter(|at| &at.point == point)
            .map_or(&[], |at| at.entries.as_slice())
    }

    /// The drop flags set on entry to the function, in the order of the
    /// analysis (AZ-0147): empty for the 65 common fixtures.
    pub fn flags_on_entry(&self) -> &[usize] {
        &self.on_entry
    }

    /// The flags set at `point`.
    pub fn sets_at(&self, point: &IrPoint) -> &[usize] {
        self.sets.get(point).map_or(&[], Vec::as_slice)
    }

    /// The flags cleared at `point`.
    pub fn clears_at(&self, point: &IrPoint) -> &[usize] {
        self.clears.get(point).map_or(&[], Vec::as_slice)
    }
}

/// A failure of the plan: the translation and the analysis disagree, or the
/// tables name something the slice does not lower.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum PlanError {
    /// A position of the tables resolves to a point the IR does not hold.
    NoPoint {
        function: String,
        position: String,
        point: String,
    },
    /// A position of the tables falls inside no statement of the function
    /// and is not its end position (A7).
    NoStatement { function: String, position: String },
    /// A point of the plan lies in a block no edge of the entry reaches: the
    /// lowering would never emit it (A7).
    UnreachableBlock {
        function: String,
        position: String,
        point: String,
    },
    /// The analysis names a place that is not an owner local of the function,
    /// or a part of one.
    NotAnOwner { function: String, place: String },
    /// The cleanup of an exit the lowering does not lower: a jump that
    /// leaves a scope, or the return of an error in an ordinary block. The
    /// exits by `return` and the ladder of the block of error handling are
    /// lowered.
    ExitNotLowered {
        function: String,
        exit: &'static str,
    },
    /// A release under a flag the analysis did not publish.
    NoFlag { function: String, flag: usize },
    /// A site that precedes a statement that may fail (A8) names a position
    /// where the Typed IR holds no raising instruction after a read of its
    /// owner: the translation and the ownership analysis disagree.
    NoRaise {
        function: String,
        position: String,
        owner: String,
    },
    /// A site the analysis places at the end of the block of its last use
    /// (A8; C1 of the review VERIFY-64) that the Typed IR does not confirm:
    /// no instruction reads or allocates a value of the owner at or before
    /// the position of that use, a later instruction of the block reads or
    /// defines one, or the block ends the function. The translation and the
    /// ownership analysis disagree.
    NoBlockEnd {
        function: String,
        position: String,
        owner: String,
        cause: &'static str,
    },
    /// A site whose last use lies inside the statement that allocates a new
    /// value of its owner, in a block that reads a former value of the owner
    /// after that allocation (AZ-0145, BACKEND-75): the release, placed
    /// before the allocation, would free the block that read needs. The
    /// translation and the ownership analysis disagree.
    ReadAfterAllocation {
        function: String,
        position: String,
        owner: String,
    },
}

impl std::fmt::Display for PlanError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NoPoint {
                function,
                position,
                point,
            } => write!(
                f,
                "{function}: the position {position} resolves to {point}, which is not a point of the Typed IR"
            ),
            Self::NoStatement { function, position } => write!(
                f,
                "{function}: the position {position} falls inside no statement of the function and is not its end: the translation and the ownership analysis disagree"
            ),
            Self::UnreachableBlock {
                function,
                position,
                point,
            } => write!(
                f,
                "{function}: the position {position} resolves to {point}, a block no edge reaches: the release would never be emitted"
            ),
            Self::NotAnOwner { function, place } => write!(
                f,
                "{function}: the ownership analysis names `{place}`, which is not an owner local of the function"
            ),
            Self::ExitNotLowered { function, exit } => write!(
                f,
                "{function}: a release on an exit of kind {exit}, which this slice does not lower"
            ),
            Self::NoFlag { function, flag } => write!(
                f,
                "{function}: a release under the drop flag {flag}, which the analysis did not publish"
            ),
            Self::NoRaise {
                function,
                position,
                owner,
            } => write!(
                f,
                "{function}: the owner `{owner}` is released before the operation that may fail at \
                 {position}, where the Typed IR holds no such operation after its last read"
            ),
            Self::NoBlockEnd {
                function,
                position,
                owner,
                cause,
            } => write!(
                f,
                "{function}: the owner `{owner}` is released at the end of the block of its last use at \
                 {position}, where {cause}: the translation and the ownership analysis disagree"
            ),
            Self::ReadAfterAllocation {
                function,
                position,
                owner,
            } => write!(
                f,
                "{function}: the owner `{owner}` is released before the allocation that defines it \
                 at {position}, where the Typed IR reads its former block after that allocation"
            ),
        }
    }
}

impl std::error::Error for PlanError {}

/// Builds the plan of `function` from what the pipeline published for it.
/// Every point of the plan is checked against the IR: a point whose block the
/// IR does not hold, that lies in a block no edge reaches, or whose index is
/// above the number of the instructions of its block, is an error.
pub fn plan(function: &Function, explicit: &ExplicitFunction) -> Result<ReleasePlan, PlanError> {
    let name = &explicit.name;
    let mut result = ReleasePlan::default();
    for owner in &explicit.owners {
        result.owners.push(PlanOwner {
            name: owner.name.clone(),
            element: owner.element.clone(),
            align: owner.align,
            values: owner.values.clone(),
        });
    }
    for flag in &explicit.analysis.drop_flags {
        result.flags.push(PlanFlag {
            id: flag.id,
            owner: flag.place.clone(),
        });
    }
    // The flags set on entry (AZ-0147): the list of the analysis holds the
    // `id` of each flag, which the plan keeps as it keeps every flag; an id
    // the analysis did not publish is an error of the compiler, since the
    // lowering would store `1` into the slot of another flag.
    for &flag in &explicit.analysis.flags_on_entry {
        if !result.flags.iter().any(|candidate| candidate.id == flag) {
            return Err(PlanError::NoFlag {
                function: name.clone(),
                flag,
            });
        }
        result.on_entry.push(flag);
    }
    // The owner local of a place of the tables: the place itself when it
    // names one, its first projection otherwise (`o.f` is a leaf of `o`).
    let owner_of_place = |place: &str| -> Option<&str> {
        let base = place.split_once('.').map_or(place, |(base, _)| base);
        result
            .owners
            .iter()
            .find(|owner| owner.name == base)
            .map(|owner| owner.name.as_str())
    };
    let not_an_owner = |place: &str| PlanError::NotAnOwner {
        function: name.clone(),
        place: place.to_owned(),
    };
    // Whether a release of the owner of the flag is placed at `position`.
    let released_at =
        |owner: &str, position: &Position| {
            let analysis = &explicit.analysis;
            analysis.last_use_releases.iter().any(|site| {
                site.position == *position && owner_of_place(&site.place) == Some(owner)
            }) || analysis.implicit_releases.iter().any(|release| {
                release.position == *position && owner_of_place(&release.place) == Some(owner)
            }) || analysis.cleanup.iter().any(|cleanup| {
                cleanup.position == *position
                    && cleanup
                        .actions
                        .iter()
                        .any(|action| owner_of_place(&action.place) == Some(owner))
            })
        };
    let entry_of =
        |place: &str, mode: ReleaseMode, position: &Position| -> Result<ReleaseEntry, PlanError> {
            let owner = owner_of_place(place)
                .and_then(|owner| {
                    result
                        .owners
                        .iter()
                        .find(|candidate| candidate.name == owner)
                })
                .ok_or_else(|| not_an_owner(place))?;
            // Every flag of the owner the tables clear at the position of the
            // release (TYPES-12, F6).
            let clears = explicit
                .analysis
                .drop_flags
                .iter()
                .filter(|flag| owner_of_place(&flag.place) == Some(owner.name.as_str()))
                .filter(|flag| flag.clear_at.contains(position))
                .map(|flag| flag.id)
                .collect();
            Ok(ReleaseEntry {
                owner: owner.name.clone(),
                element: owner.element.clone(),
                align: owner.align,
                mode,
                clears,
            })
        };
    // The last-use sites, grouped per point of the IR.
    let mut sites: BTreeMap<IrPoint, Vec<ReleaseEntry>> = BTreeMap::new();
    for site in &explicit.analysis.last_use_releases {
        let owner = owner_of_place(&site.place).ok_or_else(|| not_an_owner(&site.place))?;
        let plan_owner = result
            .owners
            .iter()
            .find(|candidate| candidate.name == owner)
            .expect("an owner of the plan");
        let point = match site.before_raise {
            // A8: the release runs before the operation that may fail whose
            // entry is the point of the site, never after it.
            Some(raise) => before_raise_of(function, explicit, &raise, owner, plan_owner)?,
            // A8: a statement that may fail in a block the block of the site
            // reaches: the release runs at the entry of the terminator of
            // the IR block that holds the last read of the owner.
            None if site.at_terminator => {
                terminator_after_use(function, explicit, &site.position, owner, plan_owner)?
            }
            None => after_of(function, explicit, &site.position)?,
        };
        // The last use lies inside the statement that allocates a new value
        // of the owner: the release precedes that allocation (BACKEND-75).
        let point = before_allocation(function, explicit, &site.position, plan_owner, point)?;
        let entry = entry_of(&site.place, site.mode, &site.position)?;
        push_unique(&mut sites, point, entry);
    }
    result.sites = into_releases(sites);
    // The assignment releases, at the point where their statement begins.
    let mut assignments: BTreeMap<IrPoint, Vec<ReleaseEntry>> = BTreeMap::new();
    for release in &explicit.analysis.implicit_releases {
        let point = at_of(function, explicit, &release.position)?;
        let entry = entry_of(&release.place, release.mode, &release.position)?;
        push_unique(&mut assignments, point, entry);
    }
    result.assignments = into_releases(assignments);
    // The cleanup of the exits by `return`, and the ladder of the block of
    // error handling at the entry of that block (AZ-0145, slice 2).
    let mut exits: BTreeMap<IrPoint, Vec<ReleaseEntry>> = BTreeMap::new();
    let mut ladder: Vec<ReleaseEntry> = Vec::new();
    for cleanup in &explicit.analysis.cleanup {
        let point = match cleanup.exit {
            ExitKind::Return => after_of(function, explicit, &cleanup.position)?,
            ExitKind::ScopeExit => {
                return Err(PlanError::ExitNotLowered {
                    function: name.clone(),
                    exit: "ScopeExit (an owner still held where the scope it is declared in ends)",
                });
            }
            ExitKind::ErrorBlock => {
                // The ladder runs where every error edge of a call arrives,
                // the entry of the `err` block, not where its position
                // points: the position is the one of the last call that may
                // fail, a point of the ordinary path where nothing is
                // released. The block is bare (V6), so its entry is the entry
                // of its `ret_err`, and the lowering emits the ladder once
                // there, before the return of the error.
                let entry = IrPoint {
                    block: ERROR_BLOCK.to_owned(),
                    index: 0,
                };
                check(function, explicit, &cleanup.position, entry.clone())?;
                for action in &cleanup.actions {
                    let release = entry_of(&action.place, action.mode, &cleanup.position)?;
                    if !ladder.contains(&release) {
                        ladder.push(release);
                    }
                }
                continue;
            }
            ExitKind::ReturnError => {
                return Err(PlanError::ExitNotLowered {
                    function: name.clone(),
                    exit: "ReturnError",
                });
            }
        };
        for action in &cleanup.actions {
            let release = entry_of(&action.place, action.mode, &cleanup.position)?;
            push_unique(&mut exits, point.clone(), release);
        }
    }
    result.exits = into_releases(exits);
    result.ladder = (!ladder.is_empty()).then(|| ReleasesAt {
        point: IrPoint {
            block: ERROR_BLOCK.to_owned(),
            index: 0,
        },
        entries: ladder,
    });
    // The sets and the clears of the flags. A clear at a position where a
    // release of the owner of the flag is placed is the clear of that
    // release (`ReleaseEntry::clears`), which the lowering emits once.
    for flag in &explicit.analysis.drop_flags {
        let owner = owner_of_place(&flag.place)
            .map(str::to_owned)
            .ok_or_else(|| not_an_owner(&flag.place))?;
        for position in &flag.set_at {
            let point = after_of(function, explicit, position)?;
            result.sets.entry(point).or_default().push(flag.id);
        }
        for position in &flag.clear_at {
            if released_at(&owner, position) {
                continue;
            }
            let point = after_of(function, explicit, position)?;
            result.clears.entry(point).or_default().push(flag.id);
        }
    }
    result.release_count = result
        .sites
        .iter()
        .chain(&result.assignments)
        .chain(&result.exits)
        .map(|at| at.entries.len())
        .sum::<usize>()
        + result
            .ladder
            .iter()
            .map(|at| at.entries.len())
            .sum::<usize>();
    Ok(result)
}

/// The point before the instruction of the raising operation at `position`
/// (A8): the first instruction that raises at `position` (an allocation: in
/// the statement of `position`),
/// after which the rest of its block reads no value of `owner` before one
/// defines a new one. The translation gives the event of the ownership body
/// and the instruction of the Typed IR the same position (the start of the
/// expression, of the statement for an allocation). Several operations nest
/// at one position (`a // b // c`): the analysis places the site before the
/// first one that follows the last read of the owner, and a read that
/// follows a candidate shows that it is not that one. A candidate followed
/// by a read before a new definition would free the block that read needs.
fn before_raise_of(
    function: &Function,
    explicit: &ExplicitFunction,
    position: &Position,
    owner: &str,
    plan_owner: &PlanOwner,
) -> Result<IrPoint, PlanError> {
    let uses_owner = |value: &ValueId| plan_owner.values.contains(value);
    let statement = statement_at(explicit, position);
    for block in &function.blocks {
        for (index, instruction) in block.instrs.iter().enumerate() {
            // The event of an allocation carries the start of its statement,
            // the instruction of the Typed IR the start of the `alloc`
            // expression: that one is found inside the statement.
            let located = instruction.loc
                == azro_ir::SourceLoc::new(position.line as u32, position.column as u32)
                || (matches!(instruction.op, azro_ir::Op::MemBlockAlloc { .. })
                    && statement.is_some_and(|statement| {
                        statement.contains(Position::new(
                            instruction.loc.line as usize,
                            instruction.loc.column as usize,
                        ))
                    }));
            if !raises(&instruction.op) || !located {
                continue;
            }
            // The rest of the block: a new value of the owner ends the
            // current one; a read of one of its values refuses the candidate.
            let mut sound = true;
            for later in &block.instrs[index..] {
                match &later.op {
                    // A new value of the owner ends the current one.
                    azro_ir::Op::MemBlockAlloc { .. }
                        if later.result.as_ref().is_some_and(uses_owner) =>
                    {
                        break;
                    }
                    azro_ir::Op::MemBlockRead { pointer } if uses_owner(pointer) => sound = false,
                    azro_ir::Op::MemBlockBorrow { owner: value }
                    | azro_ir::Op::MemBlockRelease { owner: value }
                        if uses_owner(value) =>
                    {
                        sound = false;
                    }
                    _ => {}
                }
                if !sound {
                    break;
                }
            }
            if sound {
                let point = IrPoint {
                    block: block.label.to_string(),
                    index,
                };
                return check(function, explicit, position, point);
            }
        }
    }
    Err(PlanError::NoRaise {
        function: explicit.name.clone(),
        position: position.to_string(),
        owner: owner.to_owned(),
    })
}

/// The entry of the terminator of the IR block that holds the last use of
/// `owner` at or before `position` (A8; C1 of the review VERIFY-64): the
/// analysis moves the release of a site to the end of its block when a
/// statement that may fail lies in a block the block reaches. The block of
/// the site is the one that holds the instruction of that last use: the
/// last instruction of the function, by its position, that reads a value of
/// the owner (`mem.block.read`, through the owner or through a reference
/// its `mem.block.borrow` binds), borrows one, releases one or allocates
/// one, at or before `position`. That position is the one of the statement
/// of the last use in the ownership body, which the translation gives to a
/// part of the expression whose instruction the Typed IR places at or
/// before it. The rest of the block neither defines a new value of the
/// owner nor reads one, since the owner is dead from the site, and the
/// block continues: a disagreement of the IR is an error of the compiler.
fn terminator_after_use(
    function: &Function,
    explicit: &ExplicitFunction,
    position: &Position,
    owner: &str,
    plan_owner: &PlanOwner,
) -> Result<IrPoint, PlanError> {
    use azro_ir::Op;
    let values = &plan_owner.values;
    let references: HashSet<&ValueId> = function
        .blocks
        .iter()
        .flat_map(|block| &block.instrs)
        .filter_map(|instruction| match &instruction.op {
            Op::MemBlockBorrow { owner } if values.contains(owner) => instruction.result.as_ref(),
            _ => None,
        })
        .collect();
    let uses = |instruction: &azro_ir::Instruction| match &instruction.op {
        Op::MemBlockRead { pointer } => values.contains(pointer) || references.contains(pointer),
        Op::MemBlockBorrow { owner } | Op::MemBlockRelease { owner } => values.contains(owner),
        Op::MemBlockAlloc { .. } => instruction
            .result
            .as_ref()
            .is_some_and(|value| values.contains(value)),
        _ => false,
    };
    let disagreement = |cause: &'static str| PlanError::NoBlockEnd {
        function: explicit.name.clone(),
        position: position.to_string(),
        owner: owner.to_owned(),
        cause,
    };
    let at = (
        u32::try_from(position.line).unwrap_or(u32::MAX),
        u32::try_from(position.column).unwrap_or(u32::MAX),
    );
    let (block, index) = function
        .blocks
        .iter()
        .flat_map(|block| {
            block
                .instrs
                .iter()
                .enumerate()
                .map(move |(index, instruction)| (block, index, instruction))
        })
        .filter(|(_, _, instruction)| {
            uses(instruction) && (instruction.loc.line, instruction.loc.column) <= at
        })
        .max_by_key(|(_, _, instruction)| (instruction.loc.line, instruction.loc.column))
        .map(|(block, index, _)| (block, index))
        .ok_or_else(|| {
            disagreement("the Typed IR holds no read, borrow or allocation of the owner there")
        })?;
    if block.instrs[index + 1..].iter().any(uses) {
        return Err(disagreement(
            "a later instruction of that block reads or defines a value of the owner",
        ));
    }
    if !matches!(
        block.term,
        azro_ir::Terminator::Br { .. } | azro_ir::Terminator::Jump { .. }
    ) {
        return Err(disagreement(
            "that block ends the function instead of reaching the statement that may fail",
        ));
    }
    check(
        function,
        explicit,
        position,
        IrPoint {
            block: block.label.to_string(),
            index: block.instrs.len(),
        },
    )
}

/// The point of a site whose last use is a read inside the statement that
/// allocates a new value of its owner (AZ-0145, BACKEND-75; F1 of the
/// findings of BACKEND-73): the reassignment `a = alloc int(*a)`, `a = alloc
/// int(*a + 1)`, `a = alloc int(boom(*a))`. The last use of the old block is
/// the read inside the statement that defines the owner, and the point the
/// site resolves to by A1, the `after` of that statement, follows its
/// allocation: released there, the slot holds the address of the new block,
/// which is released before its read, released again by the site or the exit
/// that follows, while the first block is never released.
///
/// The release is placed before the instruction of that allocation instead:
/// the allocation of the statement whose result is a value of the owner. The
/// read of the old block precedes it (the argument of the allocation was
/// evaluated before, and a value of the owner defined later reads as the new
/// block), and it precedes R20: on the error edge of the allocation the old
/// block is released already. The second pass of the analysis treats the site
/// as a move out of the owner, so the ladder names the owner for that edge
/// under a drop flag alone, which the release clears, and the definition
/// publishes no assignment release: one release of the old block. A point
/// that precedes the allocation, or that lies in another block, is kept.
///
/// The site moves only when its last use lies after the allocation
/// instruction in the source (AZ-0145, BACKEND-76; F1 of the review VERIFY-71):
/// the position of a site is the one of the statement of the ownership body
/// after which it releases, and the translation gives the event of an
/// allocation and its instruction the same position, the start of the
/// statement. A site at that position releases the value that allocation
/// defines (`own a = alloc int(1)`, then `a = alloc int(c)`: the first block
/// dies at its definition, and the site follows it, before the next
/// statement), and its point is sound as it stands; moved before the
/// allocation, it would release the slot before the block exists. A site
/// whose position lies after it is a read of the owner inside the statement,
/// the last use of the value the allocation replaces.
///
/// The rest of the block after the allocation must read none of the former
/// values of the owner: every value of the owner except the ones the
/// allocations from that instruction on define. A read there would need the
/// block the release frees, and the translation and the analysis disagree
/// ([`PlanError::ReadAfterAllocation`]). A value an allocation defines from
/// that instruction on is the new block, which the read after the allocation
/// is the last use of: it is not former (`a = alloc int(c)` then `return *a`).
fn before_allocation(
    function: &Function,
    explicit: &ExplicitFunction,
    position: &Position,
    owner: &PlanOwner,
    point: IrPoint,
) -> Result<IrPoint, PlanError> {
    let Some(statement) = statement_at(explicit, position) else {
        return Ok(point);
    };
    let uses_owner = |value: &ValueId| owner.values.contains(value);
    // Whether an instruction allocates a value of the owner.
    let allocates = |instruction: &azro_ir::Instruction| {
        matches!(instruction.op, azro_ir::Op::MemBlockAlloc { .. })
            && instruction.result.iter().any(uses_owner)
    };
    // The values of the owner the allocations define from the instruction
    // `index` of the block `label` on, the blocks in their order: the new
    // blocks. A value of the owner none of them defines is a former one, a
    // block allocated before that instruction or held on entry.
    let allocated_from = |label: &str, index: usize| {
        let mut from = HashSet::new();
        let mut reached = false;
        for block in &function.blocks {
            let skip = if reached {
                0
            } else if block.label.as_str() == label {
                reached = true;
                index
            } else {
                continue;
            };
            from.extend(
                block.instrs[skip..]
                    .iter()
                    .filter(|instruction| allocates(instruction))
                    .filter_map(|instruction| instruction.result.as_ref()),
            );
        }
        from
    };
    for block in &function.blocks {
        for (index, instruction) in block.instrs.iter().enumerate() {
            // The translation gives the event of an allocation and its
            // instruction the same position (`bind_owner`): that one is found
            // inside the statement.
            let allocated = allocates(instruction)
                && statement.contains(Position::new(
                    instruction.loc.line as usize,
                    instruction.loc.column as usize,
                ));
            if !allocated || point.block != block.label.as_str() || point.index <= index {
                continue;
            }
            // A site at the position of the allocation releases the value it
            // defines: its point stands.
            if *position
                <= Position::new(
                    instruction.loc.line as usize,
                    instruction.loc.column as usize,
                )
            {
                continue;
            }
            let new_values = allocated_from(block.label.as_str(), index);
            let former = |value: &ValueId| uses_owner(value) && !new_values.contains(value);
            let read_after = block.instrs[index + 1..]
                .iter()
                .any(|later| match &later.op {
                    azro_ir::Op::MemBlockRead { pointer } => former(pointer),
                    azro_ir::Op::MemBlockBorrow { owner: value }
                    | azro_ir::Op::MemBlockRelease { owner: value } => former(value),
                    _ => false,
                });
            if read_after {
                return Err(PlanError::ReadAfterAllocation {
                    function: explicit.name.clone(),
                    position: position.to_string(),
                    owner: owner.name.clone(),
                });
            }
            let before = IrPoint {
                block: block.label.to_string(),
                index,
            };
            return check(function, explicit, position, before);
        }
    }
    Ok(point)
}

/// The statement that holds `position`: the smallest one whose span contains
/// it, the header of a conditional before the conditional that holds it.
/// `None` when the position lies inside no statement.
fn statement_at<'e>(
    explicit: &'e ExplicitFunction,
    position: &Position,
) -> Option<&'e StatementPoint> {
    explicit
        .statements
        .iter()
        .filter(|statement| statement.contains(*position))
        .min_by_key(|statement| (statement.end, std::cmp::Reverse(statement.start)))
}

/// The point of the statement that holds `position`, `after` or `at`; a
/// position inside no statement is an error of the compiler, admitted for
/// the end position of the function alone, where it is the end of the
/// function (A7).
fn point_of(
    function: &Function,
    explicit: &ExplicitFunction,
    position: &Position,
    after: bool,
) -> Result<IrPoint, PlanError> {
    let point = match statement_at(explicit, position) {
        Some(statement) => {
            if after {
                statement.after.clone()
            } else {
                statement.at.clone()
            }
        }
        None if *position == explicit.end_position => explicit.end.clone(),
        None => {
            return Err(PlanError::NoStatement {
                function: explicit.name.clone(),
                position: position.to_string(),
            });
        }
    };
    check(function, explicit, position, point)
}

/// The `after` point of the statement that holds `position`.
fn after_of(
    function: &Function,
    explicit: &ExplicitFunction,
    position: &Position,
) -> Result<IrPoint, PlanError> {
    point_of(function, explicit, position, true)
}

/// The `at` point of the statement that holds `position`.
fn at_of(
    function: &Function,
    explicit: &ExplicitFunction,
    position: &Position,
) -> Result<IrPoint, PlanError> {
    point_of(function, explicit, position, false)
}

/// The labels of the blocks an edge from `entry` reaches, and the `err`
/// block when a reachable block raises: the blocks the lowering lowers
/// (`lower.rs`, `reachable_blocks`), decided here with the same predicate.
pub(crate) fn reachable(function: &Function) -> HashSet<&str> {
    let by_label: BTreeMap<&str, &azro_ir::Block> = function
        .blocks
        .iter()
        .map(|block| (block.label.as_str(), block))
        .collect();
    let mut seen = HashSet::new();
    let mut pending = vec!["entry"];
    let mut raising = false;
    while let Some(label) = pending.pop() {
        let Some(block) = by_label.get(label) else {
            continue;
        };
        if !seen.insert(label) {
            continue;
        }
        raising |= block
            .instrs
            .iter()
            .any(|instruction| raises(&instruction.op));
        // The catch target of a call is an edge of its block (AZ-0157).
        for instruction in &block.instrs {
            if let azro_ir::Op::Call {
                catch: Some(target),
                ..
            } = &instruction.op
            {
                pending.push(target.as_str());
            }
        }
        match &block.term {
            azro_ir::Terminator::Jump { target, .. } => pending.push(target.as_str()),
            azro_ir::Terminator::Br {
                then_edge,
                else_edge,
                ..
            } => {
                pending.push(then_edge.target.as_str());
                pending.push(else_edge.target.as_str());
            }
            azro_ir::Terminator::Ret { .. } | azro_ir::Terminator::RetErr => {}
            azro_ir::Terminator::Raise { .. }
            | azro_ir::Terminator::RaiseType { .. }
            | azro_ir::Terminator::RaiseUndefined { .. }
            | azro_ir::Terminator::RaiseErr { .. }
            | azro_ir::Terminator::RaiseValue { .. } => raising = true,
        }
    }
    if raising && by_label.contains_key(ERROR_BLOCK) {
        seen.insert(ERROR_BLOCK);
    }
    seen
}

/// Whether an instruction has an error edge to the `err` block: the rows of
/// `TYPED_IR.md` 4.1 to 4.12 whose Raises column is not "no", as the
/// lowering counts them (`lower.rs`, `raises`) and the verifier's V6. The
/// ladder of a function lies in that block, so the plan must agree with the
/// lowering on where it is lowered.
fn raises(op: &azro_ir::Op) -> bool {
    use azro_ir::{BinaryOp, Op};
    matches!(
        op,
        Op::Unbox { .. }
            | Op::LoadGlobal { .. }
            | Op::LoadLocal { .. }
            | Op::DynTruthy { .. }
            | Op::Binary {
                op: BinaryOp::IShl
                    | BinaryOp::IShr
                    | BinaryOp::ITrueDiv
                    | BinaryOp::IFloorDiv
                    | BinaryOp::IMod
                    | BinaryOp::FDiv
                    | BinaryOp::FFloorDiv
                    | BinaryOp::FMod,
                ..
            }
            | Op::Call { .. }
            | Op::DynCall { .. }
            | Op::Print { .. }
            | Op::DynBinop { .. }
            | Op::DynUnop { .. }
            | Op::MemBlockAlloc { .. }
            | Op::ListNew { .. }
            | Op::TupleNew { .. }
            | Op::ListLen { .. }
            | Op::StrGet { .. }
            | Op::StrSlice { .. }
            | Op::StrLen { .. }
            | Op::StrRepeat { .. }
            | Op::StrUpper { .. }
            | Op::StrSplit { .. }
            | Op::StrFind { .. }
            | Op::StrOrd { .. }
            | Op::IntChr { .. }
            | Op::IntHex { .. }
            | Op::ListGet { .. }
            | Op::ListSet { .. }
            | Op::ListAppend { .. }
            | Op::DictNew { .. }
            | Op::DictLen { .. }
            | Op::DictGet { .. }
            | Op::DictSet { .. }
            | Op::DictHas { .. }
            // The forms of a callback (AZ-0066): R38 returns a status and the
            // lowering takes the error edge on a failure. `fn.ref` raises nothing.
            | Op::ListMap { .. }
            | Op::ListFilter { .. }
            // The closure forms (AZ-0066, slice 2): R39 and R40 return a
            // status and the lowering takes the error edge on a failure.
            | Op::FnClosure { .. }
            | Op::ClosureGet { .. }
            // The class forms (AZ-0158): R46 to R50 return a status and the
            // lowering takes the error edge on a failure.
            | Op::ClassNew { .. }
            | Op::InstanceNew { .. }
            | Op::InstanceGet { .. }
            | Op::InstanceSet { .. }
            | Op::InstanceCall { .. }
    )
}

/// Whether the IR of `function` holds `point`: its block exists, an edge
/// from `entry` reaches it, and its index is at most the number of the
/// instructions of the block.
fn check(
    function: &Function,
    explicit: &ExplicitFunction,
    position: &Position,
    point: IrPoint,
) -> Result<IrPoint, PlanError> {
    let held = function
        .blocks
        .iter()
        .any(|block| block.label.as_str() == point.block && point.index <= block.instrs.len());
    if !held {
        return Err(PlanError::NoPoint {
            function: explicit.name.clone(),
            position: position.to_string(),
            point: format!("{}/{}", point.block, point.index),
        });
    }
    if !reachable(function).contains(point.block.as_str()) {
        return Err(PlanError::UnreachableBlock {
            function: explicit.name.clone(),
            position: position.to_string(),
            point: format!("{}/{}", point.block, point.index),
        });
    }
    Ok(point)
}

fn push_unique(
    map: &mut BTreeMap<IrPoint, Vec<ReleaseEntry>>,
    point: IrPoint,
    entry: ReleaseEntry,
) {
    let entries = map.entry(point).or_default();
    if !entries.contains(&entry) {
        entries.push(entry);
    }
}

fn into_releases(map: BTreeMap<IrPoint, Vec<ReleaseEntry>>) -> Vec<ReleasesAt> {
    map.into_iter()
        .map(|(point, entries)| ReleasesAt { point, entries })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use azro_ir::BLOCK_ALIGN;

    #[test]
    fn the_element_is_eight_bytes_and_the_alignment_eight() {
        assert_eq!(ELEMENT_SIZE, 8);
        assert_eq!(BLOCK_ALIGN, 8);
    }

    /// The five dict forms raise (R28 to R32 refuse a box, a key or a
    /// capacity, and R30 raises the error 18): the plan agrees with the
    /// lowering on their edge to the `err` block, `dict.set` included, which
    /// defines no value.
    #[test]
    fn the_dict_forms_raise() {
        use azro_ir::Op;
        let v = |name: &str| azro_ir::ValueId::from(name);
        for op in [
            Op::DictNew {
                keys: vec![v("k")],
                values: vec![v("x")],
            },
            Op::DictLen { dict: v("d") },
            Op::DictGet {
                dict: v("d"),
                key: v("k"),
            },
            Op::DictSet {
                dict: v("d"),
                key: v("k"),
                value: v("x"),
            },
            Op::DictHas {
                dict: v("d"),
                key: v("k"),
            },
        ] {
            assert!(raises(&op), "{op:?} raises");
        }
        assert!(!raises(&Op::ConstInt(1)));
    }
}

/// Whether `function` hands a box read from a module-level slot to a release
/// (AZ-0149). A `load.global` gives a box that carries a global handle or no
/// handle: the lowering gives that box no slot of the frame, so no exit
/// releases a handle for it, and R19 refuses a global handle anyway. The one
/// form that would hand such a box to a release is a `store.box` of the value
/// a `load.global` defines inside a function, which the translation never
/// emits: the module body alone stores into a module-level slot. The value
/// of the first such store, if any.
pub fn store_of_a_loaded_global(function: &Function) -> Option<String> {
    let loaded: BTreeSet<&str> = function
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .filter_map(|instruction| match (&instruction.result, &instruction.op) {
            (Some(result), Op::LoadGlobal { .. }) => Some(result.as_str()),
            _ => None,
        })
        .collect();
    function
        .blocks
        .iter()
        .flat_map(|block| block.instrs.iter())
        .find_map(|instruction| match &instruction.op {
            Op::StoreBox { operand, .. } if loaded.contains(operand.as_str()) => {
                Some(operand.to_string())
            }
            _ => None,
        })
}

#[cfg(test)]
mod global_handle_tests {
    use azro_ir::{
        Block, FnName, Function, Instruction, Label, Op, SlotId, SourceLoc, Terminator, Type,
        ValueId,
    };

    use super::store_of_a_loaded_global;

    /// A function of one block whose instructions are `ops`, each defining
    /// `r<i>`.
    fn function_of(ops: Vec<Op>) -> Function {
        Function {
            name: FnName::new("f".to_owned()),
            params: Vec::new(),
            result: Type::None,
            loc: None,
            slots: Vec::new(),
            blocks: vec![Block {
                label: Label::new("entry".to_owned()),
                params: Vec::new(),
                instrs: ops
                    .into_iter()
                    .enumerate()
                    .map(|(index, op)| Instruction {
                        result: Some(ValueId::new(format!("r{index}"))),
                        ty: None,
                        op,
                        loc: SourceLoc::new(2, 5),
                    })
                    .collect(),
                term: Terminator::RetErr,
            }],
        }
    }

    fn load() -> Op {
        Op::LoadGlobal {
            slot: SlotId::new("global.x".to_owned()),
        }
    }

    /// A function that prints a box read from a module-level slot releases
    /// nothing for it: no store hands the box to a release.
    #[test]
    fn a_box_loaded_from_a_module_level_slot_reaches_no_release() {
        let function = function_of(vec![
            load(),
            Op::Print {
                operand: ValueId::new("r0".to_owned()),
            },
        ]);
        assert_eq!(store_of_a_loaded_global(&function), None);
    }

    /// The form the rule forbids is seen: a store of the loaded box inside a
    /// function names the loaded value.
    #[test]
    fn a_store_of_a_loaded_box_is_named() {
        let function = function_of(vec![
            load(),
            Op::StoreBox {
                slot: SlotId::new("global.y".to_owned()),
                operand: ValueId::new("r0".to_owned()),
            },
        ]);
        assert_eq!(store_of_a_loaded_global(&function), Some("%r0".to_owned()));
    }
}

/// The values an instruction reads, in the order of its row.
fn reads(op: &Op) -> Vec<&ValueId> {
    match op {
        Op::ConstInt(_)
        | Op::ConstFloat(_)
        | Op::ConstBool(_)
        | Op::ConstStr(_)
        | Op::ConstNone
        | Op::LoadGlobal { .. }
        | Op::LoadLocal { .. }
        | Op::FnRef { .. } => Vec::new(),
        // The two reads of the pending error read no value (AZ-0157).
        Op::ErrTake | Op::ErrCode => Vec::new(),
        Op::Box { operand }
        | Op::Unbox { operand }
        | Op::KindTest { operand, .. }
        | Op::Truthy { operand }
        | Op::DynTruthy { operand }
        | Op::Unary { operand, .. }
        | Op::Print { operand }
        | Op::ValueText { operand }
        | Op::DictKeys { dict: operand }
        | Op::TypeName { operand }
        | Op::StrParseInt { operand }
        | Op::StrParseFloat { operand }
        | Op::DynUnop { operand, .. }
        | Op::MemBlockRead { pointer: operand }
        | Op::MemBlockAlloc { value: operand, .. }
        | Op::MemBlockBorrow { owner: operand }
        | Op::MemBlockRelease { owner: operand }
        | Op::ListLen { list: operand }
        | Op::DictLen { dict: operand }
        | Op::ClosureGet { env: operand, .. } => vec![operand],
        Op::StrGet { string, index }
        | Op::StrRepeat {
            string,
            count: index,
        } => {
            vec![string, index]
        }
        Op::StrSlice {
            string,
            start,
            stop,
            step,
        } => vec![string, start, stop, step],
        Op::StrLen { string } | Op::StrUpper { string } => vec![string],
        Op::StrOrd { string } => vec![string],
        Op::IntChr { operand } | Op::IntHex { operand } => vec![operand],
        Op::StrSplit { string, separator }
        | Op::StrFind {
            string,
            needle: separator,
        } => {
            vec![string, separator]
        }
        Op::StoreBox { operand, .. } => vec![operand],
        Op::Binary { lhs, rhs, .. }
        | Op::DynBinop { lhs, rhs, .. }
        | Op::ListGet {
            list: lhs,
            index: rhs,
        }
        | Op::DictGet {
            dict: lhs,
            key: rhs,
        }
        | Op::DictHas {
            dict: lhs,
            key: rhs,
        }
        | Op::ListAppend {
            list: lhs,
            value: rhs,
        }
        | Op::ListMap {
            list: lhs,
            callback: rhs,
        }
        | Op::ListFilter {
            list: lhs,
            callback: rhs,
        } => vec![lhs, rhs],
        Op::ListSet { list, index, value }
        | Op::DictSet {
            dict: list,
            key: index,
            value,
        } => vec![list, index, value],
        Op::Call { args, .. } => args.iter().collect(),
        Op::DynCall {
            callee,
            args,
            kwargs,
        } => std::iter::once(callee)
            .chain(args.iter())
            .chain(kwargs.iter().map(|kwarg| &kwarg.value))
            .collect(),
        Op::ListNew { elements } | Op::TupleNew { elements } => elements.iter().collect(),
        Op::DictNew { keys, values } => keys.iter().chain(values).collect(),
        Op::FnClosure { captured, .. } => captured.iter().collect(),
        // The class forms (AZ-0158): the base of a class, the class and the
        // arguments of a creation, an instance, the value of a store, and the
        // instance and the arguments of a method call.
        Op::ClassNew { base, .. } => base.iter().collect(),
        Op::InstanceNew { class, args } => std::iter::once(class).chain(args.iter()).collect(),
        Op::InstanceGet { instance, .. } => vec![instance],
        Op::InstanceSet {
            instance, value, ..
        } => vec![instance, value],
        Op::InstanceCall { instance, args, .. } => {
            std::iter::once(instance).chain(args.iter()).collect()
        }
    }
}

/// The labels the terminator of `block` enters and the arguments each of its
/// edges passes there.
fn edges(block: &azro_ir::Block) -> Vec<(&str, &[ValueId])> {
    match &block.term {
        azro_ir::Terminator::Jump { target, args, .. } => {
            vec![(target.as_str(), args.as_slice())]
        }
        azro_ir::Terminator::Br {
            then_edge,
            else_edge,
            ..
        } => vec![
            (then_edge.target.as_str(), then_edge.args.as_slice()),
            (else_edge.target.as_str(), else_edge.args.as_slice()),
        ],
        _ => Vec::new(),
    }
}

/// The values the terminator of a block reads besides the arguments of its
/// edges: the condition of a `br`, the value a `ret` returns and the operands
/// of a `raise.type`.
fn terminator_reads(term: &azro_ir::Terminator) -> Vec<&ValueId> {
    match term {
        azro_ir::Terminator::Br { cond, .. } => vec![cond],
        azro_ir::Terminator::Ret {
            value: Some(value), ..
        } => vec![value],
        azro_ir::Terminator::RaiseType { lhs, rhs, .. } => {
            std::iter::once(lhs).chain(rhs.iter()).collect()
        }
        azro_ir::Terminator::RaiseErr { code, text, .. } => vec![code, text],
        azro_ir::Terminator::RaiseValue { value, .. } => vec![value],
        _ => Vec::new(),
    }
}

/// The reachable blocks of a function, by label.
fn blocks_of<'a>(
    function: &'a Function,
    reachable: &HashSet<&'a str>,
) -> BTreeMap<&'a str, &'a azro_ir::Block> {
    function
        .blocks
        .iter()
        .filter(|block| reachable.contains(block.label.as_str()))
        .map(|block| (block.label.as_str(), block))
        .collect()
}

/// Which reachable blocks an edge of each reachable block enters.
fn successors<'a>(
    by_label: &BTreeMap<&'a str, &'a azro_ir::Block>,
) -> BTreeMap<&'a str, Vec<&'a str>> {
    by_label
        .iter()
        .map(|(label, block)| {
            (
                *label,
                edges(block)
                    .into_iter()
                    .map(|(target, _)| target)
                    .filter(|target| by_label.contains_key(*target))
                    .collect(),
            )
        })
        .collect()
}

/// The blocks each reachable block can reach through its edges, itself
/// included when an edge leads back to it.
fn reaches<'a>(
    successors: &BTreeMap<&'a str, Vec<&'a str>>,
) -> BTreeMap<&'a str, BTreeSet<&'a str>> {
    successors
        .keys()
        .map(|label| {
            let mut seen = BTreeSet::new();
            let mut pending: Vec<&str> = successors[*label].clone();
            while let Some(current) = pending.pop() {
                if seen.insert(current) {
                    pending.extend(successors[current].iter().copied());
                }
            }
            (*label, seen)
        })
        .collect()
}

/// The values live at the entry and at the exit of each reachable block of
/// `function`: a value is live at a point when a use of it is reached from
/// that point. The arguments of an edge are read by the terminator of their
/// block and a block parameter is defined at the entry of its block. The
/// error edge of a guarded call is an edge of its own (AZ-0157): the block
/// the call catches to is entered from the call alone, through no terminator,
/// so what that block reads on entry is live before the call ([`Self::step`]).
struct Liveness<'a> {
    by_label: BTreeMap<&'a str, &'a azro_ir::Block>,
    entry: BTreeMap<&'a str, BTreeSet<&'a str>>,
    exit: BTreeMap<&'a str, BTreeSet<&'a str>>,
}

/// The block a guarded call catches to: the target of the error edge of a
/// `call` with a catch target (AZ-0157), reached through no terminator.
fn catch_target(instruction: &azro_ir::Instruction) -> Option<&str> {
    match &instruction.op {
        Op::Call {
            catch: Some(target),
            ..
        } => Some(target.as_str()),
        _ => None,
    }
}

impl<'a> Liveness<'a> {
    /// The liveness of the reachable blocks of `function`, by fixpoint.
    fn of(function: &'a Function) -> Self {
        let reachable = reachable(function);
        let by_label = blocks_of(function, &reachable);
        let labels: Vec<&'a str> = by_label.keys().copied().collect();
        let mut liveness = Self {
            by_label,
            entry: labels
                .iter()
                .map(|label| (*label, BTreeSet::new()))
                .collect(),
            exit: labels
                .iter()
                .map(|label| (*label, BTreeSet::new()))
                .collect(),
        };
        let mut changed = true;
        while changed {
            changed = false;
            for label in labels.iter().rev() {
                let block = liveness.by_label[*label];
                let mut exit: BTreeSet<&'a str> = terminator_reads(&block.term)
                    .into_iter()
                    .map(ValueId::as_str)
                    .collect();
                for (target, args) in edges(block) {
                    let Some(target_block) = liveness.by_label.get(target) else {
                        continue;
                    };
                    exit.extend(args.iter().map(ValueId::as_str));
                    let defined: BTreeSet<&str> = target_block
                        .params
                        .iter()
                        .map(|param| param.name.as_str())
                        .collect();
                    exit.extend(
                        liveness.entry[target]
                            .iter()
                            .copied()
                            .filter(|value| !defined.contains(*value)),
                    );
                }
                changed |= exit != liveness.exit[*label];
                liveness.exit.insert(*label, exit);
                let mut live = liveness.exit[*label].clone();
                for instruction in block.instrs.iter().rev() {
                    liveness.step(&mut live, instruction);
                }
                for param in &block.params {
                    live.remove(param.name.as_str());
                }
                changed |= live != liveness.entry[*label];
                liveness.entry.insert(*label, live);
            }
        }
        liveness
    }

    /// One instruction walked backwards: its result is no longer live, its
    /// operands are, and the values the block a guarded call catches to reads
    /// on entry are live before the call, since its error edge leaves there.
    fn step(&self, live: &mut BTreeSet<&'a str>, instruction: &'a azro_ir::Instruction) {
        if let Some(result) = &instruction.result {
            live.remove(result.as_str());
        }
        live.extend(reads(&instruction.op).into_iter().map(ValueId::as_str));
        if let Some(caught) = catch_target(instruction).and_then(|target| self.entry.get(target)) {
            live.extend(caught.iter().copied());
        }
    }

    /// The values live right after the instruction `index` of the block
    /// `label`: what the rest of its block and its successors read.
    fn after(&self, label: &str, index: usize) -> BTreeSet<&'a str> {
        let block = self.by_label[label];
        let mut live = self.exit[label].clone();
        for instruction in block.instrs[index + 1..].iter().rev() {
            self.step(&mut live, instruction);
        }
        live
    }

    /// The values live right before the instruction `index` of the block
    /// `label`: what it reads and what is live after it.
    fn before(&self, label: &str, index: usize) -> BTreeSet<&'a str> {
        let mut live = self.after(label, index);
        self.step(&mut live, &self.by_label[label].instrs[index]);
        live
    }
}

/// Whether the lowering of `instruction` stores a handle into a slot of its
/// frame: `Some(true)` for a `call` or a `dyn.call`, whose store takes over
/// the handle the returned box carries (`lower.rs`,
/// `take_returned_handle`); `Some(false)` for an instruction that registers
/// a new handle at each of its executions (a concatenation, `list.new`,
/// `list.get`, `list.map`, `list.filter`, `dict.new`, `dict.get`,
/// `fn.closure`, `closure.get`, `value.text`); `None` for every other instruction.
fn handle_store(
    instruction: &azro_ir::Instruction,
    concatenations: &BTreeSet<&str>,
    built: &BTreeSet<&str>,
) -> Option<bool> {
    let result = instruction.result.as_ref().map(ValueId::as_str)?;
    match (&instruction.op, instruction.ty.as_ref()) {
        (Op::Call { .. }, Some(Type::Dynamic | Type::Union(_) | Type::Function)) => Some(true),
        (Op::Call { .. }, Some(Type::Str)) if built.contains(result) => Some(true),
        // The text of a pending error is a managed string whose handle the function releases (AZ-0157).
        (Op::ErrTake, _) => Some(true),
        // The text of a value registers a new handle at each of its executions (AZ-0161);
        // the keys of a dict and the name of a kind do too (AZ-0165).
        (Op::ValueText { .. }, _) => Some(false),
        // A scalar value, a slice and a repetition of a string register a new
        // handle at each of their executions (AZ-0164).
        (Op::StrGet { .. } | Op::StrSlice { .. } | Op::StrRepeat { .. }, _) => Some(false),
        // The `upper` of a string and its `split` register a new handle at
        // each of their executions (AZ-0171); `find` carries none.
        (Op::StrUpper { .. } | Op::StrSplit { .. }, _) => Some(false),
        (Op::DictKeys { .. }, _) => Some(false),
        (Op::TypeName { .. }, _) => Some(false),
        // The string of a code point and the hexadecimal of an int register a
        // new handle at each of their executions (AZ-0342).
        (Op::IntChr { .. } | Op::IntHex { .. }, _) => Some(false),
        (Op::DynCall { .. }, _) => Some(true),
        (
            Op::ListNew { .. }
            | Op::TupleNew { .. }
            | Op::ListGet { .. }
            | Op::ListMap { .. }
            | Op::ListFilter { .. }
            | Op::DictNew { .. }
            | Op::DictGet { .. }
            | Op::FnClosure { .. }
            | Op::ClosureGet { .. },
            _,
        ) => Some(false),
        // A concatenation the plan proves, and any arithmetic `dyn.binop`
        // (AZ-0354, B-74): R12 builds a string for two string operands, so
        // the result gets a slot; the lowering stores the handle it carries,
        // none for an `int`, a `float` or a `bool`.
        (Op::DynBinop { op, .. }, _) if concatenations.contains(result) || !op.is_comparison() => {
            Some(false)
        }
        _ => None,
    }
}

/// The blocks that dominate each reachable block, itself included: the entry
/// block, and a block no edge of a reachable block enters, by themselves
/// alone.
fn dominators<'a>(
    by_label: &BTreeMap<&'a str, &'a azro_ir::Block>,
) -> BTreeMap<&'a str, BTreeSet<&'a str>> {
    let universe: BTreeSet<&str> = by_label.keys().copied().collect();
    let mut predecessors: BTreeMap<&str, Vec<&str>> =
        by_label.keys().map(|label| (*label, Vec::new())).collect();
    for (label, block) in by_label {
        for (target, _) in edges(block) {
            if let Some(list) = predecessors.get_mut(target)
                && !list.contains(label)
            {
                list.push(label);
            }
        }
    }
    let mut dominators: BTreeMap<&str, BTreeSet<&str>> = by_label
        .keys()
        .map(|label| {
            (
                *label,
                if predecessors[label].is_empty() {
                    BTreeSet::from([*label])
                } else {
                    universe.clone()
                },
            )
        })
        .collect();
    let mut changed = true;
    while changed {
        changed = false;
        for (label, list) in &predecessors {
            if list.is_empty() {
                continue;
            }
            let mut common = universe.clone();
            for predecessor in list {
                common.retain(|block| dominators[predecessor].contains(block));
            }
            common.insert(label);
            if common != dominators[label] {
                dominators.insert(label, common);
                changed = true;
            }
        }
    }
    dominators
}

/// Whether the lowering of `instruction` opens a handle slot for its result
/// whatever its callees are, as [`handle_store`] tells it, with one exception:
/// the slot of a call whose result is a `str` exists only when its callee
/// builds the string it returns, which the function alone does not tell
/// ([`crate::abi::string_plan`] takes the result of such a call for a possible
/// built string), so the plan leaves that result to the exits. The
/// concatenations of a function are known from its own rows.
fn frame_slot(
    instruction: &azro_ir::Instruction,
    concatenations: &BTreeSet<&str>,
    built: &BTreeSet<&str>,
) -> Option<bool> {
    if matches!(instruction.op, Op::Call { .. }) && instruction.ty.as_ref() == Some(&Type::Str) {
        return None;
    }
    handle_store(instruction, concatenations, built)
}

/// The values whose box may carry the handle the slot of `result` holds: a
/// copy of `result` through a block parameter, the box of a call that
/// received such a value and may give it back with its handle, and the box of
/// a `box` or of an `unbox` to `str` of such a value, to a fixpoint. A value
/// produced by an instruction that registers a new handle is not one: its
/// box carries that handle alone.
fn holders<'a>(
    result: &'a str,
    by_label: &BTreeMap<&'a str, &'a azro_ir::Block>,
    concatenations: &BTreeSet<&str>,
    built: &BTreeSet<&str>,
) -> BTreeSet<&'a str> {
    let mut holders = BTreeSet::from([result]);
    let mut pending = vec![result];
    while let Some(current) = pending.pop() {
        let mut push = |value: &'a str| {
            if holders.insert(value) {
                pending.push(value);
            }
        };
        for block in by_label.values() {
            for (target, args) in edges(block) {
                let Some(target_block) = by_label.get(target) else {
                    continue;
                };
                for (position, argument) in args.iter().enumerate() {
                    if argument.as_str() == current
                        && let Some(param) = target_block.params.get(position)
                    {
                        push(param.name.as_str());
                    }
                }
            }
            for instruction in &block.instrs {
                let Some(defined) = &instruction.result else {
                    continue;
                };
                if !reads(&instruction.op)
                    .iter()
                    .any(|operand| operand.as_str() == current)
                {
                    continue;
                }
                let copied = handle_store(instruction, concatenations, built) == Some(true)
                    || matches!(instruction.op, Op::Box { .. })
                    || (matches!(instruction.op, Op::Unbox { .. })
                        && instruction.ty.as_ref() == Some(&Type::Str));
                if copied {
                    push(defined.as_str());
                }
            }
        }
    }
    holders
}

/// The instructions of `function` whose handle slot the lowering releases
/// before their store, by the value they define (AZ-0154). A slot holds the
/// handle of the last execution of its instruction; in a loop the store
/// overwrote the handle of the execution before, which stayed a root of the
/// thread until its end: one slot and one object per iteration. The handle is
/// released through R19 right before the store when the instruction runs
/// again and no value of the function still holds it:
///
/// - an instruction of a block no edge leads back to runs once per call of
///   its function, and its slot then holds no handle: nothing is released;
/// - a value of the function may hold the handle of the previous execution:
///   the result itself carried around the loop by a block parameter, a copy
///   of it, or the box of a call that received it and gave it back. Such a
///   value, defined before the instruction and read after it (for a call,
///   read by it too, since the callee may return the box it received), keeps
///   the handle: the store overwrites it as before.
///
/// The release never names a global handle: a slot of a frame holds a handle
/// of its thread alone, since the store of a call masks a global one.
///
/// A call whose result is a `str` is no site here ([`frame_slot`]): its slot
/// exists only when its callee builds the string it returns, which the
/// function alone does not tell, and the lowering consults this plan for a
/// maker whose slot exists alone (AZ-0196).
pub fn store_releases(function: &Function) -> BTreeSet<&str> {
    let strings = crate::abi::string_plan(function);
    let concatenations = &strings.concatenations;
    let built = &strings.built;
    let reachable = reachable(function);
    let by_label = blocks_of(function, &reachable);
    let sites: Vec<(&str, usize, &str, bool)> = by_label
        .iter()
        .flat_map(|(label, block)| {
            block
                .instrs
                .iter()
                .enumerate()
                .filter_map(move |(index, instruction)| {
                    let takes_over = frame_slot(instruction, concatenations, built)?;
                    Some((
                        *label,
                        index,
                        instruction.result.as_ref()?.as_str(),
                        takes_over,
                    ))
                })
        })
        .collect();
    if sites.is_empty() {
        return BTreeSet::new();
    }
    let successors = successors(&by_label);
    let reaches = reaches(&successors);
    let liveness = Liveness::of(function);
    let dominators = dominators(&by_label);
    // Where each value is defined: its block, and the index of its
    // instruction or `None` for a parameter of the block.
    let defined_at: BTreeMap<&str, (&str, Option<usize>)> =
        by_label
            .iter()
            .flat_map(|(label, block)| {
                block
                    .params
                    .iter()
                    .map(move |param| (param.name.as_str(), (*label, None)))
                    .chain(block.instrs.iter().enumerate().filter_map(
                        move |(index, instruction)| {
                            instruction
                                .result
                                .as_ref()
                                .map(|result| (result.as_str(), (*label, Some(index))))
                        },
                    ))
            })
            .collect();
    let mut releases = BTreeSet::new();
    for (label, index, result, takes_over) in sites {
        if !reaches[label].contains(label) {
            continue;
        }
        let live = if takes_over {
            liveness.before(label, index)
        } else {
            liveness.after(label, index)
        };
        let held = holders(result, &by_label, concatenations, built)
            .into_iter()
            .filter(|value| *value != result)
            .any(|value| {
                live.contains(value)
                    && defined_at.get(value).is_some_and(|(block, at)| {
                        if *block == label {
                            at.is_none_or(|at| at < index)
                        } else {
                            dominators[label].contains(*block)
                        }
                    })
            });
        if !held {
            releases.insert(result);
        }
    }
    releases
}

/// The stores of the module body into a module-level binding after which the
/// lowering releases the slots of the makers of the stored value (AZ-0177),
/// by the position of the store as the lowering writes it
/// (`@<function>/<block>/<index>`); the values of each entry are the makers
/// released, by the value they define.
///
/// The binding roots the value it receives (AZ-0149), and the slot of its
/// maker was a second root of it from the store to the exit of the module
/// body: a value the binding dropped later stayed reachable until then (rule
/// M5 kept the slot, and [`store_releases`] frees one only when its
/// instruction runs again, in a loop). The slot is released right after the
/// store, once the binding roots the value, when nothing reads that handle
/// after the store:
///
/// - the makers of the stored value are the instructions with a slot whose
///   handle the box of the operand may carry: the operand itself, or a copy
///   of it through a block parameter, a box or a call that gave it back
///   ([`holders`]);
/// - a maker is released when no value that may carry the handle of its
///   slot is live after the store: an operand read again later, by a print
///   or a second store, keeps its slot in place as before;
/// - a store that stands in a loop releases nothing here: it would release
///   the handle once and call R19 on the empty slot at each of its next
///   executions, and the slot of a maker of the loop is governed by the
///   loop rule ([`store_releases`], AZ-0154), which frees it before the
///   next store of its instruction. A store outside every loop runs once
///   per run of the module body, so each handle is released exactly once,
///   and a maker of a loop releases its last handle there, where the loop
///   rule never runs again.
///
/// The store ends the statement that built the value: once the binding
/// drops it, a pause reclaims it, and no value a name holds no longer is
/// kept to the exit of the module body. The locals of a function store into
/// no module-level slot and nothing changes for them; the slot of a maker
/// the loop rule frees is left to it. A box that carries no handle opens no
/// slot: the lowered store of a scalar names no release. The values read
/// through the binding are the box of its LLVM global, rooted by the
/// binding alone, so a value stays readable as long as the binding holds
/// it, however many times it is read.
pub fn binding_releases(function: &Function) -> BTreeMap<String, Vec<&str>> {
    let strings = crate::abi::string_plan(function);
    let concatenations = &strings.concatenations;
    let built = &strings.built;
    let reachable = reachable(function);
    let by_label = blocks_of(function, &reachable);
    // The instructions with a slot, by the value they define.
    let makers: Vec<&str> = by_label
        .values()
        .flat_map(|block| block.instrs.iter())
        .filter(|instruction| frame_slot(instruction, concatenations, built).is_some())
        .filter_map(|instruction| instruction.result.as_ref().map(ValueId::as_str))
        .collect();
    // The stores into a module-level slot, with their block and index.
    let stores: Vec<(&str, usize, &str)> =
        by_label
            .iter()
            .flat_map(|(label, block)| {
                block.instrs.iter().enumerate().filter_map(
                    |(index, instruction)| match &instruction.op {
                        Op::StoreBox { operand, .. } => Some((*label, index, operand.as_str())),
                        _ => None,
                    },
                )
            })
            .collect();
    if stores.is_empty() {
        return BTreeMap::new();
    }
    let reaches = reaches(&successors(&by_label));
    let liveness = Liveness::of(function);
    // The values whose box may carry the handle of each maker's slot, built
    // once per maker on its first store.
    let mut carriers_of: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    let mut releases = BTreeMap::new();
    for (label, index, operand) in stores {
        if reaches[label].contains(label) {
            continue;
        }
        let live = liveness.after(label, index);
        let mut released = Vec::new();
        for maker in &makers {
            let carriers = carriers_of
                .entry(*maker)
                .or_insert_with(|| holders(maker, &by_label, concatenations, built));
            if carriers.contains(operand) && !carriers.iter().any(|value| live.contains(*value)) {
                released.push(*maker);
            }
        }
        if !released.is_empty() {
            releases.insert(
                format!("@{}/{label}/{index}", function.name.as_str()),
                released,
            );
        }
    }
    releases
}

/// The temporaries of the module body released at the end of their statement
/// (AZ-0184), as the lowering reads them.
pub struct TemporaryReleases<'a> {
    /// The makers released right after the instruction that ends their
    /// statement, by the position of that instruction as the lowering writes
    /// it (`@<function>/<block>/<index>`); the values are the makers, by the
    /// value they define.
    at: BTreeMap<String, Vec<&'a str>>,
    /// Every maker of `at`, in the order of the blocks and of their rows.
    makers: Vec<&'a str>,
}

impl<'a> TemporaryReleases<'a> {
    /// The makers released right after the instruction at `position`, if the
    /// plan names any.
    pub fn at(&self, position: &str) -> &[&'a str] {
        self.at.get(position).map_or(&[], Vec::as_slice)
    }

    /// Every maker released at the end of its statement: a normal exit of the
    /// module body releases none of their slots, which hold no handle there.
    pub fn makers(&self) -> &[&'a str] {
        &self.makers
    }
}

/// The temporaries of the module body released at the end of their statement
/// (AZ-0184). A value no name ever holds — a list literal printed at once,
/// the result of a `map`, a concatenation read by no binding — kept the
/// handle in the slot of its maker to the exit of the module body, a root of
/// a value nothing read any more. The handle is released through R19 right
/// after the last instruction of the statement that made it, once the
/// services of the statement succeeded, and the slot takes the handle that
/// names none; a normal exit then releases the handles still live, a
/// temporary released at its statement nowhere else. An error exit releases
/// every slot: it may stop a statement before its temporary is released.
///
/// - a temporary is a maker of the module body — an instruction whose
///   lowering stores a handle into a slot of the frame — whose value is dead
///   at the end of its statement: no value that may carry the handle of its
///   slot ([`holders`]) is read after the last instruction of the line of
///   its maker in its block. A value a name holds and reads again — a
///   binding of the module body handed to a later statement — is live there
///   and keeps its slot to the exit, as before;
/// - a maker a store into a binding already releases ([`binding_releases`])
///   is not touched twice: the binding roots its value from the store on;
/// - a maker of a loop is left to the loop rule ([`store_releases`]): its
///   slot runs again, and a value of one iteration may still be read by the
///   next;
/// - a call whose result is a `str` is no maker here ([`frame_slot`]): its
///   slot depends on its callee, which the function alone does not tell.
///
/// A value a raising terminator reads, the text of a `raise.err` or the box
/// of a `raise.value`, is live up to that terminator. The statement of a
/// maker is read from the location of its row: the rows
/// of its line in its block. A statement whose value crosses the boundary of
/// a block, a conditional expression, holds it live. The module body alone
/// is served: the locals of a function release nothing here.
pub fn temporary_releases(function: &Function) -> TemporaryReleases<'_> {
    let mut plan = TemporaryReleases {
        at: BTreeMap::new(),
        makers: Vec::new(),
    };
    if function.name.as_str() != MODULE_BODY {
        return plan;
    }
    let strings = crate::abi::string_plan(function);
    let concatenations = &strings.concatenations;
    let built = &strings.built;
    let reachable = reachable(function);
    let by_label = blocks_of(function, &reachable);
    // The makers a store into a binding releases.
    let bound: BTreeSet<&str> = binding_releases(function).into_values().flatten().collect();
    let reaches = reaches(&successors(&by_label));
    let liveness = Liveness::of(function);
    // The values whose box may carry the handle of each maker's slot, built
    // once per maker.
    let mut carriers_of: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for (label, block) in &by_label {
        if reaches[label].contains(label) {
            continue;
        }
        for instruction in &block.instrs {
            if frame_slot(instruction, concatenations, built).is_none() {
                continue;
            }
            let Some(maker) = instruction.result.as_ref().map(ValueId::as_str) else {
                continue;
            };
            if bound.contains(maker) {
                continue;
            }
            let end = block
                .instrs
                .iter()
                .rposition(|other| other.loc.line == instruction.loc.line)
                .unwrap_or_else(|| unreachable!("a maker is a row of its own line"));
            let live = liveness.after(label, end);
            let carriers = carriers_of
                .entry(maker)
                .or_insert_with(|| holders(maker, &by_label, concatenations, built));
            if carriers.iter().any(|value| live.contains(*value)) {
                continue;
            }
            plan.makers.push(maker);
            plan.at
                .entry(format!("@{}/{label}/{end}", function.name.as_str()))
                .or_default()
                .push(maker);
        }
    }
    plan
}

/// The built values of an ordinary function released at their last use on
/// every path (AZ-0099, slice 4f), as the lowering reads them.
pub struct LastUseReleases<'a> {
    /// The makers released before the instruction at a position of the Typed
    /// IR as the lowering writes it (`@<function>/<block>/<index>`): the
    /// instruction of that index, or the terminator of the block when the
    /// index is the number of its instructions. The values are the makers, by
    /// the value they define.
    at: BTreeMap<String, Vec<&'a str>>,
    /// Every maker of `at`, once each, in the order of the blocks and rows.
    makers: Vec<&'a str>,
}

impl<'a> LastUseReleases<'a> {
    /// The makers released before the instruction at `position`, if the plan
    /// names any.
    pub fn at(&self, position: &str) -> &[&'a str] {
        self.at.get(position).map_or(&[], Vec::as_slice)
    }

    /// Every built value the plan releases at its last use, once each.
    pub fn makers(&self) -> &[&'a str] {
        &self.makers
    }

    /// Every release point with the makers it releases, in the order of the
    /// positions.
    pub fn positions(&self) -> impl Iterator<Item = (&str, &[&'a str])> {
        self.at
            .iter()
            .map(|(position, makers)| (position.as_str(), makers.as_slice()))
    }
}

/// Whether a terminator ends the function: every path that takes it reaches
/// an exit, and every exit releases each slot of the frame (rule M5), so a
/// value that dies in its block is released there already.
fn ends_function(term: &azro_ir::Terminator) -> bool {
    !matches!(
        term,
        azro_ir::Terminator::Jump { .. } | azro_ir::Terminator::Br { .. }
    )
}

/// The built values of an ordinary function released at their last use on
/// every path (AZ-0099, slice 4f). A maker — an instruction whose lowering
/// stores a handle into a slot of the frame ([`frame_slot`]) — kept its
/// handle in that slot from its last use to an exit of the function, which
/// released it: a root of a value nothing read any more, for the rest of a
/// conditional, of a loop or of the body of a function that runs long. The
/// handle is released through R19 at the last use of the value on each path
/// instead, and the slot takes the handle that names none, so no exit
/// releases it again and a later execution of the maker finds the slot empty.
///
/// A value is dead at a point when no value that may carry the handle of its
/// slot ([`holders`]) is live there ([`Liveness`], the catch block of a
/// guarded call included). The value dies in a block when a carrier of it is
/// live at the entry of the block or made in it, and none is live at its
/// exit: that block releases the slot right after its last instruction
/// before which a carrier is live, the maker itself when nothing reads the
/// value after it. A block where the value is dead at its exit because a
/// predecessor kept it live for another successor — the arm of a conditional
/// that does not read it, the edge that leaves a loop — is a death block too:
/// the release stands at its entry. The block a guarded call catches to is
/// entered through the error edge of the call alone: a value it reads is
/// live before the call and dies in it, and the normal path releases the
/// slot after the call. So every path from the maker to an exit
/// passes through exactly one release of its slot after the last use on that
/// path, and a path that never ran the maker finds the slot empty there,
/// which R19 accepts.
///
/// The module body is not served here: its temporaries are released at the
/// end of their statement ([`temporary_releases`]), its bound values by the
/// store into their binding ([`binding_releases`]) and its makers of a loop
/// before their next store ([`store_releases`]). The exits of a function
/// release what is still live there, a returned box leaving with its handle;
/// the error return releases every slot. The rule of the loop still runs:
/// before the next store of a maker in a loop it finds the slot empty where
/// the last use released it.
pub fn last_use_releases(function: &Function) -> LastUseReleases<'_> {
    let mut plan = LastUseReleases {
        at: BTreeMap::new(),
        makers: Vec::new(),
    };
    if function.name.as_str() == MODULE_BODY {
        return plan;
    }
    let strings = crate::abi::string_plan(function);
    let concatenations = &strings.concatenations;
    let built = &strings.built;
    let reachable = reachable(function);
    let by_label = blocks_of(function, &reachable);
    // The makers with their block and index.
    let makers: Vec<(&str, usize, &str)> = by_label
        .iter()
        .flat_map(|(label, block)| {
            block
                .instrs
                .iter()
                .enumerate()
                .filter(|(_, instruction)| frame_slot(instruction, concatenations, built).is_some())
                .filter_map(move |(index, instruction)| {
                    instruction
                        .result
                        .as_ref()
                        .map(|result| (*label, index, result.as_str()))
                })
        })
        .collect();
    if makers.is_empty() {
        return plan;
    }
    let liveness = Liveness::of(function);
    // The blocks an edge enters, the error edge of a guarded call included.
    let mut predecessors: BTreeMap<&str, Vec<&str>> =
        by_label.keys().map(|label| (*label, Vec::new())).collect();
    for (label, block) in &by_label {
        for (target, _) in edges(block) {
            if let Some(list) = predecessors.get_mut(target) {
                list.push(label);
            }
        }
        for target in block.instrs.iter().filter_map(catch_target) {
            if let Some(list) = predecessors.get_mut(target) {
                list.push(label);
            }
        }
    }
    let mut carriers_of: BTreeMap<&str, BTreeSet<&str>> = BTreeMap::new();
    for (home, index, maker) in makers.iter().copied() {
        let carriers = carriers_of
            .entry(maker)
            .or_insert_with(|| holders(maker, &by_label, concatenations, built));
        let live = |set: &BTreeSet<&str>| set.iter().any(|value| carriers.contains(value));
        for (label, block) in &by_label {
            // An exit releases every slot.
            if ends_function(&block.term) || live(&liveness.exit[*label]) {
                continue;
            }
            // The value dies here: it is made in this block, read in it, or
            // a predecessor hands it over live.
            if *label != home
                && !live(&liveness.entry[*label])
                && !predecessors[*label]
                    .iter()
                    .any(|before| live(&liveness.exit[*before]))
            {
                continue;
            }
            // Right after the last instruction before which a carrier is
            // live; the maker itself when nothing reads the value after it.
            let mut at = if *label == home { index + 1 } else { 0 };
            for position in 0..block.instrs.len() {
                if live(&liveness.before(label, position)) {
                    at = position + 1;
                }
            }
            if !plan.makers.contains(&maker) {
                plan.makers.push(maker);
            }
            plan.at
                .entry(format!("@{}/{label}/{at}", function.name.as_str()))
                .or_default()
                .push(maker);
        }
    }
    plan
}

#[cfg(test)]
mod store_release_tests {
    use std::collections::BTreeMap;

    use super::store_releases;

    /// The functions of the program `source`, by name, after the translation
    /// of the native entry.
    pub(super) fn functions(source: &str) -> BTreeMap<String, azro_ir::Function> {
        let module = azro_parser::parse(source).expect("the source parses");
        let translated =
            azro_verify_pipeline::translate_module_with_ownership(&module, "program", source)
                .expect("the source translates");
        translated
            .module
            .functions
            .into_iter()
            .map(|function| (function.name.as_str().to_owned(), function))
            .collect()
    }

    /// The rows of the instructions of `function` whose slot is released
    /// before their store.
    fn released_rows(source: &str, function: &str) -> Vec<String> {
        let function = &functions(source)[function];
        let released = store_releases(function);
        function
            .blocks
            .iter()
            .flat_map(|block| &block.instrs)
            .filter(|instruction| {
                instruction
                    .result
                    .as_ref()
                    .is_some_and(|result| released.contains(result.as_str()))
            })
            .map(|instruction| format!("{:?}", instruction.op))
            .collect()
    }

    /// An instruction outside every loop runs once per call: its slot holds
    /// no handle at its store and nothing is released.
    #[test]
    fn an_instruction_outside_every_loop_releases_nothing() {
        assert_eq!(
            released_rows("? [1, 2]\n? {'a': 1}\n", "module"),
            Vec::<String>::new()
        );
    }

    /// A list literal built again in a loop releases the handle of its
    /// previous execution before its store.
    #[test]
    fn a_list_literal_of_a_loop_body_is_released_before_its_store() {
        let rows = released_rows(
            "let i = 0\nwhile i < 3\n    let xs = [i, i]\n    ? xs\n    i = i + 1\n",
            "module",
        );
        assert_eq!(rows.len(), 1, "{rows:?}");
        assert!(rows[0].starts_with("ListNew"), "{rows:?}");
    }

    /// A call overwritten in a loop: the result assigned again to a binding
    /// read before the assignment releases; one read after the assignment
    /// keeps the handle, since the binding of the iteration before is still
    /// read.
    #[test]
    fn a_call_result_overwritten_in_a_loop_is_released_unless_still_read() {
        let source = "fn make(n)\n    return [n]\nfn run()\n    let i = 0\n    while i < 3\n        let g = make(i)\n        \
                      ? g\n        i = i + 1\nrun()\n";
        let rows = released_rows(source, "run");
        assert_eq!(rows.len(), 1, "{rows:?}");
        assert!(rows[0].starts_with("Call"), "{rows:?}");
    }

    /// A concatenation in the body of a `while` loop releases the handle of
    /// the iteration before: the binding is read by the concatenation, before
    /// the store, and by nothing after it.
    #[test]
    fn a_concatenation_of_a_while_body_is_released_before_its_store() {
        let source = "s = \"a\"\nn = 0\nwhile n < 2:\n    s = s + \"b\"\n    n = n + 1\n\
                      ? s == \"abb\"\n? s\n";
        let rows = released_rows(source, "module");
        assert_eq!(rows.len(), 1, "{rows:?}");
        assert!(rows[0].starts_with("DynBinop"), "{rows:?}");
    }

    /// A call whose result is a `str` and whose callee returns a static
    /// string opens no slot; the loop rule names no site for it, although
    /// the single-function string plan takes the result for a possible built
    /// string (AZ-0196). Before, the plan named the call without a slot.
    #[test]
    fn a_str_call_of_a_static_callee_in_a_loop_is_no_site() {
        let source = "fn pick(n)\n    if n\n        return \"zed\"\n    return \"abc\"\nlet i = 0\n\
                      while i < 3\n    let s = pick(i)\n    ? s\n    i = i + 1\n";
        let rows = released_rows(source, "module");
        assert!(rows.is_empty(), "{rows:?}");
    }

    /// A `for` body holding a list literal and a read of a dict by a key:
    /// the two release; the dict built before the loop does not.
    #[test]
    fn a_for_body_holding_a_list_literal_and_a_dict_read_releases_before_each_store() {
        let source = "fn run()\n    let d = {1: 10, 2: 20, 3: 30}\n    let total = 0\n    \
                      for x in [1, 2, 3]\n        let xs = [x]\n        let v = d[x]\n        \
                      total = total + v\n    return total\n? run()\n";
        let rows = released_rows(source, "run");
        assert_eq!(
            rows.iter().filter(|row| row.starts_with("DictGet")).count(),
            1,
            "{rows:?}"
        );
        assert!(
            rows.iter().any(|row| row.starts_with("ListNew")),
            "{rows:?}"
        );
        assert!(
            !rows.iter().any(|row| row.starts_with("DictNew")),
            "{rows:?}"
        );
    }
}

#[cfg(test)]
mod binding_release_tests {
    use super::binding_releases;
    use super::store_release_tests::functions;

    /// The stores of the module body of `source` followed by a release, as
    /// `(the position of the store, the instructions whose slot it
    /// releases)`: the position of the store is that of its row of the
    /// Typed IR, which the entry of the plan must name.
    fn released(source: &str) -> Vec<(String, Vec<String>)> {
        let function = &functions(source)["module"];
        let defined = |value: &str| {
            function
                .blocks
                .iter()
                .flat_map(|block| block.instrs.iter())
                .find(|instruction| {
                    instruction
                        .result
                        .as_ref()
                        .is_some_and(|result| result.as_str() == value)
                })
                .unwrap_or_else(|| panic!("{value} names no instruction"))
        };
        binding_releases(function)
            .into_iter()
            .map(|(position, makers)| {
                // The position is `@<function>/<block>/<index>`: the store it
                // names stands there.
                let mut parts = position.trim_start_matches('@').split('/');
                let name = parts.next().unwrap_or_default();
                let block = parts.next().unwrap_or_default();
                let index: usize = parts
                    .next()
                    .unwrap_or_default()
                    .parse()
                    .unwrap_or_else(|error| panic!("{position}: {error}"));
                assert_eq!(name, function.name.as_str(), "{position}");
                let store = function
                    .blocks
                    .iter()
                    .find(|candidate| candidate.label.as_str() == block)
                    .unwrap_or_else(|| panic!("{position}: no block {block}"))
                    .instrs
                    .get(index)
                    .unwrap_or_else(|| panic!("{position}: no instruction {index}"));
                assert!(
                    matches!(store.op, azro_ir::Op::StoreBox { .. }),
                    "{position}: {:?}",
                    store.op
                );
                let rows = makers
                    .iter()
                    .map(|maker| {
                        let text = format!("{:?}", defined(maker).op);
                        text.split([' ', '(']).next().unwrap_or_default().to_owned()
                    })
                    .collect();
                (store.loc.to_string(), rows)
            })
            .collect::<Vec<_>>()
    }

    /// A list built by the module body is released by the store that binds
    /// it: the binding roots it from then on. The store of a scalar into the
    /// binding names no release.
    #[test]
    fn a_list_built_by_the_module_body_is_released_by_the_store_into_its_binding() {
        assert_eq!(
            released("xs = [1, 2]\nxs = 5\nfn f()\n    ? xs\nf()\n? xs\n"),
            vec![("@1:1".to_owned(), vec!["ListNew".to_owned()])]
        );
    }

    /// A scalar and a static string carry no handle: no maker, no release.
    #[test]
    fn a_store_of_a_scalar_or_a_static_string_names_no_release() {
        assert!(released("x = 1\ns = \"a\"\nfn f()\n    ? x + len(s)\n? f()\n").is_empty());
    }

    /// A value the module body reads again after its store keeps its slot:
    /// the local of the module body hands the list to a print after the
    /// binding received it.
    #[test]
    fn a_value_read_after_its_store_keeps_its_slot() {
        assert!(
            released("xs = [1]\nys = xs\nxs = 0\n? ys\nfn f()\n    return ys\n? f()\n").is_empty()
        );
    }

    /// A value bound twice: the first store keeps the slot, since the second
    /// reads the value, and the second releases it.
    #[test]
    fn a_value_stored_into_two_bindings_is_released_by_its_last_store() {
        let source = "fn make(n)\n    return x => x + n\ng = make(2)\nh = g\ng = make(3)\n\
                      fn f()\n    return g(1) + h(1)\n? f()\n";
        assert_eq!(
            released(source),
            [
                ("@4:1".to_owned(), vec!["Call".to_owned()]),
                ("@5:1".to_owned(), vec!["Call".to_owned()]),
            ]
        );
    }

    /// A binding assigned again takes a new list: each store releases the
    /// maker of its own value, and the store of the scalar nothing.
    #[test]
    fn a_binding_assigned_again_releases_each_list_by_its_own_store() {
        assert_eq!(
            released("xs = [1]\nxs = [2]\nxs = 0\nfn f()\n    ? xs\nf()\n"),
            [
                ("@1:1".to_owned(), vec!["ListNew".to_owned()]),
                ("@2:1".to_owned(), vec!["ListNew".to_owned()]),
            ]
        );
    }

    /// An element read from a dict and the result of a call are released by
    /// their store; the dict itself, read again by the module body, is not.
    #[test]
    fn an_element_read_and_a_call_result_are_released_by_their_store() {
        assert_eq!(
            released(
                "d = {\"a\": [1, 2]}\nxs = d[\"a\"]\nfn make(n)\n    return [n]\nys = make(3)\n\
                 fn f()\n    ? xs\n    ? ys\n    ? d\nf()\n"
            ),
            [
                ("@2:1".to_owned(), vec!["DictGet".to_owned()]),
                ("@5:1".to_owned(), vec!["Call".to_owned()]),
            ]
        );
    }

    /// A built string, a read of a dict by a key and a concatenation of the
    /// module body follow the rule: the concatenation bound once is released.
    #[test]
    fn a_built_string_bound_by_the_module_body_is_released_by_its_store() {
        assert_eq!(
            released("s = \"a\" + \"b\"\nfn f()\n    ? s[0]\n? f()\n"),
            vec![("@1:1".to_owned(), vec!["DynBinop".to_owned()])]
        );
    }

    /// A store in a loop releases nothing: the loop rule frees the slot of
    /// the concatenation of the body before its next store. The first store
    /// hands its value to the loop as a block parameter, which keeps it.
    #[test]
    fn a_store_in_a_loop_releases_nothing() {
        assert!(
            released(
                "s = \"a\" + \"b\"\nlet i = 0\nwhile i < 3\n    s = \"c\" + \"d\"\n    i = i + 1\n\
             fn f()\n    return len(s)\n? f()\n"
            )
            .is_empty()
        );
    }

    /// The plan frees the slot of the maker wherever the binding is read:
    /// a function reads the binding twice through its LLVM global, and the
    /// module body reads nothing of the value after the store.
    #[test]
    fn a_binding_a_function_reads_twice_is_released_once_its_store_is_done() {
        assert_eq!(
            released("xs = [1, 2]\nfn f()\n    ? xs\n    ? xs\nf()\n"),
            vec![("@1:1".to_owned(), vec!["ListNew".to_owned()])]
        );
    }

    /// A function of the file stores into no module-level slot: its locals
    /// release nothing here, and the module body of the program neither.
    #[test]
    fn a_function_stores_into_no_module_level_slot() {
        let source = "fn run()\n    let xs = [1, 2]\n    ? xs\nrun()\n";
        let functions = functions(source);
        assert!(binding_releases(&functions["run"]).is_empty());
        assert!(binding_releases(&functions["module"]).is_empty());
    }
}

#[cfg(test)]
mod temporary_release_tests {
    use super::binding_releases;
    use super::store_release_tests::functions;
    use super::temporary_releases;

    /// The temporaries of the module body of `source` released at the end of
    /// their statement, as `(the location of the instruction that ends the
    /// statement, the instructions whose slot it releases)`: the position of
    /// the end is that of a row of the Typed IR, which the entry of the plan
    /// must name, and the statement must be the one of each maker.
    fn released(source: &str) -> Vec<(String, Vec<String>)> {
        let function = &functions(source)["module"];
        let instruction_at = |block: &str, index: usize| {
            function
                .blocks
                .iter()
                .find(|candidate| candidate.label.as_str() == block)
                .unwrap_or_else(|| panic!("no block {block}"))
                .instrs
                .get(index)
                .unwrap_or_else(|| panic!("no instruction {index} in {block}"))
        };
        let defined = |value: &str| {
            function
                .blocks
                .iter()
                .flat_map(|block| block.instrs.iter())
                .find(|instruction| {
                    instruction
                        .result
                        .as_ref()
                        .is_some_and(|result| result.as_str() == value)
                })
                .unwrap_or_else(|| panic!("{value} names no instruction"))
        };
        let mut releases: Vec<(usize, usize, String, Vec<String>)> = temporary_releases(function)
            .at
            .iter()
            .map(|(position, makers)| {
                // The position is `@<function>/<block>/<index>`: the
                // instruction that ends the statement stands there.
                let mut parts = position.trim_start_matches('@').split('/');
                let name = parts.next().unwrap_or_default();
                let block = parts.next().unwrap_or_default();
                let index: usize = parts
                    .next()
                    .unwrap_or_default()
                    .parse()
                    .unwrap_or_else(|error| panic!("{position}: {error}"));
                assert_eq!(name, function.name.as_str(), "{position}");
                let order = function
                    .blocks
                    .iter()
                    .position(|candidate| candidate.label.as_str() == block)
                    .unwrap_or_else(|| panic!("no block {block}"));
                let end = instruction_at(block, index);
                for maker in makers {
                    assert_eq!(
                        defined(maker).loc.line,
                        end.loc.line,
                        "{position}: {maker} is made on the line of the statement it ends"
                    );
                }
                let rows = makers
                    .iter()
                    .map(|maker| {
                        let text = format!("{:?}", defined(maker).op);
                        text.split([' ', '(']).next().unwrap_or_default().to_owned()
                    })
                    .collect();
                (order, index, end.loc.to_string(), rows)
            })
            .collect();
        releases.sort();
        releases
            .into_iter()
            .map(|(_, _, loc, rows)| (loc, rows))
            .collect()
    }

    /// The slots a normal exit of the module body of `source` does not
    /// release: one per temporary released at the end of its statement.
    fn emptied(source: &str) -> usize {
        temporary_releases(&functions(source)["module"])
            .makers()
            .len()
    }

    /// Two lists printed at once are each released at the end of the
    /// statement that printed them: the last instruction of each line.
    #[test]
    fn a_list_printed_at_once_is_released_at_the_end_of_its_statement() {
        assert_eq!(
            released("? [1, 2]\n? [3, 4]\n"),
            [
                ("@1:1".to_owned(), vec!["ListNew".to_owned()]),
                ("@2:1".to_owned(), vec!["ListNew".to_owned()]),
            ]
        );
        assert_eq!(emptied("? [1, 2]\n? [3, 4]\n"), 2);
    }

    /// The result of a `map` printed at once is a temporary; the list it
    /// maps is read by a later statement and keeps its slot.
    #[test]
    fn the_result_of_a_map_printed_at_once_is_a_temporary() {
        assert_eq!(
            released("xs = [1, 2]\n? xs.map(x => x + 1)\n"),
            [("@2:1".to_owned(), vec!["ListMap".to_owned()])]
        );
    }

    /// A value a name reads again is no temporary: the binding of the module
    /// body hands its list to two later statements, which keep its slot to the
    /// exit as before.
    #[test]
    fn a_value_a_name_reads_again_keeps_its_slot() {
        assert!(released("xs = [1]\n? xs\n? xs\n").is_empty());
        assert_eq!(emptied("xs = [1]\n? xs\n? xs\n"), 0);
    }

    /// A temporary consumed by a statement is released at its end: a list
    /// read by `len`, a read of a dict and a concatenation printed at once,
    /// a dict printed and never read again.
    #[test]
    fn a_temporary_consumed_by_its_statement_is_released_at_its_end() {
        assert_eq!(
            released("? len([1, 2]) + 1\n"),
            [("@1:1".to_owned(), vec!["ListNew".to_owned()])]
        );
        assert_eq!(
            released("d = {\"a\": 1}\n? d[\"a\"]\n? d\n"),
            [("@2:1".to_owned(), vec!["DictGet".to_owned()])]
        );
        assert_eq!(
            released("xs = [1]\n? xs[0]\n? xs\n"),
            [("@2:1".to_owned(), vec!["ListGet".to_owned()])]
        );
        assert_eq!(
            released("? \"a\" + \"b\"\n"),
            [("@1:1".to_owned(), vec!["DynBinop".to_owned()])]
        );
        assert_eq!(
            released("? {\"a\": 1}\n"),
            [("@1:1".to_owned(), vec!["DictNew".to_owned()])]
        );
    }

    /// Every maker of a statement is released at its end: the two lists of a
    /// list and the list itself, through one release point.
    #[test]
    fn every_maker_of_a_statement_is_released_at_its_end() {
        assert_eq!(
            released("? [[1], [2]]\n"),
            [(
                "@1:1".to_owned(),
                vec![
                    "ListNew".to_owned(),
                    "ListNew".to_owned(),
                    "ListNew".to_owned()
                ],
            )]
        );
        assert_eq!(emptied("? [[1], [2]]\n"), 3);
    }

    /// A call whose result nothing reads releases the handle it brought back
    /// at the end of its statement, printed or discarded alike.
    #[test]
    fn the_result_of_a_call_nothing_reads_is_released_at_the_end_of_its_statement() {
        assert_eq!(
            released("fn make(n)\n    return [n]\nmake(1)\n? make(2)\n"),
            [
                ("@3:1".to_owned(), vec!["Call".to_owned()]),
                ("@4:1".to_owned(), vec!["Call".to_owned()]),
            ]
        );
    }

    /// A statement whose value crosses the boundary of a block holds it live:
    /// each arm of a conditional expression hands its list to the merge.
    #[test]
    fn a_value_that_crosses_a_block_boundary_keeps_its_slot() {
        assert!(released("n = 0\n? [1] if n else [2]\n").is_empty());
    }

    /// A maker a store into a binding already releases is not touched twice.
    #[test]
    fn a_maker_a_store_into_a_binding_releases_is_left_to_it() {
        let source = "xs = [1, 2]\nxs = 5\nfn f()\n    ? xs\nf()\n? xs\n";
        assert_eq!(
            binding_releases(&functions(source)["module"])
                .values()
                .flatten()
                .count(),
            1
        );
        assert!(released(source).is_empty());
    }

    /// A maker of a loop is left to the loop rule, which frees its slot
    /// before its next store.
    #[test]
    fn a_maker_of_a_loop_is_left_to_the_loop_rule() {
        let source = "let i = 0\nwhile i < 3\n    ? [i]\n    i = i + 1\n";
        assert!(released(source).is_empty());
        assert_eq!(super::store_releases(&functions(source)["module"]).len(), 1);
    }

    /// A call whose result is a `str` is no maker for this rule: its slot
    /// exists only when its callee builds the string it returns, which the
    /// function alone does not tell, and the lowering opens none for a
    /// callee that returns a static string. The call of a callee that
    /// builds its string is a temporary.
    #[test]
    fn a_call_whose_result_is_a_str_is_no_maker() {
        let translated = functions(
            "fn pick(n)\n    if n\n        return \"zed\"\n    return \"abc\"\n? pick(0)\n",
        );
        assert!(
            temporary_releases(&translated["module"])
                .makers()
                .is_empty()
        );
        // A callee that builds the string it returns: the call is a
        // temporary, printed at once, and its slot exists.
        let source = "fn g()\n    return \"a\" + \"b\"\n? g()\n";
        assert_eq!(
            released(source),
            [("@3:1".to_owned(), vec!["Call".to_owned()])]
        );
        let translated = functions(source);
        assert!(binding_releases(&translated["module"]).is_empty());
    }

    /// A value a raising terminator reads is live up to the terminator: the
    /// text a `finally` takes from the pending error hands to `raise.err`
    /// is no temporary, although its row is the last of its line in its block.
    #[test]
    fn a_value_a_raising_terminator_reads_keeps_its_slot() {
        let source = "? \"start\"\ntry\n    ? 1 // 0\nfinally\n    ? \"done\"\n? \"after\"\n";
        let functions = functions(source);
        let temporaries = temporary_releases(&functions["module"]);
        assert!(
            temporaries.makers().is_empty(),
            "{:?}",
            temporaries.makers()
        );
    }

    /// The locals of a function release nothing here: a temporary of a
    /// function keeps its slot to the exit of the function, as before.
    #[test]
    fn a_temporary_of_a_function_releases_nothing() {
        let source = "fn run()\n    ? [1, 2]\nrun()\n";
        let functions = functions(source);
        assert!(
            super::temporary_releases(&functions["run"])
                .makers()
                .is_empty()
        );
        assert!(
            super::temporary_releases(&functions["module"])
                .makers()
                .is_empty()
        );
    }
}
