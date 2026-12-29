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
//! that statement, the smallest one that holds it; a position inside no
//! statement is the end of the function and resolves to the point after its
//! last statement. The assignment releases resolve to the `at` point of
//! their statement, before its first instruction.
//!
//! What the plan holds:
//!
//! | Table of the analysis | Point of the IR | Where the lowering emits it |
//! |---|---|---|
//! | a last-use site ([`LastUseRelease`]) | `after` of the statement after which the release runs | before the instruction of that index, or before the terminator |
//! | an assignment release ([`ImplicitRelease`]) | `at` of the assignment | before its first instruction |
//! | the cleanup of a `Return` exit ([`Cleanup`]) | `after` of the `return`, or the end of the function | before the return, at the terminator of that block |
//! | the sets and clears of a drop flag ([`DropFlag`]) | `after` of the statement that sets or clears it | a store of the flag |
//!
//! A clear whose position is a site of its own leaf is dropped: the release
//! of the site clears the flag (rule R5), and the lowering emits that clear
//! once. At one point the lowering emits the sets first, so that a release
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
//! projects into one, and a cleanup of an exit the slice does not lower.

use std::collections::BTreeMap;

use azro_ir::{Function, Type, ValueId};
use azro_ownership::{ExitKind, Position, ReleaseMode};
use azro_verify_pipeline::{ExplicitFunction, IrPoint, StatementPoint};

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
    /// The flags set at a point, before the releases of that point.
    pub sets: BTreeMap<IrPoint, Vec<usize>>,
    /// The flags cleared at a point, after the releases of that point.
    pub clears: BTreeMap<IrPoint, Vec<usize>>,
    /// The number of releases the lowering emits: one call of R21 per entry
    /// of a site, an assignment or an exit. The comparison the card asks for
    /// reads it: the calls of R21 in the lowered text are as many.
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
    /// The analysis names a place that is not an owner local of the function,
    /// or a part of one.
    NotAnOwner { function: String, place: String },
    /// The cleanup of an exit the slice does not lower.
    ExitNotLowered {
        function: String,
        exit: &'static str,
    },
    /// A release under a flag the analysis did not publish.
    NoFlag { function: String, flag: usize },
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
        }
    }
}

impl std::error::Error for PlanError {}

/// Builds the plan of `function` from what the pipeline published for it.
/// Every point of the plan is checked against the IR: a point whose block the
/// IR does not hold, or whose index is above the number of the instructions
/// of its block, is [`PlanError::NoPoint`].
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
    let owner_of = |place: &str| -> Result<(&Type, u32), PlanError> {
        result
            .owners
            .iter()
            .find(|owner| owner.name == place)
            .map(|owner| (&owner.element, owner.align))
            .ok_or_else(|| PlanError::NotAnOwner {
                function: name.clone(),
                place: place.to_owned(),
            })
    };
    let entry = |place: &str, mode: ReleaseMode| -> Result<ReleaseEntry, PlanError> {
        let (element, align) = owner_of(place)?;
        Ok(ReleaseEntry {
            owner: place.to_owned(),
            element: element.clone(),
            align,
            mode,
        })
    };
    // The last-use sites, grouped per point of the IR.
    let mut sites: BTreeMap<IrPoint, Vec<ReleaseEntry>> = BTreeMap::new();
    for site in &explicit.analysis.last_use_releases {
        let point = after_of(function, explicit, &site.position)?;
        let entry = entry(&site.place, site.mode)?;
        push_unique(&mut sites, point, entry);
    }
    result.sites = into_releases(sites);
    // The assignment releases, at the point where their statement begins.
    let mut assignments: BTreeMap<IrPoint, Vec<ReleaseEntry>> = BTreeMap::new();
    for release in &explicit.analysis.implicit_releases {
        let point = at_of(function, explicit, &release.position)?;
        let entry = entry(&release.place, release.mode)?;
        push_unique(&mut assignments, point, entry);
    }
    result.assignments = into_releases(assignments);
    // The cleanup of the exits by `return`.
    let mut exits: BTreeMap<IrPoint, Vec<ReleaseEntry>> = BTreeMap::new();
    for cleanup in &explicit.analysis.cleanup {
        match cleanup.exit {
            ExitKind::Return => {}
            ExitKind::ScopeExit => {
                return Err(PlanError::ExitNotLowered {
                    function: name.clone(),
                    exit: "ScopeExit (an owner still held where the scope it is declared in ends)",
                });
            }
            ExitKind::ErrorBlock => {
                return Err(PlanError::ExitNotLowered {
                    function: name.clone(),
                    exit: "ErrorBlock (a release on the edge of a call that may fail)",
                });
            }
            ExitKind::ReturnError => {
                return Err(PlanError::ExitNotLowered {
                    function: name.clone(),
                    exit: "ReturnError",
                });
            }
        }
        let point = after_of(function, explicit, &cleanup.position)?;
        for action in &cleanup.actions {
            push_unique(
                &mut exits,
                point.clone(),
                entry(&action.place, action.mode)?,
            );
        }
    }
    result.exits = into_releases(exits);
    // The sets and the clears of the flags. A clear at a site of its own
    // leaf is the clear of that release, which the lowering emits once.
    for flag in &explicit.analysis.drop_flags {
        for position in &flag.set_at {
            let point = after_of(function, explicit, position)?;
            result.sets.entry(point).or_default().push(flag.id);
        }
        for position in &flag.clear_at {
            let own_site = explicit
                .analysis
                .last_use_releases
                .iter()
                .any(|site| site.place == flag.place && &site.position == position);
            if own_site {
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
        .sum();
    Ok(result)
}

/// The statement that holds `position`: the smallest one whose span contains
/// it. `None` when the position lies inside no statement: it is then the end
/// of the function.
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

/// The `after` point of the statement that holds `position`, or the end of
/// the function; both are checked against the IR.
fn after_of(
    function: &Function,
    explicit: &ExplicitFunction,
    position: &Position,
) -> Result<IrPoint, PlanError> {
    let point =
        statement_at(explicit, position).map_or_else(|| explicit.end.clone(), |s| s.after.clone());
    check(function, explicit, position, point)
}

/// The `at` point of the statement that holds `position`.
fn at_of(
    function: &Function,
    explicit: &ExplicitFunction,
    position: &Position,
) -> Result<IrPoint, PlanError> {
    let point = statement_at(explicit, position)
        .map_or_else(|| explicit.end.clone(), |statement| statement.at.clone());
    check(function, explicit, position, point)
}

/// Whether the IR of `function` holds `point`: its block exists and its index
/// is at most the number of the instructions of the block.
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
    if held {
        Ok(point)
    } else {
        Err(PlanError::NoPoint {
            function: explicit.name.clone(),
            position: position.to_string(),
            point: format!("{}/{}", point.block, point.index),
        })
    }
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
}
