//! The accesses of each statement: what it reads, writes and moves out.
//!
//! Every analysis of the crate reasons on this one classification, so that a
//! rule and its diagnostic always agree on what a statement does.

use crate::facts::{Argument, Body, LocalKind, Operand, Place, StatementKind, TerminatorKind};

/// What a statement does to a place.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AccessKind {
    /// A read that copies the value, or a shared borrow.
    Read,
    /// A write of a part of the value, or an exclusive borrow.
    Write,
    /// A read that takes the value away: the place is uninitialized after it.
    MoveOut,
}

impl AccessKind {
    pub fn name(self) -> &'static str {
        match self {
            AccessKind::Read => "read",
            AccessKind::Write => "write",
            AccessKind::MoveOut => "move",
        }
    }
}

/// One access of a statement.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Access {
    pub place: Place,
    pub kind: AccessKind,
    /// The role of the access in the statement, for the messages.
    pub role: &'static str,
}

impl Access {
    fn new(place: Place, kind: AccessKind, role: &'static str) -> Self {
        Self { place, kind, role }
    }

    /// Whether the access takes the value of the place away when the place
    /// moves on read.
    pub fn is_move_of(&self, body: &Body) -> bool {
        self.kind == AccessKind::MoveOut && moves_on_read(body, &self.place)
    }
}

/// Whether a read of `place` moves its value: an owner or an exclusive
/// reference, read directly or through a part of it that is not behind a
/// reference.
pub fn moves_on_read(body: &Body, place: &Place) -> bool {
    !place.through_reference() && body.locals[place.base.0].kind.moves_on_read()
}

/// Whether a release of `place` can take a block away: `place` is an owner or
/// one of its parts, reached directly. A place through a reference, a copied
/// local and a reference hold no block of their own; a release of such a
/// place is refused (AZ-0147) and takes nothing away.
pub fn holds_a_block(body: &Body, place: &Place) -> bool {
    !place.through_reference() && body.locals[place.base.0].kind.needs_release()
}

/// The local a statement defines, when it defines one as a whole.
pub fn definition(kind: &StatementKind) -> Option<Place> {
    match kind {
        StatementKind::Init { target, .. }
        | StatementKind::Move { target, .. }
        | StatementKind::Copy { target, .. } => {
            if target.through_reference() {
                None
            } else {
                Some(target.clone())
            }
        }
        StatementKind::SharedBorrow { result, .. }
        | StatementKind::ExclusiveBorrow { result, .. } => Some(Place::local(*result)),
        StatementKind::Write { .. }
        | StatementKind::Read { .. }
        | StatementKind::Release { .. }
        | StatementKind::Call { .. } => None,
    }
}

/// The accesses of a statement, in the order where they happen.
pub fn statement_accesses(kind: &StatementKind) -> Vec<Access> {
    match kind {
        StatementKind::Init { target, .. } => {
            vec![Access::new(target.clone(), AccessKind::Write, "assignment")]
        }
        StatementKind::Move { target, source } => vec![
            Access::new(source.clone(), AccessKind::MoveOut, "move"),
            Access::new(target.clone(), AccessKind::Write, "assignment"),
        ],
        StatementKind::Copy { target, source } => vec![
            Access::new(source.clone(), AccessKind::Read, "copy"),
            Access::new(target.clone(), AccessKind::Write, "assignment"),
        ],
        StatementKind::Write { target } => {
            vec![Access::new(target.clone(), AccessKind::Write, "write")]
        }
        StatementKind::Read { place } => vec![Access::new(place.clone(), AccessKind::Read, "use")],
        StatementKind::Release { place } => {
            vec![Access::new(place.clone(), AccessKind::MoveOut, "release")]
        }
        StatementKind::SharedBorrow { place, .. } => {
            vec![Access::new(
                place.clone(),
                AccessKind::Read,
                "shared borrow",
            )]
        }
        StatementKind::ExclusiveBorrow { place, .. } => vec![Access::new(
            place.clone(),
            AccessKind::Write,
            "exclusive borrow",
        )],
        StatementKind::Call { arguments, .. } => arguments
            .iter()
            .map(|argument| match argument {
                Argument::Move(place) => {
                    Access::new(place.clone(), AccessKind::MoveOut, "call argument")
                }
                Argument::Read(place) => {
                    Access::new(place.clone(), AccessKind::Read, "call argument")
                }
                Argument::Borrow { place, kind } => Access::new(
                    place.clone(),
                    match kind {
                        crate::facts::BorrowKind::Shared => AccessKind::Read,
                        crate::facts::BorrowKind::Exclusive => AccessKind::Write,
                    },
                    match kind {
                        crate::facts::BorrowKind::Shared => "shared borrow",
                        crate::facts::BorrowKind::Exclusive => "exclusive borrow",
                    },
                ),
                Argument::Ref(local) => {
                    Access::new(Place::local(*local), AccessKind::Read, "call argument")
                }
            })
            .collect(),
    }
}

/// The accesses of a terminator.
pub fn terminator_accesses(kind: &TerminatorKind) -> Vec<Access> {
    match kind {
        TerminatorKind::Jump(_) | TerminatorKind::ReturnError => Vec::new(),
        TerminatorKind::Branch { condition, .. } => vec![Access::new(
            Place::local(*condition),
            AccessKind::Read,
            "condition",
        )],
        TerminatorKind::Return(operand) => match operand {
            Operand::None => Vec::new(),
            Operand::Place(place) => vec![Access::new(
                place.clone(),
                AccessKind::MoveOut,
                "return value",
            )],
            Operand::Borrow { place, kind } => vec![Access::new(
                place.clone(),
                match kind {
                    crate::facts::BorrowKind::Shared => AccessKind::Read,
                    crate::facts::BorrowKind::Exclusive => AccessKind::Write,
                },
                "returned borrow",
            )],
        },
    }
}

/// Whether `local` is an owner: a local whose value is released exactly once
/// per initialization (decision D-AZ-0142-1). An owner of pure memory is
/// released after its last use on each path and, when it still holds a value
/// there, on an exit; any other owner is released on each exit of its scope.
/// The exits still release an owner of pure memory that holds a value there,
/// so the checks read this as before.
pub fn releases_on_exit(body: &Body, local: crate::facts::LocalId) -> bool {
    body.locals[local.0].kind == LocalKind::Owner
}

/// The name of a place as the messages print it: the name of its local
/// followed by its projections, with `(*r)` for a dereference.
pub fn place_name(body: &Body, place: &Place) -> String {
    use crate::facts::Projection;
    let mut name = body.locals[place.base.0].name.clone();
    for projection in &place.projections {
        match projection {
            Projection::Deref => name = format!("(*{name})"),
            Projection::Field { name: field, .. } => name.push_str(&format!(".{field}")),
            Projection::ConstIndex(index) => name.push_str(&format!("[{index}]")),
            Projection::VarIndex => name.push_str("[?]"),
        }
    }
    name
}
