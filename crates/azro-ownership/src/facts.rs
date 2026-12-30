//! The facts of a function body as the ownership analysis needs them.
//!
//! The analysis takes a [`Body`] built through [`crate::builder::BodyBuilder`]
//! and depends on no other crate of Azro. A body is a control-flow graph of
//! [`Block`]s; each block carries a list of [`Statement`]s, one [`Terminator`]
//! and the [`Scope`] in which it lies. The scope of a block gives the fourth
//! exit of research document 03 (section 3.6): an edge whose source block lies
//! in a scope that its target block does not is a jump that leaves a scope.
//! The other three exits are the [`TerminatorKind::Return`] (a return), the
//! [`TerminatorKind::ReturnError`] (the return of an error) and the error
//! block of the function ([`Body::error_block`]), which every statement
//! declared with `can_fail` (a call, an allocation) reaches through its
//! implicit error edge.

use std::fmt;

/// A position in the source file: a line and a column, both numbered from 1.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Position {
    pub line: usize,
    pub column: usize,
}

impl Position {
    pub const fn new(line: usize, column: usize) -> Self {
        Self { line, column }
    }
}

impl fmt::Display for Position {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.line, self.column)
    }
}

/// The index of a local of the function.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct LocalId(pub usize);

/// The index of a block of the control-flow graph.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct BlockId(pub usize);

/// The index of a scope of the function.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct ScopeId(pub usize);

/// What the analysis may assume about the values of a local.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LocalKind {
    /// `int`, `float`, `bool` and `str`: read as a copy, never moved, never
    /// released (proposal, section 3.2, rule 2).
    Copy,
    /// An owner of an explicitly allocated storage: read as a move, released
    /// exactly once per initialization (decision D-AZ-0142-1,
    /// `docs/architecture/EXPLICIT_RELEASE_AND_LOANS_REVISION.md`): an owner
    /// of pure memory ([`ReleaseEffect::Free`]) after its last use on each
    /// path, or on an exit when it still holds a value there; any other owner
    /// ([`ReleaseEffect::Exit`]) on each exit of its scope.
    Owner,
    /// A shared reference: read as a copy.
    SharedRef,
    /// An exclusive reference: read as a move, so that only one local holds
    /// it at a time.
    ExclusiveRef,
}

/// What the release of an owner does (rule R3 of decision D-AZ-0142-1). The
/// field is read for an owner alone.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReleaseEffect {
    /// The release frees the memory of the block and does nothing else: an
    /// `own<T, A>` whose element type has no release at any depth. Nothing is
    /// observable before the end of the scope, so the release may move to
    /// the last use of the owner.
    Free,
    /// The release has an effect of its own: a `rooted<T>` frees a slot the
    /// collector scans, a foreign handle ends a guard, an `arena` runs the
    /// release functions of its log, a block holds a value that has a
    /// release. The release stays on each exit of the scope.
    Exit,
}

impl LocalKind {
    /// Whether a read of the local moves its value.
    pub fn moves_on_read(self) -> bool {
        matches!(self, LocalKind::Owner | LocalKind::ExclusiveRef)
    }

    /// Whether an initialized local is released when its scope ends.
    pub fn needs_release(self) -> bool {
        matches!(self, LocalKind::Owner)
    }

    /// Whether the local holds a reference (a loan).
    pub fn is_reference(self) -> bool {
        matches!(self, LocalKind::SharedRef | LocalKind::ExclusiveRef)
    }
}

/// A local of the function: a binding, a parameter or a temporary.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Local {
    pub name: String,
    pub kind: LocalKind,
    /// The scope that declares the local; its value is released when that
    /// scope is left, unless it was released earlier.
    pub scope: ScopeId,
    /// The position of the declaration.
    pub position: Position,
    /// A parameter is initialized on entry to the function.
    pub is_parameter: bool,
    /// For an owner, what its release does; [`ReleaseEffect::Exit`] for a
    /// local of any other kind.
    pub release: ReleaseEffect,
}

/// One step of the path from a local to a part of its value.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Projection {
    /// The referent of a reference: `*r`.
    Deref,
    /// A field of an aggregate, by its index; the name serves the messages.
    Field { index: usize, name: String },
    /// The element at a constant index.
    ConstIndex(usize),
    /// The element at an index whose value is not known: it overlaps every
    /// index of the same base (proposal, section 3.2, rule 9).
    VarIndex,
}

/// A place: a local followed by a list of projections.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Place {
    pub base: LocalId,
    pub projections: Vec<Projection>,
}

impl Place {
    pub fn local(base: LocalId) -> Self {
        Self {
            base,
            projections: Vec::new(),
        }
    }

    /// The place `self.name`.
    pub fn field(self, index: usize, name: &str) -> Self {
        self.push(Projection::Field {
            index,
            name: name.to_string(),
        })
    }

    /// The place `self[i]`.
    pub fn const_index(self, index: usize) -> Self {
        self.push(Projection::ConstIndex(index))
    }

    /// The place `self[i]` where `i` is not known.
    pub fn var_index(self) -> Self {
        self.push(Projection::VarIndex)
    }

    /// The place `*self`.
    pub fn deref(self) -> Self {
        self.push(Projection::Deref)
    }

    /// `self` followed by `more`.
    pub fn append(mut self, more: &[Projection]) -> Self {
        self.projections.extend_from_slice(more);
        self
    }

    fn push(mut self, projection: Projection) -> Self {
        self.projections.push(projection);
        self
    }

    /// Whether the place is the local itself, without projection.
    pub fn is_plain_local(&self) -> bool {
        self.projections.is_empty()
    }

    /// Whether the place starts with a dereference, that is goes through the
    /// reference held by its base.
    pub fn through_reference(&self) -> bool {
        matches!(self.projections.first(), Some(Projection::Deref))
    }
}

impl fmt::Display for Place {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "_{}", self.base.0)?;
        for projection in &self.projections {
            match projection {
                Projection::Deref => write!(f, ".*")?,
                Projection::Field { name, .. } => write!(f, ".{name}")?,
                Projection::ConstIndex(index) => write!(f, "[{index}]")?,
                Projection::VarIndex => write!(f, "[?]")?,
            }
        }
        Ok(())
    }
}

/// The two kinds of borrow (proposal, section 3.2, rule 3).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BorrowKind {
    Shared,
    Exclusive,
}

impl fmt::Display for BorrowKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            BorrowKind::Shared => "shared",
            BorrowKind::Exclusive => "exclusive",
        })
    }
}

/// An argument of a call and what the callee does with it.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Argument {
    /// The callee takes the value: a move when the place moves on read.
    Move(Place),
    /// The callee receives a copy of a value that is copied.
    Read(Place),
    /// The callee receives a new borrow of the place for the call only.
    Borrow { place: Place, kind: BorrowKind },
    /// The callee receives the reference held by the local.
    Ref(LocalId),
}

impl Argument {
    /// A shared borrow of the place for the call only.
    pub fn shared(place: Place) -> Self {
        Argument::Borrow {
            place,
            kind: BorrowKind::Shared,
        }
    }

    /// An exclusive borrow of the place for the call only.
    pub fn exclusive(place: Place) -> Self {
        Argument::Borrow {
            place,
            kind: BorrowKind::Exclusive,
        }
    }
}

/// A statement of a block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StatementKind {
    /// `a = alloc ...` or a call result assigned to `a`: `target` receives a
    /// fresh value. An owner that may still hold a value releases it first.
    /// `can_fail` gives the implicit error edge from the point of the
    /// statement to the error block of the function: an allocation may fail
    /// after the old value of `target` was released and before the new one
    /// exists, so on that edge `target` holds no value (AZ-0145, the error
    /// edges of an allocation).
    Init { target: Place, can_fail: bool },
    /// `own b = a`: the value of `source` moves into `target`.
    Move { target: Place, source: Place },
    /// `let y = a.x` where `a.x` is copied.
    Copy { target: Place, source: Place },
    /// `m.x = 3`: a write through a place of a copied type.
    Write { target: Place },
    /// `a.x` read as an expression.
    Read { place: Place },
    /// `release(a)`: the value of the place is released and the place becomes
    /// uninitialized.
    Release { place: Place },
    /// `let r = &p`.
    SharedBorrow { result: LocalId, place: Place },
    /// `let m = &mut p`.
    ExclusiveBorrow { result: LocalId, place: Place },
    /// A call. `can_fail` gives the implicit error edge from the point of
    /// the call to the error block of the function.
    Call {
        callee: String,
        arguments: Vec<Argument>,
        can_fail: bool,
    },
}

impl StatementKind {
    /// Whether the statement may fail: it has an implicit error edge from
    /// its point to the error block of the function.
    pub fn can_fail(&self) -> bool {
        match self {
            StatementKind::Init { can_fail, .. } | StatementKind::Call { can_fail, .. } => {
                *can_fail
            }
            StatementKind::Move { .. }
            | StatementKind::Copy { .. }
            | StatementKind::Write { .. }
            | StatementKind::Read { .. }
            | StatementKind::Release { .. }
            | StatementKind::SharedBorrow { .. }
            | StatementKind::ExclusiveBorrow { .. } => false,
        }
    }
}

/// A statement with its position.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Statement {
    pub kind: StatementKind,
    pub position: Position,
}

impl Statement {
    pub fn new(kind: StatementKind, position: Position) -> Self {
        Self { kind, position }
    }
}

/// The value of a return.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Operand {
    None,
    /// The value of the place: moved when the place moves on read.
    Place(Place),
    /// A borrow created by the return itself, as `return &v`.
    Borrow {
        place: Place,
        kind: BorrowKind,
    },
}

/// The instruction that ends a block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TerminatorKind {
    Jump(BlockId),
    Branch {
        condition: LocalId,
        then_block: BlockId,
        else_block: BlockId,
    },
    /// The exit "return".
    Return(Operand),
    /// The exit "return of an error" (`ret_err`).
    ReturnError,
}

/// A terminator with its position.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Terminator {
    pub kind: TerminatorKind,
    pub position: Position,
}

impl Terminator {
    pub fn new(kind: TerminatorKind, position: Position) -> Self {
        Self { kind, position }
    }
}

/// A basic block: statements, a terminator and the scope it lies in.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Block {
    pub statements: Vec<Statement>,
    pub terminator: Terminator,
    pub scope: ScopeId,
}

/// A lexical scope of the function. The scope 0 is the function itself.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Scope {
    pub parent: Option<ScopeId>,
}

/// The facts of a function body.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Body {
    /// The name of the function, for the messages.
    pub function: String,
    /// The name of the source file, for the diagnostics.
    pub file: String,
    pub locals: Vec<Local>,
    pub scopes: Vec<Scope>,
    pub blocks: Vec<Block>,
    pub entry: BlockId,
    /// The block of error handling: it holds the cleanup of the implicit
    /// error edges and ends with a [`TerminatorKind::ReturnError`].
    pub error_block: Option<BlockId>,
}

impl Body {
    /// Whether `ancestor` is `scope` or one of its parents.
    pub fn scope_contains(&self, ancestor: ScopeId, scope: ScopeId) -> bool {
        let mut current = Some(scope);
        while let Some(id) = current {
            if id == ancestor {
                return true;
            }
            current = self.scopes[id.0].parent;
        }
        false
    }

    /// The scopes left by an edge from a block of `from` to a block of `to`,
    /// from the innermost to the outermost.
    pub fn scopes_left(&self, from: ScopeId, to: ScopeId) -> Vec<ScopeId> {
        let mut left = Vec::new();
        let mut current = Some(from);
        while let Some(id) = current {
            if self.scope_contains(id, to) {
                break;
            }
            left.push(id);
            current = self.scopes[id.0].parent;
        }
        left
    }

    /// The blocks that follow `block` through its terminator.
    pub fn successors(&self, block: BlockId) -> Vec<BlockId> {
        match &self.blocks[block.0].terminator.kind {
            TerminatorKind::Jump(target) => vec![*target],
            TerminatorKind::Branch {
                then_block,
                else_block,
                ..
            } => vec![*then_block, *else_block],
            TerminatorKind::Return(_) | TerminatorKind::ReturnError => Vec::new(),
        }
    }

    /// The locals declared in `scope`, in reverse order of declaration.
    pub fn locals_of_scope_rev(&self, scope: ScopeId) -> impl Iterator<Item = LocalId> + '_ {
        self.locals
            .iter()
            .enumerate()
            .rev()
            .filter(move |(_, local)| local.scope == scope)
            .map(|(index, _)| LocalId(index))
    }
}
