//! The builder that creates the facts of a function body.
//!
//! The builder offers the structured forms of the corpus of the proposal
//! (section 10) and of the research documents (section 7): a conditional, a
//! loop, a nested block and the statements on places. It lowers them into the
//! blocks and the scopes of [`Body`]; nothing of the analysis is visible here.

use crate::facts::{
    Argument, Block, BlockId, Body, Local, LocalId, LocalKind, Operand, Place, Position,
    ReleaseEffect, Scope, ScopeId, Statement, StatementKind, Terminator, TerminatorKind,
};

/// The release effect of a local of `kind` declared by the builder: an owner
/// is an owner of pure memory unless [`BodyBuilder::handle_owner`] says
/// otherwise.
fn release_effect_of(kind: LocalKind) -> ReleaseEffect {
    match kind {
        LocalKind::Owner => ReleaseEffect::Free,
        LocalKind::Copy | LocalKind::SharedRef | LocalKind::ExclusiveRef => ReleaseEffect::Exit,
    }
}

#[derive(Debug)]
struct BlockBuilder {
    statements: Vec<Statement>,
    terminator: Option<Terminator>,
    scope: ScopeId,
}

#[derive(Debug)]
struct LoopContext {
    outer_scope: ScopeId,
    head: BlockId,
    exit: Option<BlockId>,
}

/// Creates the [`Body`] of one function.
#[derive(Debug)]
pub struct BodyBuilder {
    function: String,
    file: String,
    locals: Vec<Local>,
    scopes: Vec<Scope>,
    blocks: Vec<BlockBuilder>,
    current: BlockId,
    scope: ScopeId,
    loops: Vec<LoopContext>,
    raising_statements: usize,
}

impl BodyBuilder {
    /// A body whose scope 0 is the function itself, with one open entry block.
    pub fn new(function: &str, file: &str) -> Self {
        Self {
            function: function.to_string(),
            file: file.to_string(),
            locals: Vec::new(),
            scopes: vec![Scope { parent: None }],
            blocks: vec![BlockBuilder {
                statements: Vec::new(),
                terminator: None,
                scope: ScopeId(0),
            }],
            current: BlockId(0),
            scope: ScopeId(0),
            loops: Vec::new(),
            raising_statements: 0,
        }
    }

    // ----- locals and places -----

    /// Declares a local in the current scope. It is uninitialized until a
    /// statement initializes it. An owner is an owner of pure memory
    /// (`own<T, A>` whose element type has no release), the only block the
    /// builder of the explicit domain admits today; [`Self::handle_owner`]
    /// declares the other kind.
    pub fn local(&mut self, name: &str, kind: LocalKind, position: Position) -> LocalId {
        let id = LocalId(self.locals.len());
        self.locals.push(Local {
            name: name.to_string(),
            kind,
            scope: self.scope,
            position,
            is_parameter: false,
            release: release_effect_of(kind),
        });
        id
    }

    /// Declares an owner whose release has an effect of its own (a
    /// `rooted<T>`, a foreign handle, an `arena`, a block whose element type
    /// has a release): it keeps its release on each exit of its scope.
    pub fn handle_owner(&mut self, name: &str, position: Position) -> LocalId {
        let id = LocalId(self.locals.len());
        self.locals.push(Local {
            name: name.to_string(),
            kind: LocalKind::Owner,
            scope: self.scope,
            position,
            is_parameter: false,
            release: ReleaseEffect::Exit,
        });
        id
    }

    /// Declares a parameter of the function: a local of the scope 0 that is
    /// initialized on entry. An owner parameter is an owner of pure memory,
    /// as [`Self::local`] declares one.
    pub fn parameter(&mut self, name: &str, kind: LocalKind, position: Position) -> LocalId {
        let id = LocalId(self.locals.len());
        self.locals.push(Local {
            name: name.to_string(),
            kind,
            scope: ScopeId(0),
            position,
            is_parameter: true,
            release: release_effect_of(kind),
        });
        id
    }

    /// The place that is the local itself.
    pub fn place(local: LocalId) -> Place {
        Place::local(local)
    }

    // ----- statements -----

    fn push(&mut self, kind: StatementKind, position: Position) {
        self.ensure_open();
        self.blocks[self.current.0]
            .statements
            .push(Statement::new(kind, position));
    }

    /// `a = alloc ...`: `target` receives a fresh owned value. The
    /// allocation cannot fail: the statement has no error edge.
    pub fn init(&mut self, target: Place, position: Position) {
        self.push(
            StatementKind::Init {
                target,
                can_fail: false,
            },
            position,
        );
    }

    /// `a = alloc ...` through a service that may fail: `target` receives a
    /// fresh owned value when it succeeds, and the statement has an implicit
    /// error edge from its point to the error block of the function. On that
    /// edge the old value of `target` is released already (the assignment
    /// releases it before the service is called) and the new one does not
    /// exist (AZ-0145).
    pub fn raising_init(&mut self, target: Place, position: Position) {
        self.raising_statements += 1;
        self.push(
            StatementKind::Init {
                target,
                can_fail: true,
            },
            position,
        );
    }

    /// `own b = a`: the value of `source` moves into `target`.
    pub fn move_(&mut self, target: Place, source: Place, position: Position) {
        self.push(StatementKind::Move { target, source }, position);
    }

    /// `let y = a.x` where `a.x` is copied.
    pub fn copy(&mut self, target: Place, source: Place, position: Position) {
        self.push(StatementKind::Copy { target, source }, position);
    }

    /// `m.x = 3`: a write through a place of a copied type.
    pub fn write(&mut self, target: Place, position: Position) {
        self.push(StatementKind::Write { target }, position);
    }

    /// `a.x` read as an expression.
    pub fn read(&mut self, place: Place, position: Position) {
        self.push(StatementKind::Read { place }, position);
    }

    /// `release(a)`.
    pub fn release(&mut self, place: Place, position: Position) {
        self.push(StatementKind::Release { place }, position);
    }

    /// `let r = &p`.
    pub fn shared_borrow(&mut self, result: LocalId, place: Place, position: Position) {
        self.push(StatementKind::SharedBorrow { result, place }, position);
    }

    /// `let m = &mut p`.
    pub fn exclusive_borrow(&mut self, result: LocalId, place: Place, position: Position) {
        self.push(StatementKind::ExclusiveBorrow { result, place }, position);
    }

    /// A call. A call that may fail has an implicit error edge from its point
    /// to the error block of the function. A service without arguments (the
    /// print service) is a call that reads nothing.
    pub fn call(
        &mut self,
        callee: &str,
        arguments: Vec<Argument>,
        can_fail: bool,
        position: Position,
    ) {
        if can_fail {
            self.raising_statements += 1;
        }
        self.push(
            StatementKind::Call {
                callee: callee.to_string(),
                arguments,
                can_fail,
            },
            position,
        );
    }

    // ----- exits -----

    /// Closes the current block with a return of `value`.
    pub fn return_(&mut self, value: Operand, position: Position) {
        self.ensure_open();
        self.close(TerminatorKind::Return(value), position);
    }

    /// Closes the current block with `fail(...)`: the return of an error.
    pub fn fail(&mut self, position: Position) {
        self.ensure_open();
        self.close(TerminatorKind::ReturnError, position);
    }

    /// `break`: leaves the innermost loop.
    pub fn break_(&mut self, position: Position) {
        self.ensure_open();
        let exit = self.loop_exit();
        self.close(TerminatorKind::Jump(exit), position);
    }

    /// `continue`: starts the next iteration of the innermost loop.
    pub fn continue_(&mut self, position: Position) {
        self.ensure_open();
        let head = self.loops.last().expect("continue outside a loop").head;
        self.close(TerminatorKind::Jump(head), position);
    }

    // ----- structured control -----

    /// `if c { then } else { else_ }`: each arm is a scope of its own.
    pub fn if_else(
        &mut self,
        condition: LocalId,
        position: Position,
        then: impl FnOnce(&mut Self),
        else_: impl FnOnce(&mut Self),
    ) {
        self.ensure_open();
        let outer = self.scope;
        let condition_block = self.current;
        let then_scope = self.new_scope();
        let then_block = self.start_block(then_scope);
        let else_scope = self.new_scope();
        let else_block = self.start_block(else_scope);
        let join = self.start_block(outer);
        self.blocks[condition_block.0].terminator = Some(Terminator::new(
            TerminatorKind::Branch {
                condition,
                then_block,
                else_block,
            },
            position,
        ));
        self.enter(then_block);
        then(self);
        self.jump_to(join, position);
        self.enter(else_block);
        else_(self);
        self.jump_to(join, position);
        self.current = join;
        self.scope = outer;
    }

    /// `if c { then }`: the other arm is empty.
    pub fn if_only(
        &mut self,
        condition: LocalId,
        position: Position,
        then: impl FnOnce(&mut Self),
    ) {
        self.if_else(condition, position, then, |_| {});
    }

    /// A nested block with its own scope, as `mem explicit { ... }`: the edge
    /// that leaves it is a jump that leaves a scope.
    pub fn scoped(&mut self, position: Position, body: impl FnOnce(&mut Self)) {
        self.ensure_open();
        let outer = self.scope;
        let previous = self.current;
        let inner_scope = self.new_scope();
        let inner = self.start_block(inner_scope);
        self.blocks[previous.0].terminator =
            Some(Terminator::new(TerminatorKind::Jump(inner), position));
        self.enter(inner);
        body(self);
        let after = self.start_block(outer);
        self.jump_to(after, position);
        self.current = after;
        self.scope = outer;
    }

    /// `loop { body }`: the body is a scope of its own, left by each back
    /// edge and by each `break`.
    pub fn loop_(&mut self, position: Position, body: impl FnOnce(&mut Self)) {
        self.ensure_open();
        let outer = self.scope;
        let previous = self.current;
        let head = self.start_block(outer);
        self.blocks[previous.0].terminator =
            Some(Terminator::new(TerminatorKind::Jump(head), position));
        let body_scope = self.new_scope();
        let first = self.start_block(body_scope);
        self.blocks[head.0].terminator =
            Some(Terminator::new(TerminatorKind::Jump(first), position));
        self.loops.push(LoopContext {
            outer_scope: outer,
            head,
            exit: None,
        });
        self.enter(first);
        body(self);
        self.jump_to(head, position);
        let context = self.loops.pop().expect("the loop context is on the stack");
        let exit = match context.exit {
            Some(exit) => exit,
            None => self.start_block(outer),
        };
        self.current = exit;
        self.scope = outer;
    }

    /// Ends the body. A block still open ends with a return of no value at
    /// `end`; a function with a statement that may fail receives its error
    /// block, which ends with a return of an error at `end`.
    pub fn finish(mut self, end: Position) -> Body {
        self.ensure_open();
        self.close(TerminatorKind::Return(Operand::None), end);
        let error_block = if self.raising_statements == 0 {
            None
        } else {
            let block = self.start_block(ScopeId(0));
            self.enter(block);
            self.close(TerminatorKind::ReturnError, end);
            Some(block)
        };
        let blocks = self
            .blocks
            .into_iter()
            .map(|block| {
                let terminator = block.terminator.expect("every block is closed by `finish`");
                Block {
                    statements: block.statements,
                    terminator,
                    scope: block.scope,
                }
            })
            .collect();
        Body {
            function: self.function,
            file: self.file,
            locals: self.locals,
            scopes: self.scopes,
            blocks,
            entry: BlockId(0),
            error_block,
        }
    }

    // ----- internals -----

    fn new_scope(&mut self) -> ScopeId {
        let id = ScopeId(self.scopes.len());
        self.scopes.push(Scope {
            parent: Some(self.scope),
        });
        id
    }

    /// Creates an open block in `scope` without linking it.
    fn start_block(&mut self, scope: ScopeId) -> BlockId {
        let id = BlockId(self.blocks.len());
        self.blocks.push(BlockBuilder {
            statements: Vec::new(),
            terminator: None,
            scope,
        });
        id
    }

    /// Makes `block` the current block in its scope.
    fn enter(&mut self, block: BlockId) {
        self.current = block;
        self.scope = self.blocks[block.0].scope;
    }

    /// Closes `block` with `target`; the block must be open.
    fn close(&mut self, kind: TerminatorKind, position: Position) {
        debug_assert!(self.blocks[self.current.0].terminator.is_none());
        self.blocks[self.current.0].terminator = Some(Terminator::new(kind, position));
    }

    /// Ends the current block with a jump to `target`, in a fresh block when
    /// the current block is already closed.
    fn jump_to(&mut self, target: BlockId, position: Position) {
        self.ensure_open();
        self.close(TerminatorKind::Jump(target), position);
    }

    /// After an exit, the code that follows lies in a block that no edge
    /// reaches; it receives a block of its own so that it stays in the body.
    fn ensure_open(&mut self) {
        if self.blocks[self.current.0].terminator.is_some() {
            let scope = self.scope;
            let fresh = self.start_block(scope);
            self.current = fresh;
        }
    }

    /// The block that follows the innermost loop, created on demand.
    fn loop_exit(&mut self) -> BlockId {
        let outer_scope = self.loops.last().expect("break outside a loop").outer_scope;
        if let Some(exit) = self.loops.last().expect("break outside a loop").exit {
            return exit;
        }
        let exit = self.start_block(outer_scope);
        self.loops
            .last_mut()
            .expect("the loop context is on the stack")
            .exit = Some(exit);
        exit
    }
}
