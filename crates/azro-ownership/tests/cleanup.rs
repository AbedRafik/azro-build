//! The cleanup on the four exits and the drop flags (research document 03,
//! sections 3, 6 and 7; decision D-AZ-0142-1 for the release at the last use).
//!
//! An owner of a handle (`handle` below) is released on each exit of its
//! scope while it holds a value there, as every owner was before the
//! decision: the tests of the exits use one. An owner of pure memory
//! (`owner` below) is released at its last use on each path
//! (`tests/last_use_release.rs`), and an exit lists it only when it still
//! holds a value there.

use azro_ownership::*;

fn position(line: usize) -> Position {
    Position::new(line, 5)
}

struct Function {
    builder: BodyBuilder,
}

impl Function {
    fn new(name: &str) -> Self {
        Self {
            builder: BodyBuilder::new(name, "test.az"),
        }
    }

    fn condition(&mut self, name: &str, line: usize) -> LocalId {
        let id = self.builder.local(name, LocalKind::Copy, position(line));
        self.builder.init(Place::local(id), position(line));
        id
    }

    /// An owner of pure memory, initialized: released at its last use.
    fn owner(&mut self, name: &str, line: usize) -> LocalId {
        let id = self.builder.local(name, LocalKind::Owner, position(line));
        self.builder.init(Place::local(id), position(line));
        id
    }

    /// An owner of a handle, initialized: released on each exit.
    fn handle(&mut self, name: &str, line: usize) -> LocalId {
        let id = self.builder.handle_owner(name, position(line));
        self.builder.init(Place::local(id), position(line));
        id
    }

    /// An owner of a handle, uninitialized.
    fn handle_declared(&mut self, name: &str, line: usize) -> LocalId {
        self.builder.handle_owner(name, position(line))
    }

    fn declared(&mut self, name: &str, line: usize) -> LocalId {
        self.builder.local(name, LocalKind::Owner, position(line))
    }

    fn finish(self) -> Body {
        self.builder.finish(position(99))
    }
}

fn places(cleanup: Option<&Cleanup>) -> Vec<(String, ReleaseMode)> {
    cleanup
        .map(|cleanup| {
            cleanup
                .actions
                .iter()
                .map(|action| (action.place.clone(), action.mode))
                .collect()
        })
        .unwrap_or_default()
}

/// The last-use sites of an analysis: the leaf, the point, the line after
/// which the release runs and the mode.
fn sites(analysis: &Analysis) -> Vec<(String, Point, usize, ReleaseMode)> {
    analysis
        .last_use_releases
        .iter()
        .map(|site| {
            (
                site.place.clone(),
                site.point,
                site.position.line,
                site.mode,
            )
        })
        .collect()
}

fn pt(block: usize, index: usize) -> Point {
    Point::new(BlockId(block), index)
}

/// T-S1-3 (F2 of the decision): two owners are released in the order of
/// their last uses, not in the reverse order of their declarations.
#[test]
fn two_owners_are_released_at_their_last_uses_in_that_order() {
    let mut f = Function::new("f");
    let a = f.owner("a", 2);
    f.owner("b", 3);
    f.builder.read(Place::local(a), position(4));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    // `b` is never used: released right after its allocation; `a` after its
    // read at line 4. Nothing is left for the return.
    assert_eq!(
        sites(&analysis),
        vec![
            ("b".to_string(), pt(0, 2), 3, ReleaseMode::Always),
            ("a".to_string(), pt(0, 3), 4, ReleaseMode::Always),
        ]
    );
    assert!(analysis.cleanup.is_empty());
    assert!(analysis.drop_flags.is_empty());
}

#[test]
fn exit_return_is_released_before_the_return() {
    let mut f = Function::new("f");
    f.handle("a", 2);
    let b = f.handle_declared("b", 3);
    f.builder.init(Place::local(b), position(3));
    f.builder.return_(Operand::None, position(4));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert!(
        analysis.last_use_releases.is_empty(),
        "a handle owner has no site"
    );
    let returns = analysis.cleanup_of(ExitKind::Return);
    assert_eq!(returns.len(), 1);
    assert_eq!(returns[0].position, position(4));
    assert_eq!(
        places(returns.first().copied()),
        vec![
            ("b".to_string(), ReleaseMode::Always),
            ("a".to_string(), ReleaseMode::Always)
        ]
    );
}

#[test]
fn exit_error_return_releases_the_owners() {
    let mut f = Function::new("f");
    let a = f.owner("a", 2);
    let c = f.condition("c", 3);
    f.builder.if_only(c, position(4), |b| {
        b.fail(position(5));
    });
    f.builder.read(Place::local(a), position(7));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    let errors = analysis.cleanup_of(ExitKind::ReturnError);
    assert_eq!(errors.len(), 1);
    assert_eq!(errors[0].position, position(5));
    assert_eq!(
        places(errors.first().copied()),
        vec![("a".to_string(), ReleaseMode::Always)]
    );
}

#[test]
fn exit_error_block_releases_the_owners_of_the_call_that_failed() {
    let mut f = Function::new("f");
    f.handle("a", 2);
    f.builder.call("g", Vec::new(), true, position(3));
    f.handle("b", 4);
    let analysis = analyze(&f.finish());
    assert!(
        analysis.last_use_releases.is_empty(),
        "a handle owner has no site"
    );
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    let ladder = analysis.cleanup_of(ExitKind::ErrorBlock);
    assert_eq!(ladder.len(), 1);
    assert_eq!(ladder[0].position, position(3));
    assert_eq!(
        places(ladder.first().copied()),
        vec![("a".to_string(), ReleaseMode::Always)]
    );
    // The ordinary return releases both owners.
    assert_eq!(
        places(analysis.cleanup_of(ExitKind::Return).first().copied()),
        vec![
            ("b".to_string(), ReleaseMode::Always),
            ("a".to_string(), ReleaseMode::Always)
        ]
    );
}

#[test]
fn a_pure_owner_of_a_scope_is_released_at_its_last_use_not_at_the_scope_exit() {
    let mut f = Function::new("f");
    let outer = f.owner("outer", 2);
    f.builder.scoped(position(3), |b| {
        let inner = b.local("inner", LocalKind::Owner, position(4));
        b.init(Place::local(inner), position(4));
        b.read(Place::local(inner), position(5));
    });
    f.builder.read(Place::local(outer), position(7));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    // The inner owner is dead at the entry of the jump that leaves the
    // scope: released after its read; the outer owner after its own.
    assert_eq!(
        sites(&analysis),
        vec![
            ("inner".to_string(), pt(1, 2), 5, ReleaseMode::Always),
            ("outer".to_string(), pt(2, 1), 7, ReleaseMode::Always),
        ]
    );
    assert!(analysis.cleanup.is_empty(), "{:?}", analysis.cleanup);
}

#[test]
fn exit_scope_jump_releases_the_handle_owner_of_the_scope() {
    let mut f = Function::new("f");
    let outer = f.handle("outer", 2);
    f.builder.scoped(position(3), |b| {
        let inner = b.handle_owner("inner", position(4));
        b.init(Place::local(inner), position(4));
        b.read(Place::local(inner), position(5));
    });
    f.builder.read(Place::local(outer), position(7));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    let jumps = analysis.cleanup_of(ExitKind::ScopeExit);
    assert_eq!(jumps.len(), 1);
    assert_eq!(jumps[0].position, position(3));
    assert_eq!(
        places(jumps.first().copied()),
        vec![("inner".to_string(), ReleaseMode::Always)]
    );
    assert_eq!(
        places(analysis.cleanup_of(ExitKind::Return).first().copied()),
        vec![("outer".to_string(), ReleaseMode::Always)]
    );
}

#[test]
fn exit_scope_jump_on_break_and_continue() {
    let mut f = Function::new("f");
    let c = f.condition("c", 2);
    f.builder.loop_(position(3), |b| {
        let a = b.handle_owner("a", position(4));
        b.init(Place::local(a), position(4));
        b.if_only(c, position(5), |b| {
            b.break_(position(6));
        });
        let d = b.handle_owner("d", position(7));
        b.init(Place::local(d), position(7));
        b.read(Place::local(d), position(8));
    });
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert!(
        analysis.last_use_releases.is_empty(),
        "a handle owner has no site"
    );
    let jumps = analysis.cleanup_of(ExitKind::ScopeExit);
    let all: Vec<Vec<(String, ReleaseMode)>> = jumps.iter().map(|j| places(Some(j))).collect();
    // The break leaves the loop body with `a` initialized; the back edge of
    // the body leaves it with `a` and `d` initialized.
    assert!(all.contains(&vec![("a".to_string(), ReleaseMode::Always)]));
    assert!(all.contains(&vec![
        ("d".to_string(), ReleaseMode::Always),
        ("a".to_string(), ReleaseMode::Always)
    ]));
    assert!(jumps.iter().any(|j| j.position == position(6)));
}

#[test]
fn exit_continue_leaves_the_loop_body() {
    let mut f = Function::new("f");
    let c = f.condition("c", 2);
    f.builder.loop_(position(3), |b| {
        let a = b.local("a", LocalKind::Owner, position(4));
        b.init(Place::local(a), position(4));
        b.if_only(c, position(5), |b| {
            b.continue_(position(6));
        });
        b.read(Place::local(a), position(8));
    });
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    let jumps = analysis.cleanup_of(ExitKind::ScopeExit);
    assert!(jumps.iter().any(|j| j.position == position(6)));
    assert!(
        jumps
            .iter()
            .filter(|j| j.position == position(6))
            .all(|j| places(Some(j)) == vec![("a".to_string(), ReleaseMode::Always)])
    );
}

#[test]
fn nested_scopes_release_the_inner_owners_first() {
    let mut f = Function::new("f");
    let outer = f.handle("outer", 2);
    f.builder.scoped(position(3), |b| {
        let middle = b.handle_owner("middle", position(4));
        b.init(Place::local(middle), position(4));
        b.scoped(position(5), |b| {
            let inner = b.handle_owner("inner", position(6));
            b.init(Place::local(inner), position(6));
        });
        b.read(Place::local(middle), position(8));
    });
    f.builder.read(Place::local(outer), position(10));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert!(
        analysis.last_use_releases.is_empty(),
        "a handle owner has no site"
    );
    let jumps = analysis.cleanup_of(ExitKind::ScopeExit);
    assert_eq!(jumps.len(), 2);
    assert_eq!(jumps[0].position, position(3));
    assert_eq!(
        places(Some(jumps[0])),
        vec![("middle".to_string(), ReleaseMode::Always)]
    );
    assert_eq!(jumps[1].position, position(5));
    assert_eq!(
        places(Some(jumps[1])),
        vec![("inner".to_string(), ReleaseMode::Always)]
    );
}

/// T-S1-6 (F5 of the decision): an owner initialized on one path whose last
/// use lies on that path is released there unconditionally; the flag that
/// the exit needed disappears. The same holds without the use: the release
/// follows the allocation (the third deduction of the decision).
#[test]
fn a_conditionally_initialized_pure_owner_is_released_at_its_last_use_without_a_flag() {
    let mut f = Function::new("f");
    let c = f.condition("c", 2);
    let a = f.declared("a", 3);
    f.builder.if_only(c, position(4), |b| {
        b.init(Place::local(a), position(5));
        b.read(Place::local(a), position(6));
    });
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(
        sites(&analysis),
        vec![("a".to_string(), pt(1, 2), 6, ReleaseMode::Always)]
    );
    assert!(analysis.cleanup.is_empty());
    assert!(analysis.drop_flags.is_empty());
}

#[test]
fn a_conditionally_initialized_handle_owner_needs_a_drop_flag() {
    let mut f = Function::new("f");
    let c = f.condition("c", 2);
    let a = f.handle_declared("a", 3);
    f.builder.if_only(c, position(4), |b| {
        b.init(Place::local(a), position(5));
    });
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    let returns = analysis.cleanup_of(ExitKind::Return);
    assert_eq!(
        places(returns.first().copied()),
        vec![("a".to_string(), ReleaseMode::IfFlag(0))]
    );
    assert_eq!(analysis.drop_flags.len(), 1);
    let flag = &analysis.drop_flags[0];
    assert_eq!(flag.id, 0);
    assert_eq!(flag.place, "a");
    assert_eq!(flag.set_at, vec![position(5)]);
    // The return releases `a` under the flag: it clears it there.
    assert_eq!(flag.clear_at, vec![position(99)]);
}

#[test]
fn a_flag_is_set_by_the_initialization_and_cleared_by_the_move() {
    let mut f = Function::new("f");
    f.owner("a", 2);
    let c = f.condition("c", 3);
    let b_id = f.declared("b", 4);
    f.builder.if_only(c, position(5), |b| {
        b.move_(Place::local(b_id), Place::local(LocalId(0)), position(6));
    });
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    // `b` receives the value and is never used: released right after the
    // move, unconditionally. `a` is live at the branch through the arm that
    // moves it, and dead in the other arm, which has no statement: the
    // return releases it under a flag, as before the decision.
    assert_eq!(
        sites(&analysis),
        vec![("b".to_string(), pt(1, 1), 6, ReleaseMode::Always)]
    );
    assert_eq!(
        places(analysis.cleanup_of(ExitKind::Return).first().copied()),
        vec![("a".to_string(), ReleaseMode::IfFlag(0))]
    );
    assert_eq!(analysis.drop_flags.len(), 1);
    let a_flag = &analysis.drop_flags[0];
    assert_eq!(a_flag.place, "a");
    assert_eq!(a_flag.set_at, vec![position(2)]);
    // The move at line 6 and the release of the return, under the flag.
    assert_eq!(a_flag.clear_at, vec![position(6), position(99)]);
}

#[test]
fn a_reinitialization_clears_the_need_for_a_flag() {
    let mut f = Function::new("f");
    let a = f.declared("a", 2);
    let c = f.condition("c", 3);
    f.builder.if_only(c, position(4), |b| {
        b.init(Place::local(a), position(5));
    });
    f.builder.init(Place::local(a), position(7));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    // Each value is released right after the initialization that created it,
    // since neither is used: no flag anywhere.
    assert_eq!(
        sites(&analysis),
        vec![
            ("a".to_string(), pt(1, 1), 5, ReleaseMode::Always),
            ("a".to_string(), pt(3, 1), 7, ReleaseMode::Always),
        ]
    );
    assert!(analysis.cleanup.is_empty());
    assert!(analysis.drop_flags.is_empty());
}

#[test]
fn the_error_block_releases_owners_initialized_on_some_paths_only() {
    let mut f = Function::new("f");
    let c = f.condition("c", 2);
    let a = f.declared("a", 3);
    f.builder.if_only(c, position(4), |b| {
        b.init(Place::local(a), position(5));
    });
    f.builder.call("g", Vec::new(), true, position(7));
    f.builder.read(Place::local(a), position(8));
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-UNINIT"]);
    let ladder = analysis.cleanup_of(ExitKind::ErrorBlock);
    assert_eq!(
        places(ladder.first().copied()),
        vec![("a".to_string(), ReleaseMode::IfFlag(0))]
    );
}

// The ladder of the block of error handling with two calls that may fail
// (X6 of the review VERIFY-25): the block serves every error edge, so a
// path it releases unconditionally must hold a value on every one of them.

/// The flags of an analysis: the leaf, the lines where its flag is set and
/// the lines where it is cleared.
fn flags(analysis: &Analysis) -> Vec<(String, Vec<usize>, Vec<usize>)> {
    analysis
        .drop_flags
        .iter()
        .map(|flag| {
            (
                flag.place.clone(),
                flag.set_at.iter().map(|p| p.line).collect(),
                flag.clear_at.iter().map(|p| p.line).collect(),
            )
        })
        .collect()
}

/// X6, shape (i): a handle acquired after a first call that may fail.
/// `let k = handle (2); g() that may fail (3); let h = handle (5); h() that
/// may fail (6); return (99)`. When `g` fails, `h` was never acquired: the
/// ladder releases it under the flag its acquisition sets, which is clear
/// on that edge.
#[test]
fn a_handle_acquired_after_a_call_is_released_by_the_error_block_under_its_flag() {
    let mut f = Function::new("f");
    f.handle("k", 2);
    f.builder.call("g", Vec::new(), true, position(3));
    f.handle("h", 5);
    f.builder.call("h", Vec::new(), true, position(6));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert!(
        analysis.last_use_releases.is_empty(),
        "a handle owner has no site"
    );
    let ladder = analysis.cleanup_of(ExitKind::ErrorBlock);
    assert_eq!(ladder.len(), 1);
    assert_eq!(ladder[0].position, position(6));
    assert_eq!(
        places(ladder.first().copied()),
        vec![
            ("k".to_string(), ReleaseMode::Always),
            ("h".to_string(), ReleaseMode::IfFlag(0)),
        ]
    );
    // The flag is set by the acquisition at line 5; the ordinary return
    // releases `h` unconditionally, which clears it.
    assert_eq!(flags(&analysis), vec![("h".to_string(), vec![5], vec![99])]);
    // The ordinary return releases both owners, unconditionally.
    assert_eq!(
        places(analysis.cleanup_of(ExitKind::Return).first().copied()),
        vec![
            ("h".to_string(), ReleaseMode::Always),
            ("k".to_string(), ReleaseMode::Always)
        ]
    );
}

/// X6, shape (ii): a block released at its last use before a second call
/// that may fail. `own a = alloc (2); use(a) (3); g() that may fail (4);
/// a = alloc (6); h() that may fail (7); use(a) (8); return (99)`. When `g`
/// fails, the first block was released after line 3: the ladder releases `a`
/// under its flag, which that site cleared and the allocation at line 6
/// sets again.
#[test]
fn a_block_released_before_a_call_is_not_released_again_by_the_error_block() {
    let mut f = Function::new("f");
    let a = f.owner("a", 2);
    f.builder.read(Place::local(a), position(3));
    f.builder.call("g", Vec::new(), true, position(4));
    f.builder.init(Place::local(a), position(6));
    f.builder.call("h", Vec::new(), true, position(7));
    f.builder.read(Place::local(a), position(8));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(
        sites(&analysis),
        vec![
            ("a".to_string(), pt(0, 2), 3, ReleaseMode::Always),
            ("a".to_string(), pt(0, 6), 8, ReleaseMode::Always),
        ]
    );
    let ladder = analysis.cleanup_of(ExitKind::ErrorBlock);
    assert_eq!(ladder.len(), 1);
    assert_eq!(ladder[0].position, position(7));
    assert_eq!(
        places(ladder.first().copied()),
        vec![("a".to_string(), ReleaseMode::IfFlag(0))]
    );
    assert_eq!(
        flags(&analysis),
        vec![("a".to_string(), vec![2, 6], vec![3, 8])]
    );
    assert!(analysis.implicit_releases.is_empty());
    // Both blocks have their site: nothing is left for the return.
    assert!(analysis.cleanup_of(ExitKind::Return).is_empty());
}

/// X6, the third shape: two edges naming different paths of one owner, and
/// a third that names none. `own rec = alloc (2); let x = 0 (3); x = move
/// rec.a (4); g() that may fail (5); rec.a = g() (6); let y = 0 (7); y = move
/// rec.b (8); h() that may fail (9); use(rec.a) (10); k() that may fail (11);
/// return (99)`. The first edge names `rec.b`, the second `rec.a`, and the
/// block is released at its last use before the third: each path keeps its
/// own flag, clear on an edge that does not hold it, and the two entries
/// form one release of the block.
#[test]
fn two_error_edges_naming_different_paths_of_one_owner_release_it_once() {
    let mut f = Function::new("f");
    let rec = f.owner("rec", 2);
    let x = f.builder.local("x", LocalKind::Copy, position(3));
    f.builder.init(Place::local(x), position(3));
    f.builder.move_(
        Place::local(x),
        Place::local(rec).field(0, "a"),
        position(4),
    );
    f.builder.call("g", Vec::new(), true, position(5));
    f.builder.init(Place::local(rec).field(0, "a"), position(6));
    let y = f.builder.local("y", LocalKind::Copy, position(7));
    f.builder.init(Place::local(y), position(7));
    f.builder.move_(
        Place::local(y),
        Place::local(rec).field(1, "b"),
        position(8),
    );
    f.builder.call("h", Vec::new(), true, position(9));
    f.builder
        .read(Place::local(rec).field(0, "a"), position(10));
    f.builder.call("k", Vec::new(), true, position(11));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(
        sites(&analysis),
        vec![("rec.a".to_string(), pt(0, 9), 10, ReleaseMode::Always)]
    );
    let ladder = analysis.cleanup_of(ExitKind::ErrorBlock);
    assert_eq!(ladder.len(), 1);
    assert_eq!(ladder[0].position, position(11));
    assert_eq!(
        places(ladder.first().copied()),
        vec![
            ("rec.b".to_string(), ReleaseMode::IfFlag(0)),
            ("rec.a".to_string(), ReleaseMode::IfFlag(1)),
        ]
    );
    assert_eq!(
        flags(&analysis),
        vec![
            ("rec.b".to_string(), vec![2], vec![8, 10]),
            ("rec.a".to_string(), vec![2, 6], vec![4, 10]),
        ]
    );
    // The block has its site: nothing is left for the return.
    assert!(analysis.cleanup_of(ExitKind::Return).is_empty());
}

/// V34-1 (VERIFY-34, Q2): a handle released at the exit of its scope before
/// a second call that may fail. `{ let k = handle (3); g() that may fail (4) }
/// (5); h() that may fail (6); return (99)`. The first error edge releases
/// `k` unconditionally and the second does not name it (its scope is closed):
/// the ladder releases it under its flag. The flag is set at line 3 and must
/// be cleared by the release of the scope exit at line 5, or the ladder
/// frees the block a second time on the edge of line 6.
#[test]
fn a_release_at_the_exit_of_a_scope_clears_the_flag_of_its_path() {
    let mut f = Function::new("v34_1_scope_exit_then_a_call");
    f.builder.scoped(position(5), |b| {
        let k = b.handle_owner("k", position(3));
        b.init(Place::local(k), position(3));
        b.call("g", Vec::new(), true, position(4));
    });
    f.builder.call("h", Vec::new(), true, position(6));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert!(
        analysis.last_use_releases.is_empty(),
        "a handle owner has no site"
    );
    let exits: Vec<(ExitKind, usize)> = analysis
        .cleanup
        .iter()
        .map(|cleanup| (cleanup.exit, cleanup.position.line))
        .collect();
    assert_eq!(
        exits,
        vec![(ExitKind::ScopeExit, 5), (ExitKind::ErrorBlock, 6)]
    );
    assert_eq!(
        places(analysis.cleanup_of(ExitKind::ScopeExit).first().copied()),
        vec![("k".to_string(), ReleaseMode::Always)]
    );
    assert_eq!(
        places(analysis.cleanup_of(ExitKind::ErrorBlock).first().copied()),
        vec![("k".to_string(), ReleaseMode::IfFlag(0))]
    );
    // The scope exit releases `k` unconditionally: it clears the flag the
    // ladder of the error block reads.
    assert_eq!(flags(&analysis), vec![("k".to_string(), vec![3], vec![5])]);
}

#[test]
fn owners_that_hold_nothing_are_not_released() {
    let mut f = Function::new("f");
    let a = f.owner("a", 2);
    let b = f.owner("b", 3);
    f.builder.release(Place::local(a), position(4));
    f.builder.read(Place::local(a), position(5));
    let c = f.declared("c", 6);
    f.builder
        .move_(Place::local(c), Place::local(b), position(6));
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-MOVED"]);
    // `c` holds the value of `b` and is never used: released right after the
    // move that initialized it.
    assert_eq!(
        sites(&analysis),
        vec![("c".to_string(), pt(0, 5), 6, ReleaseMode::Always)]
    );
    assert!(analysis.cleanup.is_empty());
}

#[test]
fn a_field_that_moved_is_not_released_with_its_owner() {
    // The owner is initialized as a whole: a write into a part of an owner
    // that holds no block is refused (`tests/moves.rs`). Its two leaves are
    // named, so the analysis knows the block outlives the move of `rec.a`.
    // The value of a leaf of an owner of pure memory has no release of its
    // own: `x` is a copied local, not an owner (the review VERIFY-22).
    let mut f = Function::new("f");
    let rec = f.owner("rec", 2);
    f.builder.read(Place::local(rec).field(1, "b"), position(4));
    let x = f.builder.local("x", LocalKind::Copy, position(5));
    f.builder.move_(
        Place::local(x),
        Place::local(rec).field(0, "a"),
        position(5),
    );
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    // The owner is used by the move of its field and never after: the leaf
    // that still holds a value is released after the move. A copied local
    // holds no block and has no site.
    assert_eq!(
        sites(&analysis),
        vec![("rec.b".to_string(), pt(0, 3), 5, ReleaseMode::Always)]
    );
    assert!(analysis.cleanup.is_empty());
}

#[test]
fn every_exit_has_its_cleanup_side_table() {
    let mut f = Function::new("f");
    let c = f.condition("c", 2);
    let a = f.handle("a", 3);
    f.builder.scoped(position(4), |b| {
        let inner = b.handle_owner("inner", position(5));
        b.init(Place::local(inner), position(5));
        b.read(Place::local(a), position(6));
    });
    f.builder.call("g", Vec::new(), true, position(7));
    f.builder.if_only(c, position(8), |b| {
        b.fail(position(9));
    });
    f.builder.read(Place::local(a), position(11));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert!(
        analysis.last_use_releases.is_empty(),
        "a handle owner has no site"
    );
    for exit in ALL_EXITS {
        assert!(
            !analysis.cleanup_of(exit).is_empty(),
            "no cleanup for the exit {exit}"
        );
    }
    let names: Vec<(ExitKind, usize)> = analysis
        .cleanup
        .iter()
        .map(|cleanup| (cleanup.exit, cleanup.position.line))
        .collect();
    assert_eq!(
        names,
        vec![
            (ExitKind::ScopeExit, 4),
            (ExitKind::ErrorBlock, 7),
            (ExitKind::ReturnError, 9),
            (ExitKind::Return, 99)
        ]
    );
}

// The error edges of an allocation that may fail (AZ-0145), on a handle owner
// rebound through a service: V6 and V7 of the review VERIFY-57.

/// V7: a handle owner rebound through a service that may fail does not
/// release the old handle twice. The assignment releases the old handle
/// unconditionally before the service, and that release clears the drop
/// flag; on the error edge of the service the target holds no value
/// (`edge_state`), so the ladder names it under its flag alone, which it
/// finds clear there. An unconditional rung would release the slot of the
/// owner, which still names the released block.
#[test]
fn a_handle_owner_rebound_through_a_failing_service_is_not_released_twice() {
    let mut f = Function::new("f");
    let a = f.handle("a", 2);
    f.builder.raising_init(Place::local(a), position(4));
    f.builder.call("g", Vec::new(), true, position(5));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    let assignment = &analysis.implicit_releases;
    assert_eq!(assignment.len(), 1, "{assignment:?}");
    assert_eq!(assignment[0].place, "a");
    assert_eq!(assignment[0].position, position(4));
    assert_eq!(assignment[0].mode, ReleaseMode::Always, "{assignment:?}");
    // Two error edges: the rebinding, where `a` holds nothing, and the call,
    // where it holds its new handle. One rung, under the flag.
    let ladder = analysis.cleanup_of(ExitKind::ErrorBlock);
    assert_eq!(ladder.len(), 1, "{:?}", analysis.cleanup);
    assert_eq!(
        places(ladder.first().copied()),
        vec![("a".to_string(), ReleaseMode::IfFlag(0))]
    );
    let flag = &analysis.drop_flags[0];
    assert_eq!(flag.place, "a");
    assert_eq!(flag.set_at, vec![position(2), position(4)]);
    // The unconditional assignment release clears the flag: the ladder reads
    // it clear on the error edge of the rebinding.
    assert!(
        flag.clear_at.contains(&position(4)),
        "the assignment release clears the flag: {flag:?}"
    );
}

/// V6: two statements of the ownership body on one line. The clear of an
/// unconditional assignment release is not repeated when the tables already
/// clear the flag at the same position, the statement of the release; a clear
/// at another position of the same line is another statement's, and the
/// release must still clear the flag: the ladder reads it on the error edge
/// of the allocation, where the old value is released already. Before the
/// comparison of positions, the rule compared the lines alone and the clear
/// was hidden by the cleanup of the return of line 5.
#[test]
fn an_unconditional_assignment_release_clears_its_flag_beside_a_clear_of_the_same_line() {
    let mut f = Function::new("f");
    let a = f.handle("a", 2);
    let c = f.condition("c", 3);
    let returned = Position::new(5, 10);
    f.builder.if_else(
        c,
        position(4),
        |b| {
            b.return_(Operand::None, returned);
        },
        |_| {},
    );
    let rebound = Position::new(5, 20);
    f.builder.raising_init(Place::local(a), rebound);
    f.builder.call("g", Vec::new(), true, position(6));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    // The return of the arm releases `a` unconditionally at its position,
    // and the rebinding releases the old handle unconditionally in the block
    // that follows the conditional, at another column of the same line.
    let returns = analysis.cleanup_of(ExitKind::Return);
    assert_eq!(returns.len(), 2, "{:?}", analysis.cleanup);
    assert_eq!(returns[0].position, returned, "{:?}", analysis.cleanup);
    let assignment = &analysis.implicit_releases;
    assert_eq!(assignment.len(), 1, "{assignment:?}");
    assert_eq!(assignment[0].position, rebound, "{assignment:?}");
    assert_eq!(assignment[0].mode, ReleaseMode::Always, "{assignment:?}");
    let ladder = analysis.cleanup_of(ExitKind::ErrorBlock);
    assert_eq!(
        places(ladder.first().copied()),
        vec![("a".to_string(), ReleaseMode::IfFlag(0))]
    );
    let flag = &analysis.drop_flags[0];
    assert_eq!(flag.place, "a");
    assert!(
        flag.clear_at.contains(&returned),
        "the return of the arm clears the flag: {flag:?}"
    );
    assert!(
        flag.clear_at.contains(&rebound),
        "the assignment release clears the flag too, at its own position: {flag:?}"
    );
}
