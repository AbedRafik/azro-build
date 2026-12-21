//! The cleanup on the four exits and the drop flags (research document 03,
//! sections 3, 6 and 7; proposal, section 3.2, rules 6 and 7).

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

    fn owner(&mut self, name: &str, line: usize) -> LocalId {
        let id = self.builder.local(name, LocalKind::Owner, position(line));
        self.builder.init(Place::local(id), position(line));
        id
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

#[test]
fn research_03_normal_return_releases_in_reverse_order() {
    let mut f = Function::new("f");
    let a = f.owner("a", 2);
    f.owner("b", 3);
    f.builder.read(Place::local(a), position(4));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    let returns = analysis.cleanup_of(ExitKind::Return);
    assert_eq!(returns.len(), 1);
    assert_eq!(returns[0].position, position(99));
    assert_eq!(
        places(returns.first().copied()),
        vec![
            ("b".to_string(), ReleaseMode::Always),
            ("a".to_string(), ReleaseMode::Always)
        ]
    );
    assert!(analysis.drop_flags.is_empty());
}

#[test]
fn exit_return_is_released_before_the_return() {
    let mut f = Function::new("f");
    let a = f.owner("a", 2);
    let b = f.declared("b", 3);
    f.builder.init(Place::local(b), position(3));
    f.builder.return_(Operand::None, position(4));
    let analysis = analyze(&f.finish());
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
    let _ = a;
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
    f.owner("a", 2);
    f.builder.call("g", Vec::new(), true, position(3));
    f.owner("b", 4);
    let analysis = analyze(&f.finish());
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
fn exit_scope_jump_releases_the_owners_of_the_scope() {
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
        let a = b.local("a", LocalKind::Owner, position(4));
        b.init(Place::local(a), position(4));
        b.if_only(c, position(5), |b| {
            b.break_(position(6));
        });
        let d = b.local("d", LocalKind::Owner, position(7));
        b.init(Place::local(d), position(7));
        b.read(Place::local(d), position(8));
    });
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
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
    let outer = f.owner("outer", 2);
    f.builder.scoped(position(3), |b| {
        let middle = b.local("middle", LocalKind::Owner, position(4));
        b.init(Place::local(middle), position(4));
        b.scoped(position(5), |b| {
            let inner = b.local("inner", LocalKind::Owner, position(6));
            b.init(Place::local(inner), position(6));
        });
        b.read(Place::local(middle), position(8));
    });
    f.builder.read(Place::local(outer), position(10));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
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

#[test]
fn a_conditional_initialization_needs_a_drop_flag() {
    let mut f = Function::new("f");
    let c = f.condition("c", 2);
    let a = f.declared("a", 3);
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
    assert!(flag.clear_at.is_empty());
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
    let returns = analysis.cleanup_of(ExitKind::Return);
    assert_eq!(
        places(returns.first().copied()),
        vec![
            ("b".to_string(), ReleaseMode::IfFlag(0)),
            ("a".to_string(), ReleaseMode::IfFlag(1))
        ]
    );
    assert_eq!(analysis.drop_flags.len(), 2);
    let b_flag = &analysis.drop_flags[0];
    assert_eq!(b_flag.place, "b");
    assert_eq!(b_flag.set_at, vec![position(6)]);
    assert!(b_flag.clear_at.is_empty());
    let a_flag = &analysis.drop_flags[1];
    assert_eq!(a_flag.place, "a");
    assert_eq!(a_flag.set_at, vec![position(2)]);
    assert_eq!(a_flag.clear_at, vec![position(6)]);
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
    assert_eq!(
        places(analysis.cleanup_of(ExitKind::Return).first().copied()),
        vec![("a".to_string(), ReleaseMode::Always)]
    );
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
    let returns = analysis.cleanup_of(ExitKind::Return);
    assert_eq!(
        places(returns.first().copied()),
        vec![("c".to_string(), ReleaseMode::Always)]
    );
}

#[test]
fn a_field_that_moved_is_not_released_with_its_owner() {
    let mut f = Function::new("f");
    let rec = f.declared("rec", 2);
    f.builder.init(Place::local(rec).field(0, "a"), position(3));
    f.builder.init(Place::local(rec).field(1, "b"), position(4));
    let x = f.declared("x", 5);
    f.builder.move_(
        Place::local(x),
        Place::local(rec).field(0, "a"),
        position(5),
    );
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(
        places(analysis.cleanup_of(ExitKind::Return).first().copied()),
        vec![
            ("x".to_string(), ReleaseMode::Always),
            ("rec.b".to_string(), ReleaseMode::Always)
        ]
    );
}

#[test]
fn every_exit_has_its_cleanup_side_table() {
    let mut f = Function::new("f");
    let c = f.condition("c", 2);
    let a = f.owner("a", 3);
    f.builder.scoped(position(4), |b| {
        let inner = b.local("inner", LocalKind::Owner, position(5));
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
