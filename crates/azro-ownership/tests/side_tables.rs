//! The side tables: they describe the body without changing it.

use azro_ownership::*;

fn position(line: usize) -> Position {
    Position::new(line, 5)
}

/// A body with a move, a conditional initialization, a borrow and a call
/// that may fail: every table has something to record.
fn corpus() -> Body {
    let mut b = BodyBuilder::new("corpus", "mem.az");
    let c = b.local("c", LocalKind::Copy, position(1));
    b.init(Place::local(c), position(1));
    let a = b.local("a", LocalKind::Owner, position(2));
    b.init(Place::local(a), position(2));
    let r = b.local("r", LocalKind::SharedRef, position(3));
    b.shared_borrow(r, Place::local(a), position(3));
    let d = b.local("d", LocalKind::Owner, position(4));
    b.if_only(c, position(5), |b| {
        b.init(Place::local(d), position(6));
    });
    b.call("h", vec![Argument::Ref(r)], true, position(8));
    b.read(Place::local(d), position(10));
    let e = b.local("e", LocalKind::Owner, position(11));
    b.move_(Place::local(e), Place::local(a), position(11));
    b.read(Place::local(e), position(12));
    b.read(Place::local(r), position(13));
    b.finish(position(13))
}

#[test]
fn the_analysis_changes_nothing_in_the_body() {
    let body = corpus();
    let before = body.clone();
    let analysis = analyze(&body);
    let after = body.clone();
    assert_eq!(before, after);
    assert_eq!(before, corpus());
    assert!(!analysis.diagnostics.is_empty());
    // Running the analysis again gives the same tables.
    let again = analyze(&body);
    assert_eq!(analysis.identifiers(), again.identifiers());
    assert_eq!(analysis.moves.len(), again.moves.len());
    assert_eq!(analysis.loans_in_scope, again.loans_in_scope);
    assert_eq!(analysis.cleanup, again.cleanup);
    assert_eq!(analysis.drop_flags, again.drop_flags);
    assert_eq!(analysis.result_origins, again.result_origins);
}

#[test]
fn the_side_tables_describe_the_body() {
    let body = corpus();
    let analysis = analyze(&body);
    assert_eq!(
        analysis.identifiers(),
        vec!["E-MEM-UNINIT", "E-MEM-MOVED-LOAN"]
    );
    let diagnostic = &analysis.diagnostics[0];
    assert_eq!(diagnostic.position, position(10));
    assert_eq!(diagnostic.place, "d");

    // Initialization: `a` is initialized everywhere after its assignment,
    // `d` is not initialized on every path.
    let state_at = |line: usize| -> String {
        analysis
            .init_states
            .iter()
            .find(|state| {
                let block = &body.blocks[state.point.block.0];
                let statement = block
                    .statements
                    .get(state.point.index)
                    .map_or(block.terminator.position, |s| s.position);
                statement == position(line)
            })
            .map(|state| {
                format!(
                    "{:?}",
                    (state.maybe_uninitialized.clone(), state.moved.clone())
                )
            })
            .unwrap_or_else(|| panic!("no point at line {line}"))
    };
    assert!(state_at(2).contains("a"));
    assert!(!state_at(3).contains("\"a\""));
    assert!(state_at(10).contains("d"));

    // Moves: the move of `a` into `e`.
    assert_eq!(analysis.moves.len(), 1);
    assert_eq!(analysis.moves[0].place, "a");
    assert_eq!(analysis.moves[0].position, position(11));

    // Loans: the shared borrow of `a`, used by the call and the read.
    assert_eq!(analysis.loans.len(), 1);
    assert_eq!(analysis.loans[0].kind, BorrowKind::Shared);
    assert_eq!(analysis.loans[0].resolved, vec![Place::local(LocalId(1))]);
    assert_eq!(analysis.loans[0].last_use, Some(position(13)));

    // Conflicts: the move of `a` while the loan is in scope.
    assert_eq!(analysis.conflicts.len(), 1);
    assert_eq!(analysis.conflicts[0].loan, LoanId(0));
    assert_eq!(analysis.conflicts[0].position, position(11));

    // Releases: the owners that reach their last use are released there
    // (`d` at line 10 under a flag, `e` at line 12), so the return releases
    // nothing; `a` is moved at line 11 (refused above) and has no site. The
    // error block releases `a` and `d`, `d` under the flag the site reads.
    assert!(analysis.cleanup_of(ExitKind::Return).is_empty());
    assert!(!analysis.cleanup_of(ExitKind::ErrorBlock).is_empty());
    let sites: Vec<(&str, usize)> = analysis
        .last_use_releases
        .iter()
        .map(|site| (site.place.as_str(), site.position.line))
        .collect();
    assert_eq!(sites, vec![("d", 10), ("e", 12)]);
    assert!(analysis.drop_flags.iter().any(|flag| flag.place == "d"));
}

#[test]
fn the_diagnostics_are_rendered_with_their_positions() {
    let body = corpus();
    let analysis = analyze(&body);
    let rendered = analysis.render("mem.az");
    assert!(
        rendered
            .starts_with("error E-MEM-UNINIT at mem.az:10:5: `d` is not initialized on every path")
    );
    assert!(
        rendered.contains(
            "error E-MEM-MOVED-LOAN at mem.az:11:5: move out of `a` because it is borrowed"
        )
    );
    assert!(rendered.contains("--> mem.az:3:5: shared borrow of `a` here"));
    assert!(rendered.contains("--> mem.az:13:5: the borrow later used here"));
    let headline = Diagnostic::new(
        DiagnosticKind::Moved,
        position(4),
        "a",
        "use of moved value `a`",
    )
    .with_label(position(2), "value moved here");
    assert_eq!(
        headline.headline("x.az"),
        "error E-MEM-MOVED at x.az:4:5: use of moved value `a`"
    );
    assert_eq!(
        headline.render("x.az"),
        "error E-MEM-MOVED at x.az:4:5: use of moved value `a`\n  --> x.az:2:5: value moved here"
    );
}

#[test]
fn a_correct_body_of_the_corpus_has_no_diagnostic() {
    let mut b = BodyBuilder::new("f", "ok.az");
    let v = b.local("v", LocalKind::Owner, position(1));
    b.init(Place::local(v), position(1));
    let r = b.local("r", LocalKind::SharedRef, position(2));
    b.shared_borrow(r, Place::local(v).field(0, "a"), position(2));
    let m = b.local("m", LocalKind::ExclusiveRef, position(3));
    b.exclusive_borrow(m, Place::local(v).field(1, "b"), position(3));
    b.read(Place::local(r), position(4));
    b.write(Place::local(m).deref().field(0, "x"), position(5));
    b.read(Place::local(r), position(6));
    let w = b.local("w", LocalKind::Owner, position(7));
    b.init(Place::local(w), position(7));
    b.move_(Place::local(w), Place::local(v).field(1, "b"), position(8));
    let body = b.finish(position(9));
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("ok.az"));
    assert_eq!(analysis.loans.len(), 2);
    assert_eq!(analysis.moves.len(), 1);
}
