//! The origins of a result recorded per exit (decision D-AZ-0143-1;
//! `docs/architecture/EXPLICIT_RELEASE_AND_LOANS_REVISION.md`, section 2):
//! the projection of the loans in scope at each return, bound without LLVM.
//!
//! Each fixture is a `BodyBuilder` program in the style of `tests/borrows.rs`;
//! `p` is a reference parameter, a reference the caller passed and that no
//! loan of the function created. The positions are lines. An origin `p.x`
//! names the place `(*p).x`, a path into the referent of `p`.

use azro_ownership::*;

fn position(line: usize) -> Position {
    Position::new(line, 5)
}

struct Fixture {
    builder: BodyBuilder,
}

impl Fixture {
    fn new(name: &str) -> Self {
        Self {
            builder: BodyBuilder::new(name, "test.az"),
        }
    }

    /// `let c = ...`: a copied value, used as a condition.
    fn condition(&mut self, name: &str, line: usize) -> LocalId {
        let id = self.builder.local(name, LocalKind::Copy, position(line));
        self.builder.init(Place::local(id), position(line));
        id
    }

    /// `own v = alloc`: an owner of pure memory, initialized.
    fn owner(&mut self, name: &str, line: usize) -> LocalId {
        let id = self.builder.local(name, LocalKind::Owner, position(line));
        self.builder.init(Place::local(id), position(line));
        id
    }

    /// A reference parameter: the caller's reference, initialized on entry.
    fn reference_parameter(&mut self, name: &str, kind: LocalKind, line: usize) -> LocalId {
        self.builder.parameter(name, kind, position(line))
    }

    /// `let r = &p`.
    fn shared(&mut self, name: &str, place: Place, line: usize) -> LocalId {
        let id = self
            .builder
            .local(name, LocalKind::SharedRef, position(line));
        self.builder.shared_borrow(id, place, position(line));
        id
    }

    /// `let m = &mut p`.
    fn exclusive(&mut self, name: &str, place: Place, line: usize) -> LocalId {
        let id = self
            .builder
            .local(name, LocalKind::ExclusiveRef, position(line));
        self.builder.exclusive_borrow(id, place, position(line));
        id
    }

    fn use_(&mut self, place: Place, line: usize) {
        self.builder.read(place, position(line));
    }

    fn finish(self) -> Body {
        self.builder.finish(position(99))
    }
}

/// The point of the return at `line`: the terminator of the block that
/// returns there.
fn return_at(body: &Body, line: usize) -> Point {
    body.blocks
        .iter()
        .enumerate()
        .find(|(_, block)| {
            matches!(block.terminator.kind, TerminatorKind::Return(_))
                && block.terminator.position == position(line)
        })
        .map(|(index, block)| Point::new(BlockId(index), block.statements.len()))
        .unwrap_or_else(|| panic!("no return at line {line}"))
}

/// The origins recorded for the return at `line`.
fn origins_at(analysis: &Analysis, body: &Body, line: usize) -> Vec<Place> {
    analysis.origins_of(return_at(body, line)).to_vec()
}

/// The table of the result origins as (line of the return, origins).
fn table(analysis: &Analysis) -> Vec<(usize, Vec<Place>)> {
    analysis
        .result_origins
        .iter()
        .map(|origins| (origins.position.line, origins.origins.clone()))
        .collect()
}

// ----- the fixture: two exits, two origins -----

#[test]
fn two_exits_return_loans_into_two_fields_of_a_reference_parameter() {
    let mut f = Fixture::new("f");
    let p = f.reference_parameter("p", LocalKind::SharedRef, 1);
    let c = f.condition("c", 2);
    let r1 = f.shared("r1", Place::local(p).deref().field(0, "x"), 3);
    let r2 = f.shared("r2", Place::local(p).deref().field(1, "y"), 4);
    f.builder.if_only(c, position(5), |b| {
        b.return_(Operand::Place(Place::local(r1)), position(6));
    });
    f.builder
        .return_(Operand::Place(Place::local(r2)), position(8));
    let body = f.finish();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    // One entry per exit that returns, each with the origin of its own exit.
    assert_eq!(
        table(&analysis),
        vec![
            (6, vec![Place::local(p).field(0, "x")]),
            (8, vec![Place::local(p).field(1, "y")]),
        ]
    );
    assert_eq!(origins_at(&analysis, &body, 6), vec![p.x()]);
    assert_eq!(origins_at(&analysis, &body, 8), vec![p.y()]);
    for origins in &analysis.result_origins {
        assert_eq!(origins.exit, ExitKind::Return);
        assert_eq!(origins.point, return_at(&body, origins.position.line));
    }
    // A point that is no return has no origins.
    assert!(analysis.origins_of(Point::new(BlockId(0), 0)).is_empty());
}

// ----- the pattern of the design (section 2.3) -----

#[test]
fn a_return_in_a_branch_through_a_reference_parameter() {
    // `let r = &mut (*p).x (3); if c { return r (5) }; (*p).x = 1 (7); return (99)`.
    let mut f = Fixture::new("f");
    let p = f.reference_parameter("p", LocalKind::ExclusiveRef, 1);
    let c = f.condition("c", 2);
    let r = f.exclusive("r", Place::local(p).deref().field(0, "x"), 3);
    f.builder.if_only(c, position(4), |b| {
        b.return_(Operand::Place(Place::local(r)), position(5));
    });
    f.builder
        .write(Place::local(p).deref().field(0, "x"), position(7));
    let body = f.finish();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(
        table(&analysis),
        vec![(5, vec![p.x()]), (99, vec![])],
        "the return in the branch borrows `(*p).x`; the last return borrows nothing"
    );
}

// ----- one exit -----

#[test]
fn one_exit_that_returns_a_loan_of_a_reference_parameter() {
    let mut f = Fixture::new("f");
    let p = f.reference_parameter("p", LocalKind::SharedRef, 1);
    let r = f.shared("r", Place::local(p).deref().field(0, "x"), 3);
    f.builder
        .return_(Operand::Place(Place::local(r)), position(5));
    let body = f.finish();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(table(&analysis), vec![(5, vec![p.x()])]);
    assert_eq!(analysis.result_origins.len(), 1);
}

#[test]
fn a_borrow_returned_directly_through_a_reference_parameter() {
    // `return &(*p).x`: the return creates the borrow itself.
    let mut f = Fixture::new("f");
    let p = f.reference_parameter("p", LocalKind::SharedRef, 1);
    f.builder.return_(
        Operand::Borrow {
            place: Place::local(p).deref().field(0, "x"),
            kind: BorrowKind::Shared,
        },
        position(3),
    );
    let body = f.finish();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(table(&analysis), vec![(3, vec![p.x()])]);

    // `return &(*p)`: the whole referent of the parameter.
    let mut f = Fixture::new("f");
    let p = f.reference_parameter("p", LocalKind::ExclusiveRef, 1);
    f.builder.return_(
        Operand::Borrow {
            place: Place::local(p).deref(),
            kind: BorrowKind::Exclusive,
        },
        position(3),
    );
    let body = f.finish();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(table(&analysis), vec![(3, vec![Place::local(p)])]);
}

#[test]
fn the_parameter_reference_returned_as_it_is() {
    // `return p`: the reference the caller passed points into its own referent.
    let mut f = Fixture::new("f");
    let p = f.reference_parameter("p", LocalKind::SharedRef, 1);
    f.builder
        .return_(Operand::Place(Place::local(p)), position(3));
    let body = f.finish();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(table(&analysis), vec![(3, vec![Place::local(p)])]);
}

#[test]
fn a_reference_parameter_passed_on_keeps_its_origin() {
    // `q = p (2); return q (3)`: the local holds the reference of the caller.
    let mut f = Fixture::new("f");
    let p = f.reference_parameter("p", LocalKind::SharedRef, 1);
    let q = f.builder.local("q", LocalKind::SharedRef, position(2));
    f.builder
        .copy(Place::local(q), Place::local(p), position(2));
    f.builder
        .return_(Operand::Place(Place::local(q)), position(3));
    let body = f.finish();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(table(&analysis), vec![(3, vec![Place::local(p)])]);
    assert_eq!(analysis.parameter_holders, vec![vec![p, q]]);

    // The reference of an exclusive parameter moves: `q = move p`.
    let mut f = Fixture::new("f");
    let p = f.reference_parameter("p", LocalKind::ExclusiveRef, 1);
    let q = f.builder.local("q", LocalKind::ExclusiveRef, position(2));
    f.builder
        .move_(Place::local(q), Place::local(p), position(2));
    f.builder
        .return_(Operand::Place(Place::local(q)), position(3));
    let body = f.finish();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(table(&analysis), vec![(3, vec![Place::local(p)])]);
}

// ----- no reference returned -----

#[test]
fn a_return_of_no_value_borrows_nothing() {
    let mut f = Fixture::new("f");
    let p = f.reference_parameter("p", LocalKind::SharedRef, 1);
    let r = f.shared("r", Place::local(p).deref().field(0, "x"), 3);
    f.use_(Place::local(r), 4);
    let body = f.finish();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(table(&analysis), vec![(99, vec![])]);
}

#[test]
fn a_return_of_a_value_that_is_no_reference_borrows_nothing() {
    // A copied value.
    let mut f = Fixture::new("f");
    let n = f.condition("n", 1);
    f.builder
        .return_(Operand::Place(Place::local(n)), position(3));
    let body = f.finish();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(table(&analysis), vec![(3, vec![])]);

    // An owner parameter, returned by move: it is not borrowed, it leaves.
    let mut f = Fixture::new("f");
    let p = f.reference_parameter("p", LocalKind::Owner, 1);
    f.builder
        .return_(Operand::Place(Place::local(p)), position(3));
    let body = f.finish();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(table(&analysis), vec![(3, vec![])]);
}

#[test]
fn a_return_of_a_part_of_a_place_borrows_nothing() {
    // `return rec.x`, `rec` a copied aggregate: a part of a place holds no
    // reference (a reference is held by a plain local alone, rule L1).
    let mut f = Fixture::new("f");
    let rec = f.condition("rec", 1);
    f.builder
        .return_(Operand::Place(Place::local(rec).field(0, "x")), position(3));
    let body = f.finish();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(table(&analysis), vec![(3, vec![])]);
}

#[test]
fn only_the_returns_are_recorded() {
    // A call that may fail gives the function its block of error handling,
    // which ends with the return of an error: that exit carries no result.
    let mut f = Fixture::new("f");
    let p = f.reference_parameter("p", LocalKind::SharedRef, 1);
    let r = f.shared("r", Place::local(p).deref().field(0, "x"), 2);
    f.builder
        .call("g", vec![Argument::Ref(r)], true, position(3));
    f.builder
        .return_(Operand::Place(Place::local(r)), position(4));
    let body = f.finish();
    assert!(body.error_block.is_some());
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(table(&analysis), vec![(4, vec![p.x()])]);

    // A `fail` in a branch is the return of an error, not a return.
    let mut f = Fixture::new("f");
    let p = f.reference_parameter("p", LocalKind::SharedRef, 1);
    let c = f.condition("c", 2);
    let r = f.shared("r", Place::local(p).deref().field(0, "x"), 3);
    f.builder.if_only(c, position(4), |b| {
        b.fail(position(5));
    });
    f.builder
        .return_(Operand::Place(Place::local(r)), position(6));
    let body = f.finish();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(table(&analysis), vec![(6, vec![p.x()])]);
}

// ----- the origins that are escapes -----

#[test]
fn a_returned_borrow_of_a_local_owner_stays_refused_and_the_table_names_it() {
    let mut f = Fixture::new("f");
    let v = f.owner("v", 2);
    f.builder.return_(
        Operand::Borrow {
            place: Place::local(v),
            kind: BorrowKind::Shared,
        },
        position(3),
    );
    let body = f.finish();
    let analysis = analyze(&body);
    assert_eq!(analysis.identifiers(), vec!["E-MEM-ESCAPE"]);
    assert_eq!(table(&analysis), vec![(3, vec![Place::local(v)])]);

    // Through a loan: `let r = &v.x (3); return r (4)`.
    let mut f = Fixture::new("f");
    let v = f.owner("v", 2);
    let r = f.shared("r", Place::local(v).field(0, "x"), 3);
    f.builder
        .return_(Operand::Place(Place::local(r)), position(4));
    let body = f.finish();
    let analysis = analyze(&body);
    assert_eq!(analysis.identifiers(), vec!["E-MEM-ESCAPE"]);
    assert_eq!(table(&analysis), vec![(4, vec![v.x()])]);
}

#[test]
fn a_reborrow_of_a_local_owner_returned_in_a_branch_stays_refused() {
    // `m = &mut v (3); r = &mut (*m).x (4); if c { return r (7) }`: the
    // reference of `r` may be held through both loans, so both are origins.
    let mut f = Fixture::new("f");
    let v = f.owner("v", 2);
    let m = f.exclusive("m", Place::local(v), 3);
    let r = f.exclusive("r", Place::local(m).deref().field(0, "x"), 4);
    let c = f.condition("c", 5);
    f.builder.if_only(c, position(6), |b| {
        b.return_(Operand::Place(Place::local(r)), position(7));
    });
    let body = f.finish();
    let analysis = analyze(&body);
    assert_eq!(analysis.identifiers(), vec!["E-MEM-ESCAPE", "E-MEM-ESCAPE"]);
    assert_eq!(
        table(&analysis),
        vec![(7, vec![Place::local(v), v.x()]), (99, vec![])]
    );
}

// ----- through the loans -----

#[test]
fn a_reborrow_of_a_reference_parameter() {
    // `r = &mut (*m).y` with `m` a reference parameter: the loan extends no
    // loan of the function; its root is the parameter, so its resolved place
    // is the path into it.
    let mut f = Fixture::new("f");
    let m = f.reference_parameter("m", LocalKind::ExclusiveRef, 1);
    let r = f.exclusive("r", Place::local(m).deref().field(1, "y"), 3);
    f.builder
        .return_(Operand::Place(Place::local(r)), position(5));
    let body = f.finish();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(table(&analysis), vec![(5, vec![m.y()])]);
    assert_eq!(
        analysis.loans[0].resolved,
        vec![m.y()],
        "the root of a loan through a reference parameter is the parameter"
    );
    assert!(analysis.loans[0].parents.is_empty());
    assert_eq!(analysis.parameters, vec![m]);
    assert_eq!(analysis.parameter_holders, vec![vec![m]]);
}

#[test]
fn a_chain_of_reborrows_through_a_reference_parameter() {
    // `r = &mut (*m).y (3); s = &mut (*r).z (4); return s (5)`: `s` may hold
    // the reference of both loans, each with its own path into the parameter.
    let mut f = Fixture::new("f");
    let m = f.reference_parameter("m", LocalKind::ExclusiveRef, 1);
    let r = f.exclusive("r", Place::local(m).deref().field(1, "y"), 3);
    let s = f.exclusive("s", Place::local(r).deref().field(0, "z"), 4);
    f.builder
        .return_(Operand::Place(Place::local(s)), position(5));
    let body = f.finish();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(
        table(&analysis),
        vec![(5, vec![m.y(), m.y().field(0, "z")])]
    );
}

#[test]
fn a_copy_of_the_holder_keeps_the_origins() {
    // `r = &(*p).x (3); r2 = r (4); return r2 (5)`.
    let mut f = Fixture::new("f");
    let p = f.reference_parameter("p", LocalKind::SharedRef, 1);
    let r = f.shared("r", Place::local(p).deref().field(0, "x"), 3);
    let r2 = f.builder.local("r2", LocalKind::SharedRef, position(4));
    f.builder
        .copy(Place::local(r2), Place::local(r), position(4));
    f.builder
        .return_(Operand::Place(Place::local(r2)), position(5));
    let body = f.finish();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(table(&analysis), vec![(5, vec![p.x()])]);
}

#[test]
fn a_borrow_returned_through_a_holder_of_a_loan() {
    // `let v = alloc (2); let m = &mut v (3); return &(*m).x (4)`: the place
    // goes through the reference `m` holds; the origin is `v.x`, an escape.
    let mut f = Fixture::new("f");
    let v = f.owner("v", 2);
    let m = f.exclusive("m", Place::local(v), 3);
    f.builder.return_(
        Operand::Borrow {
            place: Place::local(m).deref().field(0, "x"),
            kind: BorrowKind::Exclusive,
        },
        position(4),
    );
    let body = f.finish();
    let analysis = analyze(&body);
    assert_eq!(analysis.identifiers(), vec!["E-MEM-ESCAPE"]);
    assert_eq!(table(&analysis), vec![(4, vec![v.x()])]);
}

// ----- the projection changes no verdict -----

#[test]
fn running_the_analysis_again_gives_the_same_table() {
    // `let r = &(*p) (3); return r (4)`: the whole referent of the parameter.
    let mut f = Fixture::new("f");
    let p = f.reference_parameter("p", LocalKind::SharedRef, 1);
    let r = f.shared("r", Place::local(p).deref(), 3);
    f.builder
        .return_(Operand::Place(Place::local(r)), position(4));
    let body = f.finish();
    let analysis = analyze(&body);
    let again = analyze(&body);
    assert!(analysis.is_accepted());
    assert_eq!(analysis.result_origins, again.result_origins);
    assert_eq!(table(&analysis), vec![(4, vec![Place::local(p)])]);
}

/// The places of the assertions, by the names of the design.
trait Origin {
    fn x(self) -> Place;
    fn y(self) -> Place;
}

impl Origin for LocalId {
    fn x(self) -> Place {
        Place::local(self).field(0, "x")
    }

    fn y(self) -> Place {
        Place::local(self).field(1, "y")
    }
}
