//! Loans on the corpus of the proposal (section 10) and of research document
//! 02 (section 7): shared and exclusive borrows, the end of a loan after the
//! last use, reborrows, disjoint places and escapes.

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

    fn owner(&mut self, name: &str, line: usize) -> LocalId {
        let id = self.builder.local(name, LocalKind::Owner, position(line));
        self.builder.init(Place::local(id), position(line));
        id
    }

    fn shared(&mut self, name: &str, place: Place, line: usize) -> LocalId {
        let id = self
            .builder
            .local(name, LocalKind::SharedRef, position(line));
        self.builder.shared_borrow(id, place, position(line));
        id
    }

    fn exclusive(&mut self, name: &str, place: Place, line: usize) -> LocalId {
        let id = self
            .builder
            .local(name, LocalKind::ExclusiveRef, position(line));
        self.builder.exclusive_borrow(id, place, position(line));
        id
    }

    fn finish(self) -> Body {
        self.builder.finish(position(99))
    }
}

#[test]
fn proposal_case_3_shared_and_exclusive_borrows_conflict() {
    let mut f = Function::new("f");
    let v = f.owner("v", 2);
    let r = f.shared("r", Place::local(v), 3);
    let m = f.exclusive("m", Place::local(v), 4);
    f.builder.read(Place::local(r), position(5));
    f.builder.read(Place::local(m), position(6));
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-CONFLICT"]);
    let diagnostic = &analysis.diagnostics[0];
    assert_eq!(diagnostic.position, position(4));
    assert_eq!(diagnostic.message, "conflicting exclusive borrow of `v`");
    assert_eq!(diagnostic.labels[0].position, position(3));
    assert_eq!(diagnostic.labels[0].text, "shared borrow of `v` here");
    assert_eq!(diagnostic.labels[1].position, position(5));
    assert_eq!(diagnostic.labels[1].text, "first borrow later used here");
}

#[test]
fn proposal_case_4_borrow_ends_after_its_last_use() {
    let mut f = Function::new("f");
    let v = f.owner("v", 2);
    let r = f.shared("r", Place::local(v), 3);
    f.builder.read(Place::local(r), position(4));
    let m = f.exclusive("m", Place::local(v), 5);
    f.builder
        .write(Place::local(m).deref().field(0, "x"), position(6));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(analysis.loans.len(), 2);
    assert_eq!(analysis.loans[0].last_use, Some(position(4)));
    assert_eq!(analysis.loans[1].last_use, Some(position(6)));
}

#[test]
fn proposal_case_4_borrow_that_escapes_its_owner() {
    let mut f = Function::new("f");
    let v = f.owner("v", 2);
    f.builder.return_(
        Operand::Borrow {
            place: Place::local(v),
            kind: BorrowKind::Shared,
        },
        position(3),
    );
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-ESCAPE"]);
    let diagnostic = &analysis.diagnostics[0];
    assert_eq!(diagnostic.position, position(3));
    assert_eq!(diagnostic.message, "borrow of `v` escapes its owner");
}

#[test]
fn research_02_d1_returning_a_shared_borrow_of_an_owner_is_refused() {
    let mut f = Function::new("f");
    let v = f.owner("v", 2);
    let r = f.shared("r", Place::local(v), 3);
    f.builder
        .return_(Operand::Place(Place::local(r)), position(4));
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-ESCAPE"]);
    let diagnostic = &analysis.diagnostics[0];
    assert_eq!(diagnostic.position, position(4));
    assert_eq!(diagnostic.labels[0].position, position(3));
    assert_eq!(diagnostic.labels[0].text, "shared borrow of `v` here");
}

#[test]
fn research_02_d2_a_borrow_stored_in_an_outer_place_escapes_at_the_scope_exit() {
    let mut f = Function::new("f");
    let outer = f.builder.local("outer", LocalKind::SharedRef, position(2));
    f.builder.scoped(position(3), |b| {
        let inner = b.local("inner", LocalKind::Owner, position(4));
        b.init(Place::local(inner), position(4));
        let r = b.local("r", LocalKind::SharedRef, position(5));
        b.shared_borrow(r, Place::local(inner), position(5));
        b.move_(Place::local(outer), Place::local(r), position(6));
    });
    f.builder.read(Place::local(outer), position(8));
    let analysis = analyze(&f.finish());
    assert_eq!(
        analysis.identifiers(),
        vec!["E-MEM-ESCAPE"],
        "{}",
        analysis.render("test.az")
    );
    let diagnostic = &analysis.diagnostics[0];
    assert_eq!(diagnostic.position, position(3));
    assert_eq!(diagnostic.message, "borrow of `inner` escapes its owner");
    let texts: Vec<&str> = diagnostic.labels.iter().map(|l| l.text.as_str()).collect();
    assert!(texts.contains(&"owner released here"));
    assert!(texts.contains(&"borrow later used here"));
    assert_eq!(diagnostic.labels[2].position, position(8));
}

#[test]
fn research_02_a_several_shared_borrows_and_a_direct_read() {
    let mut f = Function::new("f");
    let v = f.owner("v", 2);
    let r1 = f.shared("r1", Place::local(v), 3);
    let r2 = f.shared("r2", Place::local(v), 4);
    f.builder.read(Place::local(v), position(5));
    f.builder.read(Place::local(r1), position(6));
    f.builder.read(Place::local(r2), position(7));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
}

#[test]
fn research_02_b1_two_exclusive_borrows() {
    let mut f = Function::new("f");
    let v = f.owner("v", 2);
    let m1 = f.exclusive("m1", Place::local(v), 3);
    let m2 = f.exclusive("m2", Place::local(v), 4);
    f.builder.read(Place::local(m1), position(5));
    f.builder.read(Place::local(m2), position(6));
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-CONFLICT"]);
    assert_eq!(
        analysis.diagnostics[0].message,
        "conflicting exclusive borrow of `v`"
    );
    assert_eq!(analysis.diagnostics[0].position, position(4));
}

#[test]
fn research_02_b2_read_and_write_before_the_last_use() {
    let mut f = Function::new("f");
    let v = f.owner("v", 2);
    let m = f.exclusive("m", Place::local(v), 3);
    f.builder.read(Place::local(v), position(4));
    f.builder.read(Place::local(m), position(5));
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-ACCESS"]);
    let diagnostic = &analysis.diagnostics[0];
    assert_eq!(
        diagnostic.message,
        "use of `v` while it is exclusively borrowed"
    );
    assert_eq!(diagnostic.position, position(4));
    assert_eq!(diagnostic.labels[0].position, position(3));
    assert_eq!(diagnostic.labels[1].position, position(5));
    assert_eq!(diagnostic.labels[1].text, "the borrow later used here");

    let mut f = Function::new("f");
    let v = f.owner("v", 2);
    let r = f.shared("r", Place::local(v), 3);
    f.builder.read(Place::local(r), position(4));
    f.exclusive("m2", Place::local(v), 5);
    f.builder.read(Place::local(r), position(6));
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-CONFLICT"]);
    assert_eq!(analysis.diagnostics[0].position, position(5));
}

#[test]
fn research_02_c1_write_after_the_last_use_is_accepted() {
    let mut f = Function::new("f");
    let v = f.owner("v", 2);
    let m = f.exclusive("m", Place::local(v), 3);
    f.builder
        .write(Place::local(m).deref().field(0, "x"), position(4));
    f.builder.read(Place::local(m), position(5));
    f.builder.write(Place::local(v).field(0, "x"), position(6));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
}

#[test]
fn research_02_c2_write_before_the_last_use_is_refused() {
    let mut f = Function::new("f");
    let v = f.owner("v", 2);
    let m = f.exclusive("m", Place::local(v), 3);
    f.builder.write(Place::local(v).field(0, "x"), position(4));
    f.builder.read(Place::local(m), position(5));
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-ACCESS"]);
    let diagnostic = &analysis.diagnostics[0];
    assert_eq!(
        diagnostic.message,
        "assignment to `v.x` while it is exclusive borrowed"
    );
    assert_eq!(diagnostic.position, position(4));
}

#[test]
fn research_02_c3_a_write_in_a_loop_before_a_later_use() {
    let mut f = Function::new("f");
    let v = f.owner("v", 2);
    let r = f.shared("r", Place::local(v), 3);
    f.builder.loop_(position(4), |b| {
        b.write(Place::local(v).field(0, "x"), position(5));
        b.read(Place::local(r), position(6));
    });
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-ACCESS"]);
    assert_eq!(analysis.diagnostics[0].position, position(5));
    assert_eq!(analysis.diagnostics[0].labels[1].position, position(6));
}

#[test]
fn proposal_case_5_disjoint_fields_and_indexes() {
    let mut f = Function::new("f");
    let rec = f.owner("rec", 2);
    let ra = f.shared("ra", Place::local(rec).field(0, "a"), 3);
    let rb = f.shared("rb", Place::local(rec).field(1, "b"), 4);
    f.builder.read(Place::local(ra), position(5));
    f.builder.read(Place::local(rb), position(6));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));

    let mut f = Function::new("f");
    let rec = f.owner("rec", 2);
    let ma = f.exclusive("ma", Place::local(rec).field(0, "a"), 3);
    let mb = f.exclusive("mb", Place::local(rec).field(1, "b"), 4);
    f.builder.read(Place::local(ma), position(5));
    f.builder.read(Place::local(mb), position(6));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
}

#[test]
fn proposal_case_5_the_whole_overlaps_a_field() {
    let mut f = Function::new("f");
    let rec = f.owner("rec", 2);
    let ra = f.shared("ra", Place::local(rec).field(0, "a"), 3);
    let m = f.exclusive("m", Place::local(rec), 4);
    f.builder.read(Place::local(ra), position(5));
    f.builder.read(Place::local(m), position(6));
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-CONFLICT"]);
    assert_eq!(
        analysis.diagnostics[0].message,
        "conflicting exclusive borrow of `rec`"
    );

    let mut f = Function::new("f");
    let rec = f.owner("rec", 2);
    let ma = f.exclusive("ma", Place::local(rec).field(0, "a"), 3);
    f.builder.read(Place::local(rec), position(4));
    f.builder.read(Place::local(ma), position(5));
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-ACCESS"]);
}

#[test]
fn proposal_case_5_constant_and_variable_indexes() {
    let mut f = Function::new("f");
    let v = f.owner("v", 2);
    let r0 = f.exclusive("r0", Place::local(v).const_index(0), 3);
    let r1 = f.exclusive("r1", Place::local(v).const_index(1), 4);
    f.builder.read(Place::local(r0), position(5));
    f.builder.read(Place::local(r1), position(6));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));

    let mut f = Function::new("f");
    let v = f.owner("v", 2);
    let r0 = f.exclusive("r0", Place::local(v).var_index(), 3);
    let r1 = f.exclusive("r1", Place::local(v).var_index(), 4);
    f.builder.read(Place::local(r0), position(5));
    f.builder.read(Place::local(r1), position(6));
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-CONFLICT"]);
    assert_eq!(analysis.diagnostics[0].position, position(4));
}

#[test]
fn research_01_move_of_a_borrowed_value() {
    let mut f = Function::new("f");
    let v = f.owner("v", 2);
    let r = f.shared("r", Place::local(v), 3);
    let b = f.builder.local("b", LocalKind::Owner, position(4));
    f.builder
        .move_(Place::local(b), Place::local(v), position(4));
    f.builder.read(Place::local(r), position(5));
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-MOVED-LOAN"]);
    let diagnostic = &analysis.diagnostics[0];
    assert_eq!(diagnostic.position, position(4));
    assert_eq!(diagnostic.message, "move out of `v` because it is borrowed");
    assert_eq!(diagnostic.labels[0].position, position(3));
}

#[test]
fn research_01_access_under_an_exclusive_borrow() {
    let mut f = Function::new("f");
    let v = f.owner("v", 2);
    let m = f.exclusive("m", Place::local(v), 3);
    f.builder.read(Place::local(v), position(4));
    f.builder.read(Place::local(m), position(5));
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-ACCESS"]);
    assert_eq!(analysis.diagnostics[0].position, position(4));
}

#[test]
fn research_01_mutable_borrow_under_a_shared_borrow() {
    let mut f = Function::new("f");
    let v = f.owner("v", 2);
    let r = f.shared("r", Place::local(v), 3);
    let m = f.exclusive("m", Place::local(v), 4);
    f.builder.read(Place::local(r), position(5));
    f.builder.read(Place::local(m), position(6));
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-CONFLICT"]);
}

#[test]
fn a_write_through_a_shared_borrow_is_refused() {
    let mut f = Function::new("f");
    let v = f.owner("v", 2);
    let r = f.shared("r", Place::local(v), 3);
    f.builder
        .write(Place::local(r).deref().field(0, "x"), position(4));
    f.builder.read(Place::local(r), position(5));
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-ACCESS"]);
    // The message names the access; the label names the shared borrow.
    assert_eq!(
        analysis.diagnostics[0].message,
        "write of `(*r).x` through a shared borrow"
    );
    assert_eq!(
        analysis.diagnostics[0].labels[0].text,
        "shared borrow of `v` here"
    );
}

#[test]
fn research_02_f_a_reborrow_extends_the_loan() {
    let mut f = Function::new("f");
    let v = f.owner("v", 2);
    let m = f.exclusive("m", Place::local(v), 3);
    let m2 = f.exclusive("m2", Place::local(m).deref(), 4);
    f.builder.write(Place::local(v).field(0, "x"), position(5));
    f.builder.read(Place::local(m2), position(6));
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-ACCESS"]);
    assert_eq!(analysis.diagnostics[0].position, position(5));
    assert_eq!(analysis.diagnostics[0].labels[1].position, position(6));
    let loan = &analysis.loans[1];
    assert_eq!(loan.parents, vec![LoanId(0)]);
    assert_eq!(loan.resolved, vec![Place::local(v)]);

    let mut f = Function::new("f");
    let v = f.owner("v", 2);
    let m = f.exclusive("m", Place::local(v), 3);
    let m2 = f.exclusive("m2", Place::local(m).deref(), 4);
    f.builder.read(Place::local(m2), position(5));
    f.builder.write(Place::local(v).field(0, "x"), position(6));
    let analysis = analyze(&f.finish());
    // The loan ends with the last use of the reference derived from it.
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));

    let mut f = Function::new("f");
    let v = f.owner("v", 2);
    let m = f.exclusive("m", Place::local(v), 3);
    let m2 = f.exclusive("m2", Place::local(m).deref(), 4);
    f.builder
        .write(Place::local(m2).deref().field(0, "x"), position(5));
    f.builder.read(Place::local(m2), position(6));
    f.builder.write(Place::local(v).field(0, "x"), position(7));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
}

#[test]
fn a_reference_used_after_a_reborrow_conflicts_with_it() {
    let mut f = Function::new("f");
    let v = f.owner("v", 2);
    let m = f.exclusive("m", Place::local(v), 3);
    let m2 = f.exclusive("m2", Place::local(m).deref(), 4);
    f.builder
        .write(Place::local(m).deref().field(0, "x"), position(5));
    f.builder.read(Place::local(m2), position(6));
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-ACCESS"]);
}

#[test]
fn a_loan_ends_when_its_reference_is_assigned_again() {
    let mut f = Function::new("f");
    let v = f.owner("v", 2);
    let w = f.owner("w", 3);
    let r = f.builder.local("r", LocalKind::SharedRef, position(4));
    f.builder.shared_borrow(r, Place::local(v), position(4));
    f.builder.shared_borrow(r, Place::local(w), position(5));
    f.builder.read(Place::local(r), position(6));
    f.builder.write(Place::local(v).field(0, "x"), position(7));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
}

#[test]
fn a_call_argument_borrows_for_the_call_only() {
    let mut f = Function::new("f");
    let v = f.owner("v", 2);
    let r = f.shared("r", Place::local(v), 3);
    f.builder.call(
        "g",
        vec![Argument::exclusive(Place::local(v))],
        false,
        position(4),
    );
    f.builder.read(Place::local(r), position(5));
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-CONFLICT"]);
    assert_eq!(analysis.diagnostics[0].position, position(4));

    let mut f = Function::new("f");
    let v = f.owner("v", 2);
    let r = f.shared("r", Place::local(v), 3);
    f.builder.write(Place::local(v).field(0, "x"), position(4));
    f.builder.call(
        "g",
        vec![Argument::shared(Place::local(v)), Argument::Ref(r)],
        false,
        position(5),
    );
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-ACCESS"]);
    assert_eq!(analysis.diagnostics[0].position, position(4));
    assert_eq!(analysis.diagnostics[0].labels[1].position, position(5));
}

#[test]
fn the_side_tables_of_the_loans() {
    let mut f = Function::new("f");
    let v = f.owner("v", 2);
    let r = f.shared("r", Place::local(v), 3);
    f.builder.read(Place::local(r), position(4));
    f.builder.write(Place::local(v).field(0, "x"), position(5));
    let body = f.finish();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(analysis.loans.len(), 1);
    assert_eq!(analysis.loans[0].holder, r);
    assert_eq!(analysis.loans[0].last_use, Some(position(4)));
    assert_eq!(analysis.loans[0].position, position(3));
    let in_scope: Vec<bool> = analysis
        .loans_in_scope
        .iter()
        .map(|at| at.loans.contains(&LoanId(0)))
        .collect();
    // The loan is in scope from its borrow up to its last use, and not after.
    assert!(!in_scope[0]);
    assert!(!in_scope[1]);
    assert!(in_scope[2]);
    assert!(!in_scope[3]);
    assert!(!in_scope[in_scope.len() - 1]);
    assert!(analysis.conflicts.is_empty());
}

// ----- the loans through a reference parameter -----

/// A reference parameter: the reference the caller passed, which no loan of
/// this function created.
fn reference_parameter(f: &mut Function, name: &str, kind: LocalKind) -> LocalId {
    f.builder.parameter(name, kind, position(1))
}

fn condition(f: &mut Function, name: &str, line: usize) -> LocalId {
    let id = f.builder.local(name, LocalKind::Copy, position(line));
    f.builder.init(Place::local(id), position(line));
    id
}

// `p: &mut T; r = &mut (*p).x (3); (*p).x = 1 (4 or 5); use(r)`: Rust
// refuses it (E0499). The reborrow through the parameter is a loan rooted at
// the parameter, and the access through the parameter resolves to the same
// place, as for a local owner.
#[test]
fn a_reborrow_through_an_exclusive_reference_parameter_is_protected() {
    for branch in [false, true] {
        let mut f = Function::new("f");
        let p = reference_parameter(&mut f, "p", LocalKind::ExclusiveRef);
        let c = condition(&mut f, "c", 2);
        let r = f.exclusive("r", Place::local(p).deref().field(0, "x"), 3);
        let write = if branch {
            f.builder.if_only(c, position(4), |b| {
                b.write(Place::local(p).deref().field(0, "x"), position(5));
            });
            5
        } else {
            f.builder
                .write(Place::local(p).deref().field(0, "x"), position(4));
            4
        };
        let use_line = if branch { 7 } else { 5 };
        f.builder.read(Place::local(r), position(use_line));
        let analysis = analyze(&f.finish());
        assert_eq!(
            analysis.identifiers(),
            vec!["E-MEM-ACCESS"],
            "branch = {branch}: {}",
            analysis.render("test.az")
        );
        let diagnostic = &analysis.diagnostics[0];
        assert_eq!(diagnostic.position, position(write));
        assert_eq!(
            diagnostic.message,
            "assignment to `(*p).x` while it is exclusive borrowed"
        );
        assert_eq!(diagnostic.labels[0].position, position(3));
        assert_eq!(
            diagnostic.labels[0].text,
            "exclusive borrow of `(*p).x` here"
        );
        assert_eq!(diagnostic.labels[1].position, position(use_line));
        assert_eq!(diagnostic.labels[1].text, "the borrow later used here");
        // The root of the loan is the parameter.
        assert_eq!(analysis.loans.len(), 1);
        assert!(analysis.loans[0].parents.is_empty());
        assert_eq!(analysis.loans[0].resolved, vec![p.x()]);
        assert_eq!(analysis.parameters, vec![p]);
        assert_eq!(analysis.parameter_holders, vec![vec![p]]);
        assert_eq!(analysis.conflicts.len(), 1);
        assert_eq!(analysis.conflicts[0].loan, LoanId(0));
    }
}

// The shared reborrow of an exclusive parameter: the write is refused as a
// write under a shared loan (E0506 in Rust).
#[test]
fn a_shared_reborrow_through_an_exclusive_reference_parameter_is_protected() {
    let mut f = Function::new("f");
    let p = reference_parameter(&mut f, "p", LocalKind::ExclusiveRef);
    let r = f.shared("r", Place::local(p).deref().field(0, "x"), 3);
    f.builder
        .write(Place::local(p).deref().field(0, "x"), position(4));
    f.builder.read(Place::local(r), position(5));
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-ACCESS"]);
    let diagnostic = &analysis.diagnostics[0];
    assert_eq!(diagnostic.position, position(4));
    assert_eq!(
        diagnostic.message,
        "assignment to `(*p).x` while it is shared borrowed"
    );
    assert_eq!(analysis.loans[0].resolved, vec![p.x()]);
}

// A shared parameter gives a shared reference: a write through it is refused
// as a write through a shared borrow is, with or without a live reborrow.
#[test]
fn a_write_through_a_shared_reference_parameter_is_refused() {
    for reborrow in [false, true] {
        let mut f = Function::new("f");
        let p = reference_parameter(&mut f, "p", LocalKind::SharedRef);
        let r = reborrow.then(|| f.shared("r", Place::local(p).deref().field(0, "x"), 3));
        let line = if reborrow { 4 } else { 3 };
        f.builder
            .write(Place::local(p).deref().field(0, "x"), position(line));
        if let Some(r) = r {
            f.builder.read(Place::local(r), position(5));
        }
        let analysis = analyze(&f.finish());
        assert_eq!(
            analysis.identifiers(),
            vec!["E-MEM-ACCESS"],
            "reborrow = {reborrow}: {}",
            analysis.render("test.az")
        );
        let diagnostic = &analysis.diagnostics[0];
        assert_eq!(diagnostic.position, position(line));
        assert_eq!(
            diagnostic.message,
            "write of `(*p).x` through a shared reference"
        );
        assert_eq!(diagnostic.labels[0].position, position(1));
        assert_eq!(
            diagnostic.labels[0].text,
            "`p` is a shared reference of the caller"
        );
    }
}

// The parameter's reference moved into a local (`m = p`), then the reborrow
// through `m`: the root is still the parameter.
#[test]
fn a_reference_parameter_moved_into_a_local_keeps_its_root() {
    let mut f = Function::new("f");
    let p = reference_parameter(&mut f, "p", LocalKind::ExclusiveRef);
    let m = f.builder.local("m", LocalKind::ExclusiveRef, position(2));
    f.builder
        .move_(Place::local(m), Place::local(p), position(2));
    let r = f.exclusive("r", Place::local(m).deref().field(0, "x"), 3);
    f.builder
        .write(Place::local(m).deref().field(0, "x"), position(4));
    f.builder.read(Place::local(r), position(5));
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-ACCESS"]);
    let diagnostic = &analysis.diagnostics[0];
    assert_eq!(diagnostic.position, position(4));
    assert_eq!(
        diagnostic.message,
        "assignment to `(*m).x` while it is exclusive borrowed"
    );
    assert_eq!(analysis.loans[0].resolved, vec![p.x()]);
    assert_eq!(analysis.parameter_holders, vec![vec![p, m]]);
}

// `r = &mut (*p).x (2); q = &mut (*p) (3); use(r) (5)`: a whole reborrow of
// the referent conflicts with the loan into its field (E0499 in Rust), and
// the write through `q` with the loan into it.
#[test]
fn a_whole_reborrow_of_a_reference_parameter_conflicts_with_a_loan_into_it() {
    let mut f = Function::new("f");
    let p = reference_parameter(&mut f, "p", LocalKind::ExclusiveRef);
    let r = f.exclusive("r", Place::local(p).deref().field(0, "x"), 2);
    let q = f.exclusive("q", Place::local(p).deref(), 3);
    f.builder
        .write(Place::local(q).deref().field(0, "x"), position(4));
    f.builder.read(Place::local(r), position(5));
    let analysis = analyze(&f.finish());
    assert_eq!(
        analysis.identifiers(),
        vec!["E-MEM-CONFLICT", "E-MEM-ACCESS"],
        "{}",
        analysis.render("test.az")
    );
    assert_eq!(
        analysis.diagnostics[0].message,
        "conflicting exclusive borrow of `(*p)`"
    );
    assert_eq!(analysis.diagnostics[0].position, position(3));
    assert_eq!(analysis.diagnostics[1].position, position(4));
    assert_eq!(analysis.loans[1].resolved, vec![Place::local(p)]);
    let _ = q;
}

// The accepted forms stay accepted: the loan ends with the last use of its
// reference, and a place disjoint from the loan is not a conflict.
#[test]
fn the_accepted_forms_through_a_reference_parameter_stay_accepted() {
    // `r = &mut (*p).x (3); use(r) (4); (*p).x = 1 (5)`.
    let mut f = Function::new("f");
    let p = reference_parameter(&mut f, "p", LocalKind::ExclusiveRef);
    let r = f.exclusive("r", Place::local(p).deref().field(0, "x"), 3);
    f.builder.read(Place::local(r), position(4));
    f.builder
        .write(Place::local(p).deref().field(0, "x"), position(5));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));

    // `r = &(*p).x (3); (*p).y = 1 (4); use(r) (5)`: disjoint fields.
    let mut f = Function::new("f");
    let p = reference_parameter(&mut f, "p", LocalKind::ExclusiveRef);
    let r = f.shared("r", Place::local(p).deref().field(0, "x"), 3);
    f.builder
        .write(Place::local(p).deref().field(1, "y"), position(4));
    f.builder.read(Place::local(r), position(5));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));

    // `r = &(*p).x (3); use(r) (4); m = &mut (*p).x (5); use(m) (6)`.
    let mut f = Function::new("f");
    let p = reference_parameter(&mut f, "p", LocalKind::ExclusiveRef);
    let r = f.shared("r", Place::local(p).deref().field(0, "x"), 3);
    f.builder.read(Place::local(r), position(4));
    let m = f.exclusive("m", Place::local(p).deref().field(0, "x"), 5);
    f.builder.read(Place::local(m), position(6));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));

    // `r = &(*p).x (3); g(p) (4); use(r) (5)`: a shared reference passed on.
    let mut f = Function::new("f");
    let p = reference_parameter(&mut f, "p", LocalKind::SharedRef);
    let r = f.shared("r", Place::local(p).deref().field(0, "x"), 3);
    f.builder
        .call("g", vec![Argument::Ref(p)], false, position(4));
    f.builder.read(Place::local(r), position(5));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
}

/// The places of the assertions, by the names of the design.
trait Origin {
    fn x(self) -> Place;
}

impl Origin for LocalId {
    fn x(self) -> Place {
        Place::local(self).field(0, "x")
    }
}

// ----- the remarks of the review VERIFY-22 (AZ-0147) -----

// A reference local defined again as a whole no longer holds the reference
// it held: the rows of the holders lose it, as the liveness of the locals
// does. `p: &mut T (1); own v = alloc (2); m = p (3); r = &mut (*m).x (4);
// m = &mut v (5); (*m).x = 1 (6); use(r) (7)`: the write of line 6 goes
// through the reference of line 5, into `v`; the loan of line 4, rooted at
// `p.x`, is still in scope and is not crossed. rustc accepts the twin.
#[test]
fn a_reference_local_defined_again_no_longer_holds_the_reference_it_held() {
    let mut f = Function::new("f");
    let p = reference_parameter(&mut f, "p", LocalKind::ExclusiveRef);
    let v = f.owner("v", 2);
    let m = f.builder.local("m", LocalKind::ExclusiveRef, position(3));
    f.builder
        .move_(Place::local(m), Place::local(p), position(3));
    let r = f.exclusive("r", Place::local(m).deref().field(0, "x"), 4);
    f.builder.exclusive_borrow(m, Place::local(v), position(5));
    f.builder
        .write(Place::local(m).deref().field(0, "x"), position(6));
    f.builder.read(Place::local(r), position(7));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    // The summary over the whole body is unchanged: `m` held the caller's
    // reference up to line 5.
    assert_eq!(analysis.parameter_holders, vec![vec![p, m]]);
    assert_eq!(analysis.loans.len(), 2);
    assert_eq!(analysis.loans[0].resolved, vec![p.x()]);
    assert_eq!(analysis.loans[1].resolved, vec![Place::local(v)]);
    assert!(analysis.conflicts.is_empty(), "{:?}", analysis.conflicts);

    // The same by a copy of another reference: `q: &mut T (1); m = p (2);
    // r = &mut (*m).x (3); m = q (4); (*m).x = 1 (5); use(r) (6)`. The
    // local receives the rows of `q` and keeps none of `p`.
    let mut f = Function::new("f");
    let p = reference_parameter(&mut f, "p", LocalKind::ExclusiveRef);
    let q = reference_parameter(&mut f, "q", LocalKind::ExclusiveRef);
    let m = f.builder.local("m", LocalKind::ExclusiveRef, position(2));
    f.builder
        .move_(Place::local(m), Place::local(p), position(2));
    let r = f.exclusive("r", Place::local(m).deref().field(0, "x"), 3);
    f.builder
        .move_(Place::local(m), Place::local(q), position(4));
    f.builder
        .write(Place::local(m).deref().field(0, "x"), position(5));
    f.builder.read(Place::local(r), position(6));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(analysis.loans[0].resolved, vec![p.x()]);
    assert!(analysis.conflicts.is_empty(), "{:?}", analysis.conflicts);

    // The control: the local that keeps the reference of the parameter is
    // still protected (`a_reborrow_through_an_exclusive_reference_parameter_
    // is_protected`): the rows are lost at a definition alone.
    let mut f = Function::new("f");
    let p = reference_parameter(&mut f, "p", LocalKind::ExclusiveRef);
    let m = f.builder.local("m", LocalKind::ExclusiveRef, position(2));
    f.builder
        .move_(Place::local(m), Place::local(p), position(2));
    let r = f.exclusive("r", Place::local(m).deref().field(0, "x"), 3);
    f.builder.read(Place::local(m), position(4));
    f.builder
        .write(Place::local(m).deref().field(0, "x"), position(5));
    f.builder.read(Place::local(r), position(6));
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-ACCESS"]);
    assert_eq!(analysis.conflicts.len(), 1);
}

// The message of an access that writes through a shared borrow, or through
// the shared reference of a caller, names the access: an exclusive borrow is
// not a write. The label names the shared borrow or the shared parameter.
#[test]
fn the_message_of_an_access_through_a_shared_borrow_names_the_access() {
    // `p: &T (1); r = &mut (*p).x (2)`.
    let mut f = Function::new("f");
    let p = reference_parameter(&mut f, "p", LocalKind::SharedRef);
    f.exclusive("r", Place::local(p).deref().field(0, "x"), 2);
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-ACCESS"]);
    let diagnostic = &analysis.diagnostics[0];
    assert_eq!(diagnostic.position, position(2));
    assert_eq!(
        diagnostic.message,
        "exclusive borrow of `(*p).x` through a shared reference"
    );
    assert_eq!(diagnostic.labels[0].position, position(1));
    assert_eq!(
        diagnostic.labels[0].text,
        "`p` is a shared reference of the caller"
    );

    // `own v = alloc (1); r = &v (2); m = &mut (*r).x (3); use(r) (4)`.
    let mut f = Function::new("f");
    let v = f.owner("v", 1);
    let r = f.shared("r", Place::local(v), 2);
    f.exclusive("m", Place::local(r).deref().field(0, "x"), 3);
    f.builder.read(Place::local(r), position(4));
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-ACCESS"]);
    let diagnostic = &analysis.diagnostics[0];
    assert_eq!(diagnostic.position, position(3));
    assert_eq!(
        diagnostic.message,
        "exclusive borrow of `(*r).x` through a shared borrow"
    );
    assert_eq!(diagnostic.labels[0].position, position(2));
    assert_eq!(diagnostic.labels[0].text, "shared borrow of `v` here");
    assert_eq!(diagnostic.labels[1].position, position(4));
    assert_eq!(diagnostic.labels[1].text, "the borrow later used here");
}

// AZ-0147 (TYPES-13), the remark 3 of the review VERIFY-22: a write through
// a shared reference parameter has its entry in the table of the conflicts
// of the callers, since an entry of `conflicts` names a loan and the
// reference of a caller is none. Red before: the diagnostic alone was
// published and `conflicts` was empty. Each entry is one diagnostic, as an
// entry of `conflicts` is; the parameter is the one the diagnostic names.
#[test]
fn a_write_through_a_shared_reference_parameter_has_its_entry_in_the_parameter_conflicts() {
    let entry = |parameter: LocalId, point: Point, line: usize, access: &str| ParameterConflict {
        parameter,
        point,
        position: position(line),
        kind: DiagnosticKind::Access,
        access: access.to_string(),
    };
    // The entries are the diagnostics of an access through a shared
    // reference of the caller, no more, no fewer.
    let check = |analysis: &Analysis, parameter: LocalId, name: &str| {
        let through: Vec<&Diagnostic> = analysis
            .diagnostics
            .iter()
            .filter(|diagnostic| diagnostic.message.ends_with("through a shared reference"))
            .collect();
        assert_eq!(through.len(), 1);
        assert_eq!(analysis.parameter_conflicts.len(), 1, "{analysis:#?}");
        let conflict = &analysis.parameter_conflicts[0];
        assert_eq!(conflict.position, through[0].position);
        assert_eq!(conflict.kind, through[0].kind);
        assert_eq!(conflict.parameter, parameter);
        assert_eq!(
            through[0].labels[0].text,
            format!("`{name}` is a shared reference of the caller")
        );
    };

    // (1) `p: &T (1); (*p).x = 1 (2)`: the write through the parameter.
    let mut f = Function::new("f");
    let p = reference_parameter(&mut f, "p", LocalKind::SharedRef);
    f.builder
        .write(Place::local(p).deref().field(0, "x"), position(2));
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-ACCESS"]);
    assert!(analysis.conflicts.is_empty(), "{:?}", analysis.conflicts);
    assert_eq!(
        analysis.parameter_conflicts,
        vec![entry(p, Point::new(BlockId(0), 0), 2, "write")]
    );
    check(&analysis, p, "p");

    // (2) Through a local that received the reference: `m = p (2); (*m).x = 1
    // (3)`. The entry names the parameter, not the local.
    let mut f = Function::new("f");
    let p = reference_parameter(&mut f, "p", LocalKind::SharedRef);
    let m = f.builder.local("m", LocalKind::SharedRef, position(2));
    f.builder
        .copy(Place::local(m), Place::local(p), position(2));
    f.builder
        .write(Place::local(m).deref().field(0, "x"), position(3));
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-ACCESS"]);
    assert!(analysis.conflicts.is_empty());
    assert_eq!(
        analysis.parameter_conflicts,
        vec![entry(p, Point::new(BlockId(0), 1), 3, "write")]
    );
    check(&analysis, p, "p");

    // (3) An exclusive borrow through the shared parameter is a write for
    // the rules: `p: &T (1); r = &mut (*p).x (2)`.
    let mut f = Function::new("f");
    let p = reference_parameter(&mut f, "p", LocalKind::SharedRef);
    f.exclusive("r", Place::local(p).deref().field(0, "x"), 2);
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-ACCESS"]);
    assert!(analysis.conflicts.is_empty());
    assert_eq!(
        analysis.parameter_conflicts,
        vec![entry(p, Point::new(BlockId(0), 0), 2, "exclusive borrow")]
    );
    check(&analysis, p, "p");

    // (4) Through a reborrow of this function: `r = &(*p).x (2); (*r).x = 1
    // (3); use(r) (4)`. The reference `r` holds is the loan of the reborrow:
    // the conflict names that loan, in `conflicts`, and the table of the
    // callers is empty.
    let mut f = Function::new("f");
    let p = reference_parameter(&mut f, "p", LocalKind::SharedRef);
    let r = f.shared("r", Place::local(p).deref().field(0, "x"), 2);
    f.builder
        .write(Place::local(r).deref().field(0, "x"), position(3));
    f.builder.read(Place::local(r), position(4));
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-ACCESS"]);
    assert_eq!(analysis.conflicts.len(), 1);
    assert_eq!(analysis.conflicts[0].loan, LoanId(0));
    assert!(analysis.parameter_conflicts.is_empty());

    // (5) A read through the shared parameter conflicts with nothing: `p: &T
    // (1); use((*p).x) (2)`.
    let mut f = Function::new("f");
    let p = reference_parameter(&mut f, "p", LocalKind::SharedRef);
    f.builder
        .read(Place::local(p).deref().field(0, "x"), position(2));
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted());
    assert!(analysis.conflicts.is_empty());
    assert!(analysis.parameter_conflicts.is_empty());

    // (6) A local that may hold the reference of either of two shared
    // parameters: `p: &T (1); q: &T (2); let m (3); if c (4) { m = p (5) }
    // else { m = q (6) }; (*m).x = 1 (7)`. One diagnostic, one entry: the
    // parameter the diagnostic names, the first of the two.
    let mut f = Function::new("f");
    let p = reference_parameter(&mut f, "p", LocalKind::SharedRef);
    let q = reference_parameter(&mut f, "q", LocalKind::SharedRef);
    let m = f.builder.local("m", LocalKind::SharedRef, position(3));
    let c = condition(&mut f, "c", 4);
    f.builder.if_else(
        c,
        position(5),
        |b| b.copy(Place::local(m), Place::local(p), position(6)),
        |b| b.copy(Place::local(m), Place::local(q), position(7)),
    );
    f.builder
        .write(Place::local(m).deref().field(0, "x"), position(8));
    let analysis = analyze(&f.finish());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-ACCESS"]);
    assert_eq!(analysis.parameter_holders, vec![vec![p, m], vec![q, m]]);
    assert!(analysis.conflicts.is_empty());
    assert_eq!(
        analysis.parameter_conflicts,
        vec![entry(p, Point::new(BlockId(3), 0), 8, "write")]
    );
    check(&analysis, p, "p");
}
