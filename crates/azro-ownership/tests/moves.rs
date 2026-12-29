//! Moves and definite initialization on the corpus of the proposal (section
//! 10) and of research document 01 (section 7.2).

use azro_ownership::*;

fn position(line: usize) -> Position {
    Position::new(line, 5)
}

fn owner(b: &mut BodyBuilder, name: &str, line: usize) -> LocalId {
    b.local(name, LocalKind::Owner, position(line))
}

fn copy(b: &mut BodyBuilder, name: &str, line: usize) -> LocalId {
    let id = b.local(name, LocalKind::Copy, position(line));
    b.init(Place::local(id), position(line));
    id
}

fn place(local: LocalId) -> Place {
    Place::local(local)
}

#[test]
fn proposal_case_1_move_is_safe() {
    let mut b = BodyBuilder::new("f", "test.az");
    let a = owner(&mut b, "a", 2);
    b.init(place(a), position(2));
    let b_id = owner(&mut b, "b", 3);
    b.move_(place(b_id), place(a), position(3));
    b.read(place(b_id), position(4));
    let body = b.finish(position(5));
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(analysis.moves.len(), 1);
    assert_eq!(analysis.moves[0].place, "a");
}

#[test]
fn proposal_case_2_use_after_move() {
    let mut b = BodyBuilder::new("f", "test.az");
    let a = owner(&mut b, "a", 2);
    b.init(place(a), position(2));
    let b_id = owner(&mut b, "b", 3);
    b.move_(place(b_id), place(a), position(3));
    b.read(place(a), position(4));
    let body = b.finish(position(5));
    let analysis = analyze(&body);
    assert_eq!(analysis.identifiers(), vec!["E-MEM-MOVED"]);
    let diagnostic = &analysis.diagnostics[0];
    assert_eq!(diagnostic.position, position(4));
    assert_eq!(diagnostic.message, "use of moved value `a`");
    assert_eq!(diagnostic.labels[0].position, position(3));
    assert_eq!(diagnostic.labels[0].text, "value moved here");
}

#[test]
fn research_01_second_move() {
    let mut b = BodyBuilder::new("f", "test.az");
    let a = owner(&mut b, "a", 2);
    b.init(place(a), position(2));
    let b_id = owner(&mut b, "b", 3);
    let c = owner(&mut b, "c", 4);
    b.move_(place(b_id), place(a), position(3));
    b.move_(place(c), place(a), position(4));
    let body = b.finish(position(5));
    let analysis = analyze(&body);
    assert_eq!(analysis.identifiers(), vec!["E-MEM-MOVE-TWICE"]);
    let diagnostic = &analysis.diagnostics[0];
    assert_eq!(diagnostic.position, position(4));
    assert_eq!(diagnostic.message, "second move of `a`");
    assert_eq!(diagnostic.labels[0].position, position(3));
}

#[test]
fn research_01_reinitialisation_after_a_move() {
    let mut b = BodyBuilder::new("f", "test.az");
    let a = owner(&mut b, "a", 2);
    b.init(place(a), position(2));
    let b_id = owner(&mut b, "b", 3);
    b.move_(place(b_id), place(a), position(3));
    b.init(place(a), position(4));
    b.read(place(a), position(5));
    let body = b.finish(position(6));
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
}

#[test]
fn research_01_partial_move_and_use_of_the_whole() {
    let mut b = BodyBuilder::new("f", "test.az");
    let rec = owner(&mut b, "rec", 2);
    b.init(place(rec), position(2));
    let x = owner(&mut b, "x", 3);
    b.move_(place(x), place(rec).field(0, "a"), position(3));
    b.read(place(rec).field(1, "b"), position(4));
    let body = b.finish(position(5));
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));

    let mut b = BodyBuilder::new("f", "test.az");
    let rec = owner(&mut b, "rec", 2);
    b.init(place(rec), position(2));
    let x = owner(&mut b, "x", 3);
    b.move_(place(x), place(rec).field(0, "a"), position(3));
    b.read(place(rec), position(4));
    let body = b.finish(position(5));
    let analysis = analyze(&body);
    assert_eq!(analysis.identifiers(), vec!["E-MEM-MOVED"]);
    let diagnostic = &analysis.diagnostics[0];
    assert_eq!(diagnostic.position, position(4));
    assert_eq!(
        diagnostic.message,
        "use of `rec` whose part `rec.a` was moved"
    );
    assert_eq!(diagnostic.labels[0].position, position(3));
}

#[test]
fn research_01_read_before_initialization() {
    let mut b = BodyBuilder::new("f", "test.az");
    let a = owner(&mut b, "a", 2);
    b.read(place(a), position(3));
    let body = b.finish(position(4));
    let analysis = analyze(&body);
    assert_eq!(analysis.identifiers(), vec!["E-MEM-UNINIT"]);
    assert_eq!(
        analysis.diagnostics[0].message,
        "`a` is not initialized on every path"
    );
    assert_eq!(analysis.diagnostics[0].position, position(3));
}

#[test]
fn proposal_case_6_not_initialized_on_every_path() {
    let mut b = BodyBuilder::new("f", "test.az");
    let c = copy(&mut b, "c", 1);
    let a = owner(&mut b, "a", 2);
    b.if_only(c, position(3), |b| {
        b.init(Place::local(a), position(4));
    });
    b.read(place(a).field(0, "x"), position(6));
    let body = b.finish(position(7));
    let analysis = analyze(&body);
    assert_eq!(analysis.identifiers(), vec!["E-MEM-UNINIT"]);
    let diagnostic = &analysis.diagnostics[0];
    assert_eq!(diagnostic.position, position(6));
    assert_eq!(diagnostic.message, "`a.x` is not initialized on every path");
    assert_eq!(diagnostic.labels[0].position, position(3));
    assert_eq!(
        diagnostic.labels[0].text,
        "path that skips the initialization"
    );
}

#[test]
fn initialization_on_both_paths_is_accepted() {
    let mut b = BodyBuilder::new("f", "test.az");
    let c = copy(&mut b, "c", 1);
    let a = owner(&mut b, "a", 2);
    b.if_else(
        c,
        position(3),
        |b| {
            b.init(Place::local(a), position(4));
        },
        |b| {
            b.init(Place::local(a), position(5));
        },
    );
    b.read(place(a), position(6));
    let body = b.finish(position(7));
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
}

#[test]
fn field_initialization_leaves_the_whole_uninitialized() {
    // An owner has no storage of its own for a part: a write into a part of
    // an owner that holds no block is refused at the write (the model of the
    // release at the last use reads it the same way).
    let mut b = BodyBuilder::new("f", "test.az");
    let rec = owner(&mut b, "rec", 2);
    b.init(place(rec).field(0, "a"), position(3));
    b.read(place(rec).field(0, "a"), position(4));
    let body = b.finish(position(5));
    let analysis = analyze(&body);
    assert_eq!(analysis.identifiers(), vec!["E-MEM-UNINIT"]);
    assert_eq!(analysis.diagnostics[0].position, position(3));
    assert_eq!(
        analysis.diagnostics[0].message,
        "write into `rec.a`: `rec` is not initialized on every path"
    );

    // A copied aggregate is built part by part: the parts are its storage.
    let mut b = BodyBuilder::new("f", "test.az");
    let rec = b.local("rec", LocalKind::Copy, position(2));
    b.init(place(rec).field(0, "a"), position(3));
    b.read(place(rec).field(0, "a"), position(4));
    let body = b.finish(position(5));
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));

    let mut b = BodyBuilder::new("f", "test.az");
    let rec = b.local("rec", LocalKind::Copy, position(2));
    b.init(place(rec).field(0, "a"), position(3));
    b.read(place(rec), position(4));
    let body = b.finish(position(5));
    let analysis = analyze(&body);
    assert_eq!(analysis.identifiers(), vec!["E-MEM-UNINIT"]);
    assert_eq!(
        analysis.diagnostics[0].message,
        "`rec` is not initialized on every path"
    );
}

#[test]
fn a_part_never_initialized_blocks_the_whole() {
    // The whole `rec` was never initialized as a whole, and an owner is
    // initialized as a whole or not at all: the first write into a part of
    // it is refused. (Before the rule, the body was refused at its read of
    // the whole alone.)
    let mut b = BodyBuilder::new("f", "test.az");
    let rec = owner(&mut b, "rec", 2);
    b.init(place(rec).field(0, "a"), position(3));
    b.init(place(rec).field(1, "b"), position(4));
    b.move_(
        place(rec).field(0, "a"),
        place(rec).field(1, "b"),
        position(5),
    );
    b.read(place(rec), position(6));
    let body = b.finish(position(7));
    let analysis = analyze(&body);
    assert_eq!(
        analysis.identifiers(),
        vec![
            "E-MEM-UNINIT",
            "E-MEM-UNINIT",
            "E-MEM-UNINIT",
            "E-MEM-UNINIT"
        ]
    );
    assert_eq!(analysis.diagnostics[0].position, position(3));
}

// A write into a part of an owner is a use of the block of the owner (rule
// D2 of decision D-AZ-0142-1): the owner must hold a value there. The three
// assignment forms were accepted before, and the tables then released a
// block that was never allocated, or released a block a second time.
#[test]
fn a_write_into_a_part_of_an_owner_never_initialized_is_refused() {
    // `let rec (2); rec.a = g() (3)`: the form `Init`.
    let mut b = BodyBuilder::new("f", "test.az");
    let rec = owner(&mut b, "rec", 2);
    b.init(place(rec).field(0, "a"), position(3));
    let body = b.finish(position(4));
    let analysis = analyze(&body);
    assert_eq!(analysis.identifiers(), vec!["E-MEM-UNINIT"]);
    let diagnostic = &analysis.diagnostics[0];
    assert_eq!(diagnostic.position, position(3));
    assert_eq!(diagnostic.place, "rec");
    assert_eq!(
        diagnostic.message,
        "write into `rec.a`: `rec` is not initialized on every path"
    );
    assert!(
        diagnostic.labels.is_empty(),
        "{}",
        analysis.render("test.az")
    );

    // `let rec (2); let c (3); rec.a = c (4)`: the form `Copy`.
    let mut b = BodyBuilder::new("f", "test.az");
    let rec = owner(&mut b, "rec", 2);
    let c = copy(&mut b, "c", 3);
    b.copy(place(rec).field(0, "a"), place(c), position(4));
    let body = b.finish(position(5));
    let analysis = analyze(&body);
    assert_eq!(analysis.identifiers(), vec!["E-MEM-UNINIT"]);
    assert_eq!(analysis.diagnostics[0].position, position(4));
    assert_eq!(
        analysis.diagnostics[0].message,
        "write into `rec.a`: `rec` is not initialized on every path"
    );

    // `let rec (2); own x = alloc (3); rec.a = move x (4)`: the form `Move`.
    let mut b = BodyBuilder::new("f", "test.az");
    let rec = owner(&mut b, "rec", 2);
    let x = owner(&mut b, "x", 3);
    b.init(place(x), position(3));
    b.move_(place(rec).field(0, "a"), place(x), position(4));
    let body = b.finish(position(5));
    let analysis = analyze(&body);
    assert_eq!(analysis.identifiers(), vec!["E-MEM-UNINIT"]);
    assert_eq!(analysis.diagnostics[0].position, position(4));

    // A whole assignment initializes the owner: accepted, as before.
    let mut b = BodyBuilder::new("f", "test.az");
    let rec = owner(&mut b, "rec", 2);
    b.init(place(rec), position(3));
    b.init(place(rec).field(0, "a"), position(4));
    let body = b.finish(position(5));
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
}

#[test]
fn a_write_into_a_part_of_an_owner_initialized_on_one_path_names_the_path() {
    // `let rec (2); if c { rec = alloc (4) }; rec.a = g() (6)`.
    let mut b = BodyBuilder::new("f", "test.az");
    let c = copy(&mut b, "c", 1);
    let rec = owner(&mut b, "rec", 2);
    b.if_only(c, position(3), |b| {
        b.init(place(rec), position(4));
    });
    b.init(place(rec).field(0, "a"), position(6));
    let body = b.finish(position(7));
    let analysis = analyze(&body);
    assert_eq!(analysis.identifiers(), vec!["E-MEM-UNINIT"]);
    let diagnostic = &analysis.diagnostics[0];
    assert_eq!(diagnostic.position, position(6));
    assert_eq!(diagnostic.labels[0].position, position(3));
    assert_eq!(
        diagnostic.labels[0].text,
        "path that skips the initialization"
    );
}

// The same rule after a release: `release(o); o.f = g()` moves nothing in
// the eyes of the move checker before, and the tables then released the
// block a second time after the write.
#[test]
fn a_write_into_a_part_of_a_released_owner_is_refused() {
    for (name, write) in [("init", 0usize), ("copy", 1), ("move", 2), ("write", 3)] {
        let mut b = BodyBuilder::new("f", "test.az");
        let o = owner(&mut b, "o", 2);
        b.init(place(o), position(2));
        let c = copy(&mut b, "c", 3);
        let x = owner(&mut b, "x", 3);
        b.init(place(x), position(3));
        b.release(place(o), position(4));
        let target = place(o).field(0, "f");
        match write {
            0 => b.init(target, position(5)),
            1 => b.copy(target, place(c), position(5)),
            2 => b.move_(target, place(x), position(5)),
            _ => b.write(target, position(5)),
        }
        let body = b.finish(position(6));
        let analysis = analyze(&body);
        assert_eq!(analysis.identifiers(), vec!["E-MEM-MOVED"], "{name}");
        let diagnostic = &analysis.diagnostics[0];
        assert_eq!(diagnostic.position, position(5), "{name}");
        assert_eq!(diagnostic.place, "o", "{name}");
        assert_eq!(
            diagnostic.message, "write into `o.f` uses moved value `o`",
            "{name}"
        );
        assert_eq!(diagnostic.labels[0].position, position(4), "{name}");
        assert_eq!(diagnostic.labels[0].text, "`o` released here", "{name}");
    }

    // A whole assignment after a release initializes the owner again.
    let mut b = BodyBuilder::new("f", "test.az");
    let o = owner(&mut b, "o", 2);
    b.init(place(o), position(2));
    b.release(place(o), position(3));
    b.init(place(o), position(4));
    b.init(place(o).field(0, "f"), position(5));
    let body = b.finish(position(6));
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
}

#[test]
fn release_then_use() {
    let mut b = BodyBuilder::new("f", "test.az");
    let a = owner(&mut b, "a", 2);
    b.init(place(a), position(2));
    b.release(place(a), position(3));
    b.read(place(a), position(4));
    b.release(place(a), position(5));
    let body = b.finish(position(6));
    let analysis = analyze(&body);
    assert_eq!(
        analysis.identifiers(),
        vec!["E-MEM-MOVED", "E-MEM-MOVE-TWICE"]
    );
    assert_eq!(analysis.diagnostics[0].message, "use of moved value `a`");
    assert_eq!(analysis.diagnostics[0].labels[0].text, "`a` released here");
    assert_eq!(analysis.diagnostics[1].message, "second release of `a`");
}

#[test]
fn copy_types_are_never_moved() {
    let mut b = BodyBuilder::new("f", "test.az");
    let n = copy(&mut b, "n", 2);
    b.init(place(n), position(2));
    let m = copy(&mut b, "m", 3);
    b.copy(place(m), place(n), position(3));
    b.read(place(n), position(4));
    b.read(place(m), position(5));
    let body = b.finish(position(6));
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert!(analysis.moves.is_empty());
}

#[test]
fn parameters_are_initialized_on_entry() {
    let mut b = BodyBuilder::new("f", "test.az");
    let p = b.parameter("p", LocalKind::Owner, position(1));
    b.read(place(p), position(2));
    let body = b.finish(position(3));
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
}

#[test]
fn proposal_case_9_return_of_an_owner_moves_it() {
    let mut b = BodyBuilder::new("make", "test.az");
    let a = owner(&mut b, "a", 2);
    b.init(place(a), position(2));
    b.return_(Operand::Place(place(a)), position(3));
    let body = b.finish(position(4));
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    // The owner moved into the result: nothing is released at the return.
    assert!(analysis.cleanup_of(ExitKind::Return).is_empty());
}

#[test]
fn a_local_declared_in_a_scope_is_uninitialized_in_the_next_iteration() {
    let mut b = BodyBuilder::new("f", "test.az");
    let c = copy(&mut b, "c", 1);
    b.loop_(position(2), |b| {
        let a = owner(b, "a", 3);
        b.read(Place::local(a), position(4));
        b.init(Place::local(a), position(5));
        b.read(Place::local(a), position(6));
    });
    let _ = c;
    let body = b.finish(position(7));
    let analysis = analyze(&body);
    assert_eq!(analysis.identifiers(), vec!["E-MEM-UNINIT"]);
    assert_eq!(analysis.diagnostics[0].position, position(4));
}

#[test]
fn unreachable_code_is_not_analysed() {
    let mut b = BodyBuilder::new("f", "test.az");
    let a = owner(&mut b, "a", 2);
    b.init(place(a), position(2));
    b.return_(Operand::None, position(3));
    b.read(place(a), position(4));
    let body = b.finish(position(5));
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
}

#[test]
fn diagnostics_render_in_the_form_of_the_proposal() {
    let mut b = BodyBuilder::new("f", "mem.az");
    let a = owner(&mut b, "a", 2);
    b.init(place(a), position(2));
    let b_id = owner(&mut b, "b", 3);
    b.move_(place(b_id), place(a), position(3));
    b.read(place(a), position(4));
    let body = b.finish(position(5));
    let analysis = analyze(&body);
    assert_eq!(
        analysis.render("mem.az"),
        "error E-MEM-MOVED at mem.az:4:5: use of moved value `a`\n  --> mem.az:3:5: value moved here"
    );
}
