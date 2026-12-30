//! The release of a pure-memory owner at its last use (decision D-AZ-0142-1;
//! `docs/architecture/EXPLICIT_RELEASE_AND_LOANS_REVISION.md`, revision 2):
//! the fixtures F1 to F7 and M1 to M8 with their twins, bound by the tests
//! T-S1-1 to T-S1-20, and the counterexamples X2, X3 and X4 of the review
//! VERIFY-19, bound by T-S1-21 to T-S1-23.
//!
//! Each fixture is a `BodyBuilder` program in the style of `tests/cleanup.rs`;
//! `owner` is a local of kind `Owner` whose release effect is `Free` unless
//! said, a handle owner (`rooted<T>`, a foreign handle, an `arena`) has the
//! effect `Exit` and keeps its release on each exit. The positions are lines.

use azro_ownership::*;
use std::collections::BTreeSet;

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
        let id = self.declared(name, line);
        self.builder.init(Place::local(id), position(line));
        id
    }

    /// `let v`: an owner of pure memory, uninitialized.
    fn declared(&mut self, name: &str, line: usize) -> LocalId {
        self.builder.local(name, LocalKind::Owner, position(line))
    }

    /// `let h = handle_owner(..)`: an owner of a handle, initialized.
    fn handle(&mut self, name: &str, line: usize) -> LocalId {
        let id = self.builder.handle_owner(name, position(line));
        self.builder.init(Place::local(id), position(line));
        id
    }

    /// A reference parameter: the caller's reference, initialized on entry.
    fn reference_parameter(&mut self, name: &str, line: usize) -> LocalId {
        self.builder
            .parameter(name, LocalKind::SharedRef, position(line))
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

    /// `let r`: a shared reference, uninitialized.
    fn shared_declared(&mut self, name: &str, line: usize) -> LocalId {
        self.builder
            .local(name, LocalKind::SharedRef, position(line))
    }

    fn use_(&mut self, place: Place, line: usize) {
        self.builder.read(place, position(line));
    }

    fn finish(self) -> Body {
        self.builder.finish(position(99))
    }
}

// ----- the fixtures -----

/// F1: `own v = alloc (2); let r = &v.x (3); use(r) (4); return (99)`.
fn f1() -> Body {
    let mut f = Fixture::new("f1");
    let v = f.owner("v", 2);
    let r = f.shared("r", Place::local(v).field(0, "x"), 3);
    f.use_(Place::local(r), 4);
    f.finish()
}

/// The twin of F1 with a second use: the site follows the last use.
fn f1_second_use() -> Body {
    let mut f = Fixture::new("f1_second_use");
    let v = f.owner("v", 2);
    let r = f.shared("r", Place::local(v).field(0, "x"), 3);
    f.use_(Place::local(r), 4);
    f.use_(Place::local(r), 5);
    f.finish()
}

/// The refused twin of F1: `let r = &v.x; return r` escapes.
fn f1_returned() -> Body {
    let mut f = Fixture::new("f1_returned");
    let v = f.owner("v", 2);
    let r = f.shared("r", Place::local(v).field(0, "x"), 3);
    f.builder
        .return_(Operand::Place(Place::local(r)), position(4));
    f.finish()
}

/// T-S1-2: a copy of the holder keeps the owner live.
fn holder_copied() -> Body {
    let mut f = Fixture::new("holder_copied");
    let v = f.owner("v", 2);
    let r = f.shared("r", Place::local(v).field(0, "x"), 3);
    let r2 = f.shared_declared("r2", 4);
    f.builder
        .copy(Place::local(r2), Place::local(r), position(4));
    f.use_(Place::local(r2), 5);
    f.finish()
}

/// F2: `own a = alloc (2); own b = alloc (3); use(a) (4); use(b) (5)`.
fn f2() -> Body {
    let mut f = Fixture::new("f2");
    let a = f.owner("a", 2);
    let b = f.owner("b", 3);
    f.use_(Place::local(a), 4);
    f.use_(Place::local(b), 5);
    f.finish()
}

/// The reversed text of F2: `use(b) (4); use(a) (5)`.
fn f2_reversed() -> Body {
    let mut f = Fixture::new("f2_reversed");
    let a = f.owner("a", 2);
    let b = f.owner("b", 3);
    f.use_(Place::local(b), 4);
    f.use_(Place::local(a), 5);
    f.finish()
}

/// F3: `let h = handle_owner("h") (2); own p = alloc (3); return (99)`.
fn f3() -> Body {
    let mut f = Fixture::new("f3");
    f.handle("h", 2);
    f.owner("p", 3);
    f.finish()
}

/// A handle owner on each of the four exits: `k` in the function, `h` in a
/// scope that a `fail` leaves and that a call that may fail precedes.
fn handle_four_exits() -> Body {
    let mut f = Fixture::new("handle_four_exits");
    let k = f.handle("k", 2);
    let c = f.condition("c", 3);
    f.builder.scoped(position(4), |b| {
        let h = b.handle_owner("h", position(5));
        b.init(Place::local(h), position(5));
        b.if_only(c, position(6), |b| {
            b.fail(position(7));
        });
    });
    f.builder.call("g", Vec::new(), true, position(10));
    let _ = k;
    f.finish()
}

/// F4: `own v = alloc (2); release(v) (3); return (99)`.
fn f4() -> Body {
    let mut f = Fixture::new("f4");
    let v = f.owner("v", 2);
    f.builder.release(Place::local(v), position(3));
    f.finish()
}

/// The refused twin of F4: `release(v) (3); use(v) (4)`.
fn f4_use_after_release() -> Body {
    let mut f = Fixture::new("f4_use_after_release");
    let v = f.owner("v", 2);
    f.builder.release(Place::local(v), position(3));
    f.use_(Place::local(v), 4);
    f.finish()
}

/// F5: `let c (2); let a (3); if c { a = alloc (5); use(a) (6) }; return (99)`.
fn f5() -> Body {
    let mut f = Fixture::new("f5");
    let c = f.condition("c", 2);
    let a = f.declared("a", 3);
    f.builder.if_only(c, position(4), |b| {
        b.init(Place::local(a), position(5));
        b.read(Place::local(a), position(6));
    });
    f.finish()
}

/// F6: `own a = alloc (2); let c (3); loop { use(a) (5); if c { break (7) } }`.
fn f6() -> Body {
    let mut f = Fixture::new("f6");
    let a = f.owner("a", 2);
    let c = f.condition("c", 3);
    f.builder.loop_(position(4), |b| {
        b.read(Place::local(a), position(5));
        b.if_only(c, position(6), |b| {
            b.break_(position(7));
        });
    });
    f.finish()
}

/// The loop variant of F6: the owner is used after the `break` too.
fn f6_used_after_the_loop() -> Body {
    let mut f = Fixture::new("f6_used_after_the_loop");
    let a = f.owner("a", 2);
    let c = f.condition("c", 3);
    f.builder.loop_(position(4), |b| {
        b.read(Place::local(a), position(5));
        b.if_only(c, position(6), |b| {
            b.break_(position(7));
        });
    });
    f.use_(Place::local(a), 9);
    f.finish()
}

/// F6b: `let c (2); loop { own a = alloc (4); use(a) (5); if c { break (7) } }`.
fn f6b() -> Body {
    let mut f = Fixture::new("f6b");
    let c = f.condition("c", 2);
    f.builder.loop_(position(3), |b| {
        let a = b.local("a", LocalKind::Owner, position(4));
        b.init(Place::local(a), position(4));
        b.read(Place::local(a), position(5));
        b.if_only(c, position(6), |b| {
            b.break_(position(7));
        });
    });
    f.finish()
}

/// The loop variant of F6b: the owner is live at the branch and dead in the
/// block of the `break`, which has no statement: released on that edge.
fn f6b_live_at_the_break() -> Body {
    let mut f = Fixture::new("f6b_live_at_the_break");
    let c = f.condition("c", 2);
    f.builder.loop_(position(3), |b| {
        let a = b.local("a", LocalKind::Owner, position(4));
        b.init(Place::local(a), position(4));
        b.if_only(c, position(5), |b| {
            b.break_(position(6));
        });
        b.read(Place::local(a), position(8));
    });
    f.finish()
}

/// An owner of the body of a loop that is never used: released right after
/// its allocation.
fn loop_owner_never_used() -> Body {
    let mut f = Fixture::new("loop_owner_never_used");
    let c = f.condition("c", 2);
    f.builder.loop_(position(3), |b| {
        let a = b.local("a", LocalKind::Owner, position(4));
        b.init(Place::local(a), position(4));
        b.if_only(c, position(5), |b| {
            b.break_(position(6));
        });
    });
    f.finish()
}

/// F7: `own a = alloc (2); g() that may fail (3); own b = alloc (4); return`.
fn f7() -> Body {
    let mut f = Fixture::new("f7");
    f.owner("a", 2);
    f.builder.call("g", Vec::new(), true, position(3));
    f.owner("b", 4);
    f.finish()
}

/// M1 (X1): `r` a reference parameter (1); `let o` (2); `let c` (3);
/// `if c { o = alloc (4); r = &o.x (5) }`; `use(r)` (7); `return` (99).
fn m1() -> Body {
    let mut f = Fixture::new("m1");
    let r = f.reference_parameter("r", 1);
    let o = f.declared("o", 2);
    let c = f.condition("c", 3);
    f.builder.if_only(c, position(4), |b| {
        b.init(Place::local(o), position(4));
        b.shared_borrow(r, Place::local(o).field(0, "x"), position(5));
    });
    f.use_(Place::local(r), 7);
    f.finish()
}

/// M1b: M1 followed by `o = alloc (9)`.
fn m1b() -> Body {
    let mut f = Fixture::new("m1b");
    let r = f.reference_parameter("r", 1);
    let o = f.declared("o", 2);
    let c = f.condition("c", 3);
    f.builder.if_only(c, position(4), |b| {
        b.init(Place::local(o), position(4));
        b.shared_borrow(r, Place::local(o).field(0, "x"), position(5));
    });
    f.use_(Place::local(r), 7);
    f.builder.init(Place::local(o), position(9));
    f.finish()
}

/// M1c: `r` a reference parameter (1); `let o` (2); `let d` (3);
/// `loop { if d { use(r) (6) }; o = alloc (8); r = &o.x (9); if d { break (11) } }`.
fn m1c() -> Body {
    let mut f = Fixture::new("m1c");
    let r = f.reference_parameter("r", 1);
    let o = f.declared("o", 2);
    let d = f.condition("d", 3);
    f.builder.loop_(position(4), |b| {
        b.if_only(d, position(5), |b| {
            b.read(Place::local(r), position(6));
        });
        b.init(Place::local(o), position(8));
        b.shared_borrow(r, Place::local(o).field(0, "x"), position(9));
        b.if_only(d, position(10), |b| {
            b.break_(position(11));
        });
    });
    f.finish()
}

/// M1c with its condition read again at each iteration, as the native
/// program of `azro-codegen/tests/last_use_release.rs` runs it:
/// `loop { d = next (6); if d { use(r) (8) }; o = alloc (10); r = &o.x (11);
/// if d { break (13) } }`. The tables of `o` are those of M1c.
fn m1c_loop() -> Body {
    let mut f = Fixture::new("m1c_loop");
    let r = f.reference_parameter("r", 1);
    let o = f.declared("o", 2);
    let d = f.builder.local("d", LocalKind::Copy, position(3));
    f.builder.loop_(position(5), |b| {
        b.init(Place::local(d), position(6));
        b.if_only(d, position(7), |b| {
            b.read(Place::local(r), position(8));
        });
        b.init(Place::local(o), position(10));
        b.shared_borrow(r, Place::local(o).field(0, "x"), position(11));
        b.if_only(d, position(12), |b| {
            b.break_(position(13));
        });
    });
    f.finish()
}

/// M2: `own v = alloc (2); m = &mut v (3); m2 = &mut *m (4); use(m2) (5)`.
fn m2() -> Body {
    let mut f = Fixture::new("m2");
    let v = f.owner("v", 2);
    let m = f.exclusive("m", Place::local(v), 3);
    let m2 = f.exclusive("m2", Place::local(m).deref(), 4);
    f.use_(Place::local(m2), 5);
    f.finish()
}

/// M3: `own v = alloc (2); let r = &v.x (3); g(r) (4)`, an `Argument::Ref(r)`.
fn m3_ref() -> Body {
    let mut f = Fixture::new("m3_ref");
    let v = f.owner("v", 2);
    let r = f.shared("r", Place::local(v).field(0, "x"), 3);
    f.builder
        .call("g", vec![Argument::Ref(r)], false, position(4));
    f.finish()
}

/// The other half of M3: `own v = alloc (2); g(&v) (3)`, an `Argument::shared(v)`.
fn m3_borrow() -> Body {
    let mut f = Fixture::new("m3_borrow");
    let v = f.owner("v", 2);
    f.builder.call(
        "g",
        vec![Argument::shared(Place::local(v))],
        false,
        position(3),
    );
    f.finish()
}

/// M4: `let rec (2); scoped (3) { own v = alloc (4); let r = &v.x (5);
/// rec.f = r (6) }; use(rec.f) (8); return (99)`.
fn m4() -> Body {
    let mut f = Fixture::new("m4");
    let rec = f.builder.local("rec", LocalKind::Copy, position(2));
    f.builder.init(Place::local(rec), position(2));
    f.builder.scoped(position(3), |b| {
        let v = b.local("v", LocalKind::Owner, position(4));
        b.init(Place::local(v), position(4));
        let r = b.local("r", LocalKind::SharedRef, position(5));
        b.shared_borrow(r, Place::local(v).field(0, "x"), position(5));
        b.copy(
            Place::local(rec).field(0, "f"),
            Place::local(r),
            position(6),
        );
    });
    f.use_(Place::local(rec).field(0, "f"), 8);
    f.finish()
}

/// The second form of M4: `rec.f = m`, a move of an exclusive reference.
fn m4_move() -> Body {
    let mut f = Fixture::new("m4_move");
    let rec = f.builder.local("rec", LocalKind::Copy, position(2));
    f.builder.init(Place::local(rec), position(2));
    f.builder.scoped(position(3), |b| {
        let v = b.local("v", LocalKind::Owner, position(4));
        b.init(Place::local(v), position(4));
        let m = b.local("m", LocalKind::ExclusiveRef, position(5));
        b.exclusive_borrow(m, Place::local(v), position(5));
        b.move_(
            Place::local(rec).field(0, "f"),
            Place::local(m),
            position(6),
        );
    });
    f.finish()
}

/// The third form of M4: `(*p).f = r`, a copy through a reference parameter.
fn m4_through_reference() -> Body {
    let mut f = Fixture::new("m4_through_reference");
    let p = f
        .builder
        .parameter("p", LocalKind::ExclusiveRef, position(1));
    f.builder.scoped(position(3), |b| {
        let v = b.local("v", LocalKind::Owner, position(4));
        b.init(Place::local(v), position(4));
        let r = b.local("r", LocalKind::SharedRef, position(5));
        b.shared_borrow(r, Place::local(v).field(0, "x"), position(5));
        b.copy(
            Place::local(p).deref().field(0, "f"),
            Place::local(r),
            position(6),
        );
    });
    f.finish()
}

/// M5: `own v = alloc (2); let c (3); let d (4); let r (5);
/// loop { r = &v.x (7); if c { continue (9) }; use(r) (11); if d { break (13) } }`.
fn m5() -> Body {
    let mut f = Fixture::new("m5");
    let v = f.owner("v", 2);
    let c = f.condition("c", 3);
    let d = f.condition("d", 4);
    let r = f.shared_declared("r", 5);
    f.builder.loop_(position(6), |b| {
        b.shared_borrow(r, Place::local(v).field(0, "x"), position(7));
        b.if_only(c, position(8), |b| {
            b.continue_(position(9));
        });
        b.read(Place::local(r), position(11));
        b.if_only(d, position(12), |b| {
            b.break_(position(13));
        });
    });
    f.finish()
}

/// The twin of M5 with the holder declared in the body.
fn m5_twin() -> Body {
    let mut f = Fixture::new("m5_twin");
    let v = f.owner("v", 2);
    let c = f.condition("c", 3);
    f.builder.loop_(position(4), |b| {
        let r = b.local("r", LocalKind::SharedRef, position(5));
        b.shared_borrow(r, Place::local(v).field(0, "x"), position(5));
        b.read(Place::local(r), position(6));
        b.if_only(c, position(7), |b| {
            b.break_(position(8));
        });
    });
    f.finish()
}

/// M6: `own a = alloc (2); let c (3); let d (4); if c { use(a) (6); return (7) };
/// use(a) (9); if d { fail (11) }; use(a) (13); return (99)`.
fn m6() -> Body {
    let mut f = Fixture::new("m6");
    let a = f.owner("a", 2);
    let c = f.condition("c", 3);
    let d = f.condition("d", 4);
    f.builder.if_only(c, position(5), |b| {
        b.read(Place::local(a), position(6));
        b.return_(Operand::None, position(7));
    });
    f.use_(Place::local(a), 9);
    f.builder.if_only(d, position(10), |b| {
        b.fail(position(11));
    });
    f.use_(Place::local(a), 13);
    f.finish()
}

/// The twin of M6 whose arm holds no use: the exit releases the owner.
fn m6_twin() -> Body {
    let mut f = Fixture::new("m6_twin");
    let a = f.owner("a", 2);
    let c = f.condition("c", 3);
    let d = f.condition("d", 4);
    f.builder.if_only(c, position(5), |b| {
        b.return_(Operand::None, position(6));
    });
    f.use_(Place::local(a), 8);
    f.builder.if_only(d, position(9), |b| {
        b.fail(position(10));
    });
    f.use_(Place::local(a), 12);
    f.finish()
}

/// M7: `own a = alloc (2); use(a) (3); a = alloc (5); return (99)`.
fn m7() -> Body {
    let mut f = Fixture::new("m7");
    let a = f.owner("a", 2);
    f.use_(Place::local(a), 3);
    f.builder.init(Place::local(a), position(5));
    f.finish()
}

/// The twin of M7 whose last use is a borrow that is never used after.
fn m7_twin_borrow() -> Body {
    let mut f = Fixture::new("m7_twin_borrow");
    let a = f.owner("a", 2);
    f.shared("r", Place::local(a).field(0, "x"), 3);
    f.builder.init(Place::local(a), position(5));
    f.finish()
}

/// The twin of M7 where the reference is used after the new initialization:
/// refused today and under S1 (`E-MEM-MOVED-LOAN`).
fn m7_twin_loan_live() -> Body {
    let mut f = Fixture::new("m7_twin_loan_live");
    let a = f.owner("a", 2);
    let r = f.shared("r", Place::local(a).field(0, "x"), 3);
    f.builder.init(Place::local(a), position(5));
    f.use_(Place::local(r), 7);
    f.finish()
}

/// The twin of M7 where the owner is used after its new initialization.
fn m7_twin_used_again() -> Body {
    let mut f = Fixture::new("m7_twin_used_again");
    let a = f.owner("a", 2);
    f.use_(Place::local(a), 3);
    f.builder.init(Place::local(a), position(5));
    f.use_(Place::local(a), 7);
    f.finish()
}

/// M8 (a): `own a = alloc (2); use(a) (3); g() that may fail (4); return (99)`.
fn m8_a() -> Body {
    let mut f = Fixture::new("m8_a");
    let a = f.owner("a", 2);
    f.use_(Place::local(a), 3);
    f.builder.call("g", Vec::new(), true, position(4));
    f.finish()
}

/// M8 (b): `own a = alloc (2); g() that may fail (3); use(a) (4); return (99)`.
fn m8_b() -> Body {
    let mut f = Fixture::new("m8_b");
    let a = f.owner("a", 2);
    f.builder.call("g", Vec::new(), true, position(3));
    f.use_(Place::local(a), 4);
    f.finish()
}

/// M8 (c): `own a = alloc (2); let r = &a.x (3); g(r) that may fail (4)`.
fn m8_c() -> Body {
    let mut f = Fixture::new("m8_c");
    let a = f.owner("a", 2);
    let r = f.shared("r", Place::local(a).field(0, "x"), 3);
    f.builder
        .call("g", vec![Argument::Ref(r)], true, position(4));
    f.finish()
}

/// M8 (c) with an owner initialized on one path: the ladder keeps the owner
/// under a flag and the site reads the same flag.
fn m8_conditional() -> Body {
    let mut f = Fixture::new("m8_conditional");
    let r = f.reference_parameter("r", 1);
    let a = f.declared("a", 2);
    let c = f.condition("c", 3);
    f.builder.if_only(c, position(4), |b| {
        b.init(Place::local(a), position(5));
        b.shared_borrow(r, Place::local(a).field(0, "x"), position(6));
    });
    f.builder
        .call("g", vec![Argument::Ref(r)], true, position(8));
    f.finish()
}

// ----- the counterexamples of the review VERIFY-19 (X2, X3, X4) -----

/// X2, the form `Init`: `own o = alloc (2); o.f = g() (3); return (99)`.
/// The write into a part of the owner is a use of the block (rule D2), not
/// the definition of the owner: the owner is released after the write.
fn x2_init() -> Body {
    let mut f = Fixture::new("x2_init");
    let o = f.owner("o", 2);
    f.builder.init(Place::local(o).field(0, "f"), position(3));
    f.finish()
}

/// X2, the form `Copy`: `own o = alloc (2); let c (3); o.f = c (4)`.
fn x2_copy() -> Body {
    let mut f = Fixture::new("x2_copy");
    let o = f.owner("o", 2);
    let c = f.condition("c", 3);
    f.builder
        .copy(Place::local(o).field(0, "f"), Place::local(c), position(4));
    f.finish()
}

/// X2, the form `Move`: `own o = alloc (2); let c (3); o.f = move c (4)`.
fn x2_move() -> Body {
    let mut f = Fixture::new("x2_move");
    let o = f.owner("o", 2);
    let c = f.condition("c", 3);
    f.builder
        .move_(Place::local(o).field(0, "f"), Place::local(c), position(4));
    f.finish()
}

/// The control of X2, the form `Write`: `own o = alloc (2); write(o.f) (3)`.
/// A write has no definition target, so the owner was always live at it.
fn x2_write() -> Body {
    let mut f = Fixture::new("x2_write");
    let o = f.owner("o", 2);
    f.builder.write(Place::local(o).field(0, "f"), position(3));
    f.finish()
}

/// X3: `own a = alloc (2); let c (3); if c { use(a) (6) }; return (99)`.
/// The site after the use is unconditional, and the return releases the
/// owner under its flag on the path that did not take the arm: the site
/// must clear the flag, or the path through the arm releases twice.
fn x3() -> Body {
    let mut f = Fixture::new("x3");
    let a = f.owner("a", 2);
    let c = f.condition("c", 3);
    f.builder.if_only(c, position(4), |b| {
        b.read(Place::local(a), position(6));
    });
    f.finish()
}

/// X4, an owner with two leaves at one site: `own rec = alloc (2);
/// rec.a = g() (3); rec.b = h() (4); use(rec.a) (5); return (99)`. The two
/// leaves form one release of the block.
fn x4() -> Body {
    let mut f = Fixture::new("x4");
    let rec = f.owner("rec", 2);
    f.builder.init(Place::local(rec).field(0, "a"), position(3));
    f.builder.init(Place::local(rec).field(1, "b"), position(4));
    f.use_(Place::local(rec).field(0, "a"), 5);
    f.finish()
}

/// X4 as the review wrote it, the owner never initialized as a whole:
/// `let rec (2); rec.a = g() (3); rec.b = h() (4); use(rec.a) (5)`. Refused
/// at its first write, which uses a block that was never allocated
/// (`x4_unallocated_is_refused_at_its_first_write`).
fn x4_unallocated() -> Body {
    let mut f = Fixture::new("x4_unallocated");
    let rec = f.declared("rec", 2);
    f.builder.init(Place::local(rec).field(0, "a"), position(3));
    f.builder.init(Place::local(rec).field(1, "b"), position(4));
    f.use_(Place::local(rec).field(0, "a"), 5);
    f.finish()
}

/// Two leaves at an exit: an owner of a handle borrowed in two fields, both
/// held at the return. The exit names the two leaves; they form one release
/// of the block.
fn two_leaves_at_an_exit() -> Body {
    let mut f = Fixture::new("two_leaves_at_an_exit");
    let rec = f.handle("rec", 2);
    f.shared("ra", Place::local(rec).field(0, "a"), 3);
    f.shared("rb", Place::local(rec).field(1, "b"), 4);
    f.finish()
}

// ----- the two latent gaps of AZ-0147: a leaf of an owner moved out or
// released by name -----

/// `let x = 0`: a copied local, initialized.
fn copied(f: &mut Fixture, name: &str, line: usize) -> LocalId {
    let id = f.builder.local(name, LocalKind::Copy, position(line));
    f.builder.init(Place::local(id), position(line));
    id
}

/// G1, the body of the card: `own rec = alloc (2); let x = 0 (3); x = move
/// rec.a (4); return (99)`. The owner is initialized as a whole and its only
/// named leaf moves out: no leaf of `rec` holds a value afterwards while its
/// block still exists. The value of a leaf of an owner of pure memory has no
/// release of its own, so `x` is a copied local.
fn g1_only_leaf_moved() -> Body {
    let mut f = Fixture::new("g1_only_leaf_moved");
    let rec = f.owner("rec", 2);
    let x = copied(&mut f, "x", 3);
    f.builder.move_(
        Place::local(x),
        Place::local(rec).field(0, "a"),
        position(4),
    );
    f.finish()
}

/// G1 with the other leaf named and used after the move: `own rec = alloc
/// (2); let x = 0 (3); x = move rec.a (4); use(rec.b) (5); return (99)`.
fn g1_other_leaf_used() -> Body {
    let mut f = Fixture::new("g1_other_leaf_used");
    let rec = f.owner("rec", 2);
    let x = copied(&mut f, "x", 3);
    f.builder.move_(
        Place::local(x),
        Place::local(rec).field(0, "a"),
        position(4),
    );
    f.use_(Place::local(rec).field(1, "b"), 5);
    f.finish()
}

/// G1 with both leaves moved out: `own rec = alloc (2); let x = 0 (3);
/// let y = 0 (4); x = move rec.a (5); y = move rec.b (6); return (99)`.
fn g1_both_leaves_moved() -> Body {
    let mut f = Fixture::new("g1_both_leaves_moved");
    let rec = f.owner("rec", 2);
    let x = copied(&mut f, "x", 3);
    let y = copied(&mut f, "y", 4);
    f.builder.move_(
        Place::local(x),
        Place::local(rec).field(0, "a"),
        position(5),
    );
    f.builder.move_(
        Place::local(y),
        Place::local(rec).field(1, "b"),
        position(6),
    );
    f.finish()
}

/// G1 with the owner initialized on one path: `let rec (2); let x = 0 (3);
/// if c (4) { rec = alloc (5); x = move rec.a (6) }; use(x) (8); return (99)`.
/// The block exists on one path only: the exit releases it under its flag.
fn g1_conditional() -> Body {
    let mut f = Fixture::new("g1_conditional");
    let rec = f.declared("rec", 2);
    let x = copied(&mut f, "x", 3);
    let c = f.condition("c", 4);
    f.builder.if_only(c, position(4), |b| {
        b.init(Place::local(rec), position(5));
        b.move_(
            Place::local(x),
            Place::local(rec).field(0, "a"),
            position(6),
        );
    });
    f.use_(Place::local(x), 8);
    f.finish()
}

/// G1 with an owner of a handle: `let h = handle (2); let x = 0 (3);
/// x = move h.a (4); return (99)`. An owner of a handle keeps its release on
/// the exits.
fn g1_handle() -> Body {
    let mut f = Fixture::new("g1_handle");
    let h = f.handle("h", 2);
    let x = copied(&mut f, "x", 3);
    f.builder
        .move_(Place::local(x), Place::local(h).field(0, "a"), position(4));
    f.finish()
}

/// The refused twin of G1: the whole is used after a part of it moved,
/// `use(rec) (5)`, as after any partial move (`own rec = alloc (2); let x = 0
/// (3); x = move rec.a (4); use(rec) (5)`).
fn g1_whole_used_after() -> Body {
    let mut f = Fixture::new("g1_whole_used_after");
    let rec = f.owner("rec", 2);
    let x = copied(&mut f, "x", 3);
    f.builder.move_(
        Place::local(x),
        Place::local(rec).field(0, "a"),
        position(4),
    );
    f.use_(Place::local(rec), 5);
    f.finish()
}

/// G2, the body of the review: `own rec = alloc (2); release(rec.a) (3);
/// use(rec.b) (4); return (99)`.
fn g2_release_a_leaf() -> Body {
    let mut f = Fixture::new("g2_release_a_leaf");
    let rec = f.owner("rec", 2);
    f.builder
        .release(Place::local(rec).field(0, "a"), position(3));
    f.use_(Place::local(rec).field(1, "b"), 4);
    f.finish()
}

/// G2 with the release alone: `own rec = alloc (2); release(rec.a) (3);
/// return (99)`.
fn g2_release_a_leaf_alone() -> Body {
    let mut f = Fixture::new("g2_release_a_leaf_alone");
    let rec = f.owner("rec", 2);
    f.builder
        .release(Place::local(rec).field(0, "a"), position(3));
    f.finish()
}

/// G2 with an owner of a handle: `let h = handle (2); release(h.a) (3);
/// return (99)`.
fn g2_release_a_leaf_of_a_handle() -> Body {
    let mut f = Fixture::new("g2_release_a_leaf_of_a_handle");
    let h = f.handle("h", 2);
    f.builder
        .release(Place::local(h).field(0, "a"), position(3));
    f.finish()
}

/// The control of G2: `release(rec)` releases the owner as a whole (F4).
fn g2_release_the_owner() -> Body {
    let mut f = Fixture::new("g2_release_the_owner");
    let rec = f.owner("rec", 2);
    f.builder.release(Place::local(rec), position(3));
    f.finish()
}

// ----- the three conditions of the review VERIFY-23 and its two open forms
// (TYPES-12) -----

/// `p: own T`: an owner parameter, initialized on entry.
fn owner_parameter(f: &mut Fixture, name: &str, line: usize) -> LocalId {
    f.builder.parameter(name, LocalKind::Owner, position(line))
}

/// L1, the counterexample of the review: `own rec = alloc (2); let x = 0 (3);
/// x = move rec.a (4); let c (5); if c (6) { rec.a = g() (7) } else { rec =
/// alloc (8) }; return (99)`. The `then` arm keeps `rec` live at the branch,
/// so no site follows the move of line 4. On the `else` path the whole
/// definition of line 8 overwrites the block allocated at line 2, whose only
/// named leaf holds no value: the assignment releases the block by naming the
/// owner itself.
fn l1_whole_definition_after_a_leaf_moved_out() -> Body {
    let mut f = Fixture::new("l1_whole_definition_after_a_leaf_moved_out");
    let rec = f.owner("rec", 2);
    let x = copied(&mut f, "x", 3);
    f.builder.move_(
        Place::local(x),
        Place::local(rec).field(0, "a"),
        position(4),
    );
    let c = f.condition("c", 5);
    f.builder.if_else(
        c,
        position(6),
        |b| b.init(Place::local(rec).field(0, "a"), position(7)),
        |b| b.init(Place::local(rec), position(8)),
    );
    f.finish()
}

/// P1: `p` an owner parameter (1); `let x = 0 (2); x = move p.a (3);
/// use(p.b) (4); return (99)`. The parameter holds a block on entry, every
/// leaf initialized: the site names the leaf that holds a value.
fn p1_owner_parameter() -> Body {
    let mut f = Fixture::new("p1_owner_parameter");
    let p = owner_parameter(&mut f, "p", 1);
    let x = copied(&mut f, "x", 2);
    f.builder
        .move_(Place::local(x), Place::local(p).field(0, "a"), position(3));
    f.use_(Place::local(p).field(1, "b"), 4);
    f.finish()
}

/// P2: `p` an owner parameter (1); `let x = 0 (2); x = move p.a (3);
/// return (99)`. The only named leaf moves out: the site names the owner.
fn p2_owner_parameter_whole_released() -> Body {
    let mut f = Fixture::new("p2_owner_parameter_whole_released");
    let p = owner_parameter(&mut f, "p", 1);
    let x = copied(&mut f, "x", 2);
    f.builder
        .move_(Place::local(x), Place::local(p).field(0, "a"), position(3));
    f.finish()
}

/// P3: `p` an owner parameter (1); `p = alloc (3); return (99)`. The whole
/// definition releases the block of the parameter; the new block has its
/// site right after its allocation.
fn p3_owner_parameter_redefined() -> Body {
    let mut f = Fixture::new("p3_owner_parameter_redefined");
    let p = owner_parameter(&mut f, "p", 1);
    f.builder.init(Place::local(p), position(3));
    f.finish()
}

/// P4, the first fixture of the family of F5 (VERIFY-25, F6): `p` an owner
/// parameter (1); `let c (2); if c (3) { use(p) (4) }; return (99)`. The
/// `then` arm uses the parameter for the last time: its site releases the
/// block after the use. On the `else` path nothing releases the block before
/// the return, where the parameter holds a value on that path alone: the
/// exit releases it under a drop flag. No statement of the body initializes
/// a parameter, so no definition sets that flag: it is set on entry alone
/// (AZ-0147, TYPES-13), or the exit releases nothing and the block leaks.
fn p4_owner_parameter_dead_on_one_arm() -> Body {
    let mut f = Fixture::new("p4_owner_parameter_dead_on_one_arm");
    let p = owner_parameter(&mut f, "p", 1);
    let c = f.condition("c", 2);
    f.builder.if_only(c, position(3), |b| {
        b.read(Place::local(p), position(4));
    });
    f.finish()
}

/// P5, the body of F5 (TYPES-12): `p` an owner parameter (1); `let c (2);
/// if c (3) { release(p) (4) }; return (99)`. The release of the `then` arm
/// takes the block away on that path alone; the exit releases it under a
/// drop flag on the other path.
fn p5_owner_parameter_released_on_one_arm() -> Body {
    let mut f = Fixture::new("p5_owner_parameter_released_on_one_arm");
    let p = owner_parameter(&mut f, "p", 1);
    let c = f.condition("c", 2);
    f.builder.if_only(c, position(3), |b| {
        b.release(Place::local(p), position(4));
    });
    f.finish()
}

/// P6, a parameter rebound in the body: `p` an owner parameter (1); `let c
/// (2); if c (3) { p = alloc (4) }; return (99)`. The assignment releases
/// the block of the parameter and the site that follows it releases the new
/// block, on the `then` path alone; the exit releases the block of the
/// parameter on the `else` path, under a drop flag.
fn p6_owner_parameter_rebound_on_one_arm() -> Body {
    let mut f = Fixture::new("p6_owner_parameter_rebound_on_one_arm");
    let p = owner_parameter(&mut f, "p", 1);
    let c = f.condition("c", 2);
    f.builder
        .if_only(c, position(3), |b| b.init(Place::local(p), position(4)));
    f.finish()
}

/// P7, a parameter released in both arms: `p` an owner parameter (1); `let
/// c (2); if c (3) { release(p) (4) } else { release(p) (5) }; return (99)`.
/// The parameter holds no value at the return on any path: the exit releases
/// nothing and no flag is needed.
fn p7_owner_parameter_released_in_both_arms() -> Body {
    let mut f = Fixture::new("p7_owner_parameter_released_in_both_arms");
    let p = owner_parameter(&mut f, "p", 1);
    let c = f.condition("c", 2);
    f.builder.if_else(
        c,
        position(3),
        |b| b.release(Place::local(p), position(4)),
        |b| b.release(Place::local(p), position(5)),
    );
    f.finish()
}

/// P8, a parameter released on every path, by two means: `p` an owner
/// parameter (1); `let c (2); if c (3) { release(p) (4) } else { use(p) (5)
/// }; return (99)`. The `then` arm releases the block; the `else` arm uses it
/// for the last time and its site releases it. The exit releases nothing.
fn p8_owner_parameter_released_on_every_path() -> Body {
    let mut f = Fixture::new("p8_owner_parameter_released_on_every_path");
    let p = owner_parameter(&mut f, "p", 1);
    let c = f.condition("c", 2);
    f.builder.if_else(
        c,
        position(3),
        |b| b.release(Place::local(p), position(4)),
        |b| b.read(Place::local(p), position(5)),
    );
    f.finish()
}

/// G3: `p: &T (1); release((*p).a) (2); return (99)`. The place is reached
/// through a reference: the function owns no block there.
fn g3_release_through_a_reference() -> Body {
    let mut f = Fixture::new("g3_release_through_a_reference");
    let p = f.reference_parameter("p", 1);
    f.builder
        .release(Place::local(p).deref().field(0, "a"), position(2));
    f.finish()
}

/// G3: `let x = 0 (2); release(x) (3); return (99)`. A copied local holds no
/// block.
fn g3_release_a_copied_local() -> Body {
    let mut f = Fixture::new("g3_release_a_copied_local");
    let x = copied(&mut f, "x", 2);
    f.builder.release(Place::local(x), position(3));
    f.finish()
}

/// G3 with the local used after the release: `let x = 0 (2); release(x) (3);
/// use(x) (4)`. The refusal names the release, not the use.
fn g3_release_a_copied_local_then_used() -> Body {
    let mut f = Fixture::new("g3_release_a_copied_local_then_used");
    let x = copied(&mut f, "x", 2);
    f.builder.release(Place::local(x), position(3));
    f.use_(Place::local(x), 4);
    f.finish()
}

/// G3: `own v = alloc (2); let r = &v (3); release(r) (4); return (99)`. A
/// reference local holds a reference, not a block.
fn g3_release_a_reference_local() -> Body {
    let mut f = Fixture::new("g3_release_a_reference_local");
    let v = f.owner("v", 2);
    let r = f.shared("r", Place::local(v), 3);
    f.builder.release(Place::local(r), position(4));
    f.finish()
}

/// X5: `own rec = alloc (2); let x = 0 (3); x = move rec.a (4); let c (5);
/// if c (6) { rec.a = g() (7) }; return (99)`. The site of the `then` arm
/// releases the block by the leaf `rec.a`; at the return the block may exist
/// on the `else` path alone, held by no leaf: the exit names the owner itself,
/// under its drop flag. The flag is set by the initialization of line 2 and
/// must be cleared by the site, or the exit releases the block twice on the
/// `then` path.
fn x5_site_of_a_leaf_then_the_owner_at_the_exit() -> Body {
    let mut f = Fixture::new("x5_site_of_a_leaf_then_the_owner_at_the_exit");
    let rec = f.owner("rec", 2);
    let x = copied(&mut f, "x", 3);
    f.builder.move_(
        Place::local(x),
        Place::local(rec).field(0, "a"),
        position(4),
    );
    let c = f.condition("c", 5);
    f.builder.if_only(c, position(6), |b| {
        b.init(Place::local(rec).field(0, "a"), position(7));
    });
    f.finish()
}

// ----- X6 (the review VERIFY-25): the ladder with two calls that may fail -----

/// X6, shape (i): `let k = handle (2); g() that may fail (3); let h = handle
/// (5); h() that may fail (6); return (99)`. The error block serves both
/// calls: `h` is held at the second alone and is released under its flag.
fn x6_handle_after_a_call() -> Body {
    let mut f = Fixture::new("x6_handle_after_a_call");
    f.handle("k", 2);
    f.builder.call("g", Vec::new(), true, position(3));
    f.handle("h", 5);
    f.builder.call("h", Vec::new(), true, position(6));
    f.finish()
}

/// X6, shape (ii): `own a = alloc (2); use(a) (3); g() that may fail (4);
/// a = alloc (6); h() that may fail (7); use(a) (8); return (99)`. The first
/// block is released at its last use before the second call: the ladder
/// releases `a` under the flag that site cleared.
fn x6_block_released_before_a_call() -> Body {
    let mut f = Fixture::new("x6_block_released_before_a_call");
    let a = f.owner("a", 2);
    f.use_(Place::local(a), 3);
    f.builder.call("g", Vec::new(), true, position(4));
    f.builder.init(Place::local(a), position(6));
    f.builder.call("h", Vec::new(), true, position(7));
    f.use_(Place::local(a), 8);
    f.finish()
}

/// X6, the third shape: two edges naming different paths of one owner, and
/// a third that names none. `own rec = alloc (2); let x = 0 (3); x = move
/// rec.a (4); g() that may fail (5); rec.a = g() (6); let y = 0 (7); y = move
/// rec.b (8); h() that may fail (9); use(rec.a) (10); k() that may fail (11);
/// return (99)`. The first edge names `rec.b`, the second `rec.a`; the block
/// is released at its last use before the third call.
fn x6_two_paths_of_one_owner() -> Body {
    let mut f = Fixture::new("x6_two_paths_of_one_owner");
    let rec = f.owner("rec", 2);
    let x = copied(&mut f, "x", 3);
    f.builder.move_(
        Place::local(x),
        Place::local(rec).field(0, "a"),
        position(4),
    );
    f.builder.call("g", Vec::new(), true, position(5));
    f.builder.init(Place::local(rec).field(0, "a"), position(6));
    let y = copied(&mut f, "y", 7);
    f.builder.move_(
        Place::local(y),
        Place::local(rec).field(1, "b"),
        position(8),
    );
    f.builder.call("h", Vec::new(), true, position(9));
    f.use_(Place::local(rec).field(0, "a"), 10);
    f.builder.call("k", Vec::new(), true, position(11));
    f.finish()
}

/// X6 with an owner parameter: `p: own T (1); g() that may fail (2);
/// release(p) (3); h() that may fail (4); return (99)`. The flag of the
/// ladder is set on entry, not by a definition, and the release of line 3
/// clears it.
fn x6_owner_parameter_released_between_two_calls() -> Body {
    let mut f = Fixture::new("x6_owner_parameter_released_between_two_calls");
    let p = owner_parameter(&mut f, "p", 1);
    f.builder.call("g", Vec::new(), true, position(2));
    f.builder.release(Place::local(p), position(3));
    f.builder.call("h", Vec::new(), true, position(4));
    f.finish()
}

// ----- O2 (the review VERIFY-35): a handle owner whose leaves all moved out
// on one arm of a branch -----

/// O2, the body of the review: `let h = handle (2); let x = 0 (3); let y = 0
/// (4); let c (5); if c (6) { x = move h.a (7); y = move h.b (8) }; g() that
/// may fail (9); return (99)`. After the branch a leaf of `h` holds a value
/// on one path alone, so each leaf is released under its flag; on the arm of
/// the moves every flag is clear while the block of `h` still exists. The
/// exits name `h` itself as well: its block exists on every path, and the
/// release is unconditional. A handle owner has no last-use site, so nothing
/// else releases the block on that arm.
fn o2_handle_leaves_moved_on_one_arm() -> Body {
    let mut f = Fixture::new("o2_handle_leaves_moved_on_one_arm");
    let h = f.handle("h", 2);
    let x = copied(&mut f, "x", 3);
    let y = copied(&mut f, "y", 4);
    let c = f.condition("c", 5);
    f.builder.if_only(c, position(6), |b| {
        b.move_(Place::local(x), Place::local(h).field(0, "a"), position(7));
        b.move_(Place::local(y), Place::local(h).field(1, "b"), position(8));
    });
    f.builder.call("g", Vec::new(), true, position(9));
    f.finish()
}

/// O2 with the owner initialized in the arm: `let h (2); let x = 0 (3); let y
/// = 0 (4); let c (5); if c (6) { h = handle (7); x = move h.a (8); y = move
/// h.b (9) }; g() that may fail (10); return (99)`. The block exists on the
/// arm alone: the exits release it under the flag of `h` itself, which its
/// initialization as a whole sets and the moves of its leaves do not clear.
fn o2_handle_initialized_in_the_arm() -> Body {
    let mut f = Fixture::new("o2_handle_initialized_in_the_arm");
    let h = f.builder.handle_owner("h", position(2));
    let x = copied(&mut f, "x", 3);
    let y = copied(&mut f, "y", 4);
    let c = f.condition("c", 5);
    f.builder.if_only(c, position(6), |b| {
        b.init(Place::local(h), position(7));
        b.move_(Place::local(x), Place::local(h).field(0, "a"), position(8));
        b.move_(Place::local(y), Place::local(h).field(1, "b"), position(9));
    });
    f.builder.call("g", Vec::new(), true, position(10));
    f.finish()
}

/// O2 at an assignment: `let h = handle (2); let x = 0 (3); let y = 0 (4);
/// let c (5); if c (6) { x = move h.a (7); y = move h.b (8) }; h = handle
/// (9); return (99)`. The whole definition of line 9 releases the old block
/// of `h`: by the owner itself too, since no leaf holds a value on every
/// path.
fn o2_handle_rebound_after_the_arm() -> Body {
    let mut f = Fixture::new("o2_handle_rebound_after_the_arm");
    let h = f.handle("h", 2);
    let x = copied(&mut f, "x", 3);
    let y = copied(&mut f, "y", 4);
    let c = f.condition("c", 5);
    f.builder.if_only(c, position(6), |b| {
        b.move_(Place::local(x), Place::local(h).field(0, "a"), position(7));
        b.move_(Place::local(y), Place::local(h).field(1, "b"), position(8));
    });
    f.builder.init(Place::local(h), position(9));
    f.finish()
}

/// The control of O2 with an owner of pure memory: `own rec = alloc (2); let
/// x = 0 (3); let y = 0 (4); let c (5); if c (6) { x = move rec.a (7); y =
/// move rec.b (8) }; return (99)`. The owner is dead after its last use on
/// the arm: a site releases its block there, and the exit releases it on the
/// other path under the flags of its leaves.
fn o2_pure_memory_owner() -> Body {
    let mut f = Fixture::new("o2_pure_memory_owner");
    let rec = f.owner("rec", 2);
    let x = copied(&mut f, "x", 3);
    let y = copied(&mut f, "y", 4);
    let c = f.condition("c", 5);
    f.builder.if_only(c, position(6), |b| {
        b.move_(
            Place::local(x),
            Place::local(rec).field(0, "a"),
            position(7),
        );
        b.move_(
            Place::local(y),
            Place::local(rec).field(1, "b"),
            position(8),
        );
    });
    f.finish()
}

/// O2 with an owner of pure memory and a second branch: `own rec = alloc
/// (2); let x = 0 (3); let y = 0 (4); let c (5); if c (6) { x = move rec.a
/// (7); y = move rec.b (8) }; if c (10) { rec.a = g() (11) }; return (99)`.
/// The second branch keeps `rec` live past its last move, so no site follows
/// the arm; on the path through that arm and the empty other arm the exit
/// found no leaf holding a value and released nothing. The owner itself is
/// named at the exit, under the flag of `rec` that its initialization sets
/// and the moves of its leaves do not clear.
fn o2_pure_memory_two_branches() -> Body {
    let mut f = Fixture::new("o2_pure_memory_two_branches");
    let rec = f.owner("rec", 2);
    let x = copied(&mut f, "x", 3);
    let y = copied(&mut f, "y", 4);
    let c = f.condition("c", 5);
    f.builder.if_only(c, position(6), |b| {
        b.move_(
            Place::local(x),
            Place::local(rec).field(0, "a"),
            position(7),
        );
        b.move_(
            Place::local(y),
            Place::local(rec).field(1, "b"),
            position(8),
        );
    });
    f.builder.if_only(c, position(10), |b| {
        b.init(Place::local(rec).field(0, "a"), position(11));
    });
    f.finish()
}

/// Every fixture of this file, by name.
fn fixtures() -> Vec<(&'static str, Body)> {
    vec![
        ("f1", f1()),
        ("f1_second_use", f1_second_use()),
        ("f1_returned", f1_returned()),
        ("holder_copied", holder_copied()),
        ("f2", f2()),
        ("f2_reversed", f2_reversed()),
        ("f3", f3()),
        ("handle_four_exits", handle_four_exits()),
        ("f4", f4()),
        ("f4_use_after_release", f4_use_after_release()),
        ("f5", f5()),
        ("f6", f6()),
        ("f6_used_after_the_loop", f6_used_after_the_loop()),
        ("f6b", f6b()),
        ("f6b_live_at_the_break", f6b_live_at_the_break()),
        ("loop_owner_never_used", loop_owner_never_used()),
        ("f7", f7()),
        ("m1", m1()),
        ("m1b", m1b()),
        ("m1c", m1c()),
        ("m1c_loop", m1c_loop()),
        ("m2", m2()),
        ("m3_ref", m3_ref()),
        ("m3_borrow", m3_borrow()),
        ("m4", m4()),
        ("m4_move", m4_move()),
        ("m4_through_reference", m4_through_reference()),
        ("m5", m5()),
        ("m5_twin", m5_twin()),
        ("m6", m6()),
        ("m6_twin", m6_twin()),
        ("m7", m7()),
        ("m7_twin_borrow", m7_twin_borrow()),
        ("m7_twin_loan_live", m7_twin_loan_live()),
        ("m7_twin_used_again", m7_twin_used_again()),
        ("m8_a", m8_a()),
        ("m8_b", m8_b()),
        ("m8_c", m8_c()),
        ("m8_conditional", m8_conditional()),
        ("x2_init", x2_init()),
        ("x2_copy", x2_copy()),
        ("x2_move", x2_move()),
        ("x2_write", x2_write()),
        ("x3", x3()),
        ("x4", x4()),
        ("two_leaves_at_an_exit", two_leaves_at_an_exit()),
        ("g1_only_leaf_moved", g1_only_leaf_moved()),
        ("g1_other_leaf_used", g1_other_leaf_used()),
        ("g1_both_leaves_moved", g1_both_leaves_moved()),
        ("g1_conditional", g1_conditional()),
        ("g1_handle", g1_handle()),
        ("g1_whole_used_after", g1_whole_used_after()),
        ("g2_release_a_leaf", g2_release_a_leaf()),
        ("g2_release_a_leaf_alone", g2_release_a_leaf_alone()),
        (
            "g2_release_a_leaf_of_a_handle",
            g2_release_a_leaf_of_a_handle(),
        ),
        ("g2_release_the_owner", g2_release_the_owner()),
        (
            "l1_whole_definition_after_a_leaf_moved_out",
            l1_whole_definition_after_a_leaf_moved_out(),
        ),
        ("p1_owner_parameter", p1_owner_parameter()),
        (
            "p2_owner_parameter_whole_released",
            p2_owner_parameter_whole_released(),
        ),
        (
            "p3_owner_parameter_redefined",
            p3_owner_parameter_redefined(),
        ),
        (
            "p4_owner_parameter_dead_on_one_arm",
            p4_owner_parameter_dead_on_one_arm(),
        ),
        (
            "p5_owner_parameter_released_on_one_arm",
            p5_owner_parameter_released_on_one_arm(),
        ),
        (
            "p6_owner_parameter_rebound_on_one_arm",
            p6_owner_parameter_rebound_on_one_arm(),
        ),
        (
            "p7_owner_parameter_released_in_both_arms",
            p7_owner_parameter_released_in_both_arms(),
        ),
        (
            "p8_owner_parameter_released_on_every_path",
            p8_owner_parameter_released_on_every_path(),
        ),
        (
            "g3_release_through_a_reference",
            g3_release_through_a_reference(),
        ),
        ("g3_release_a_copied_local", g3_release_a_copied_local()),
        (
            "g3_release_a_copied_local_then_used",
            g3_release_a_copied_local_then_used(),
        ),
        (
            "g3_release_a_reference_local",
            g3_release_a_reference_local(),
        ),
        (
            "x5_site_of_a_leaf_then_the_owner_at_the_exit",
            x5_site_of_a_leaf_then_the_owner_at_the_exit(),
        ),
        ("x6_handle_after_a_call", x6_handle_after_a_call()),
        (
            "x6_block_released_before_a_call",
            x6_block_released_before_a_call(),
        ),
        ("x6_two_paths_of_one_owner", x6_two_paths_of_one_owner()),
        (
            "x6_owner_parameter_released_between_two_calls",
            x6_owner_parameter_released_between_two_calls(),
        ),
        (
            "o2_handle_leaves_moved_on_one_arm",
            o2_handle_leaves_moved_on_one_arm(),
        ),
        (
            "o2_handle_initialized_in_the_arm",
            o2_handle_initialized_in_the_arm(),
        ),
        (
            "o2_handle_rebound_after_the_arm",
            o2_handle_rebound_after_the_arm(),
        ),
        ("o2_pure_memory_owner", o2_pure_memory_owner()),
        ("o2_pure_memory_two_branches", o2_pure_memory_two_branches()),
    ]
}

// ----- the tables, as the tests read them -----

type Site = (String, Point, usize, ReleaseMode);

/// The last-use release sites: the leaf released, the point of the site and
/// the line of the statement after which it runs, with its mode.
fn sites(analysis: &Analysis) -> Vec<Site> {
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

/// The cleanup of the exits: the kind of exit, its line and its actions.
type ExitTable = Vec<(ExitKind, usize, Vec<(String, ReleaseMode)>)>;

fn exits(analysis: &Analysis) -> ExitTable {
    analysis
        .cleanup
        .iter()
        .map(|cleanup| {
            (
                cleanup.exit,
                cleanup.position.line,
                cleanup
                    .actions
                    .iter()
                    .map(|action| (action.place.clone(), action.mode))
                    .collect(),
            )
        })
        .collect()
}

/// The drop flags: the leaf, the lines where the flag is set and the lines
/// where it is cleared.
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

/// The assignments that release the old value of their target: the leaf, the
/// line and the mode.
fn implicit(analysis: &Analysis) -> Vec<(String, usize, ReleaseMode)> {
    analysis
        .implicit_releases
        .iter()
        .map(|release| (release.place.clone(), release.position.line, release.mode))
        .collect()
}

/// The drop flags set on entry to the function: their index.
fn on_entry(analysis: &Analysis) -> Vec<usize> {
    analysis.flags_on_entry.clone()
}

/// Prints the tables of a body, for the record of today and the probes.
fn tables(name: &str, body: &Body) -> String {
    let analysis = analyze(body);
    format!(
        "{name}: {:?}\n  sites: {:?}\n  exits: {:?}\n  flags: {:?}\n  on entry: {:?}\n  implicit: {:?}\n",
        analysis.identifiers(),
        sites(&analysis),
        exits(&analysis),
        flags(&analysis),
        on_entry(&analysis),
        implicit(&analysis)
    )
}

/// The state of initialization at the entry of the statement of `line`.
fn state_at_line<'a>(
    analysis: &'a Analysis,
    body: &Body,
    line: usize,
) -> Option<&'a azro_ownership::moves::InitState> {
    analysis.init_states.iter().find(|state| {
        let block = &body.blocks[state.point.block.0];
        block
            .statements
            .get(state.point.index)
            .is_some_and(|s| s.position.line == line)
    })
}

fn pt(block: usize, index: usize) -> Point {
    Point::new(BlockId(block), index)
}

fn always(place: &str) -> (String, ReleaseMode) {
    (place.to_string(), ReleaseMode::Always)
}

fn flagged(place: &str, flag: usize) -> (String, ReleaseMode) {
    (place.to_string(), ReleaseMode::IfFlag(flag))
}

#[test]
fn probe_the_tables_of_every_fixture() {
    // Run with `--nocapture` to read the tables of every fixture.
    for (name, body) in fixtures() {
        print!("{}", tables(name, &body));
    }
}

// T-S1-1 (F1): the counterexample of the first reading.
#[test]
fn t_s1_01_the_owner_is_released_after_the_last_use_of_its_reference() {
    let analysis = analyze(&f1());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    // `v` is live through `r` at line 4 and dead at the entry of the
    // terminator: one site after line 4, never between the borrow and the use.
    assert_eq!(
        sites(&analysis),
        vec![("v.x".to_string(), pt(0, 3), 4, ReleaseMode::Always)]
    );
    assert_eq!(exits(&analysis), vec![]);
    assert!(analysis.drop_flags.is_empty());
    assert!(analysis.implicit_releases.is_empty());

    // The twin with a second use: the site follows the last use.
    let analysis = analyze(&f1_second_use());
    assert!(analysis.is_accepted());
    assert_eq!(
        sites(&analysis),
        vec![("v.x".to_string(), pt(0, 4), 5, ReleaseMode::Always)]
    );
    assert_eq!(exits(&analysis), vec![]);

    // The twin that must stay refused: `let r = &v.x; return r`.
    let analysis = analyze(&f1_returned());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-ESCAPE"]);
    let diagnostic = &analysis.diagnostics[0];
    assert_eq!(diagnostic.position, position(4));
    assert_eq!(diagnostic.message, "borrow of `v.x` escapes its owner");
    let texts: Vec<&str> = diagnostic.labels.iter().map(|l| l.text.as_str()).collect();
    assert!(texts.contains(&"shared borrow of `v.x` here"));
    assert!(sites(&analysis).is_empty());
    assert_eq!(
        exits(&analysis),
        vec![(ExitKind::Return, 4, vec![always("v.x")])]
    );
}

// T-S1-2 (R1): a copy of the holder is a holder.
#[test]
fn t_s1_02_a_copy_of_the_holder_keeps_the_owner_live() {
    let analysis = analyze(&holder_copied());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(
        sites(&analysis),
        vec![("v.x".to_string(), pt(0, 4), 5, ReleaseMode::Always)]
    );
    assert_eq!(exits(&analysis), vec![]);
}

// T-S1-3 (F2): two owners in the order of their last uses.
#[test]
fn t_s1_03_two_owners_are_released_in_the_order_of_their_last_uses() {
    let analysis = analyze(&f2());
    assert!(analysis.is_accepted());
    assert_eq!(
        sites(&analysis),
        vec![
            ("a".to_string(), pt(0, 3), 4, ReleaseMode::Always),
            ("b".to_string(), pt(0, 4), 5, ReleaseMode::Always),
        ]
    );
    assert_eq!(exits(&analysis), vec![]);
    assert!(analysis.drop_flags.is_empty());

    // The reversed text gives the other order.
    let analysis = analyze(&f2_reversed());
    assert_eq!(
        sites(&analysis),
        vec![
            ("b".to_string(), pt(0, 3), 4, ReleaseMode::Always),
            ("a".to_string(), pt(0, 4), 5, ReleaseMode::Always),
        ]
    );
    assert_eq!(exits(&analysis), vec![]);
}

// T-S1-4 (F3): a handle owner keeps its release on each exit; a pure owner
// has its site.
#[test]
fn t_s1_04_a_handle_owner_keeps_its_exits_and_a_pure_owner_has_its_site() {
    let analysis = analyze(&f3());
    assert!(analysis.is_accepted());
    assert_eq!(
        sites(&analysis),
        vec![("p".to_string(), pt(0, 2), 3, ReleaseMode::Always)]
    );
    assert_eq!(
        exits(&analysis),
        vec![(ExitKind::Return, 99, vec![always("h")])]
    );
    assert!(analysis.drop_flags.is_empty());

    let analysis = analyze(&handle_four_exits());
    assert!(analysis.is_accepted());
    assert!(sites(&analysis).is_empty(), "a handle owner has no site");
    assert_eq!(
        exits(&analysis),
        vec![
            (ExitKind::ScopeExit, 4, vec![always("h")]),
            (ExitKind::ReturnError, 7, vec![always("h"), always("k")]),
            (ExitKind::ErrorBlock, 10, vec![always("k")]),
            (ExitKind::Return, 99, vec![always("k")]),
        ]
    );
    assert!(analysis.drop_flags.is_empty());
}

// T-S1-5 (F4): an explicit release, where the rule does not apply.
#[test]
fn t_s1_05_an_explicit_release_has_no_site() {
    let analysis = analyze(&f4());
    assert!(analysis.is_accepted());
    assert!(sites(&analysis).is_empty());
    assert_eq!(exits(&analysis), vec![]);

    // The twin `release(v); use(v)`.
    let analysis = analyze(&f4_use_after_release());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-MOVED"]);
    let diagnostic = &analysis.diagnostics[0];
    assert_eq!(diagnostic.position, position(4));
    assert_eq!(diagnostic.message, "use of moved value `v`");
    assert_eq!(diagnostic.labels[0].text, "`v` released here");
    assert!(sites(&analysis).is_empty());
}

// T-S1-6 (F5): the drop flag that disappears.
#[test]
fn t_s1_06_an_owner_whose_last_use_is_on_its_initialization_path_needs_no_flag() {
    let analysis = analyze(&f5());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(
        sites(&analysis),
        vec![("a".to_string(), pt(1, 2), 6, ReleaseMode::Always)]
    );
    assert_eq!(exits(&analysis), vec![]);
    assert!(analysis.drop_flags.is_empty(), "no flag");

    // The same text without the use: the owner is released right after its
    // allocation, unconditionally, and the flag disappears too (the rule D5
    // and its third deduction; the test T-S1-6 of the design said otherwise).
    let mut f = Fixture::new("f5_no_use");
    let c = f.condition("c", 2);
    let a = f.declared("a", 3);
    f.builder.if_only(c, position(4), |b| {
        b.init(Place::local(a), position(5));
    });
    let analysis = analyze(&f.finish());
    assert!(analysis.is_accepted());
    assert_eq!(
        sites(&analysis),
        vec![("a".to_string(), pt(1, 1), 5, ReleaseMode::Always)]
    );
    assert_eq!(exits(&analysis), vec![]);
    assert!(analysis.drop_flags.is_empty());

    // A flag stays where the initialization differs by path at a release
    // point that is not a site: the ladder of a failing call reads it, and
    // the site reads the same flag.
    let analysis = analyze(&m8_conditional());
    assert!(analysis.is_accepted());
    assert_eq!(
        flags(&analysis),
        vec![("a.x".to_string(), vec![5], vec![8])]
    );
}

// T-S1-7 (F6 and F6b): the loop.
#[test]
fn t_s1_07_the_owner_of_a_loop_body_is_released_at_its_last_use() {
    // Declared outside the loop: live across the back edge, released at the
    // return as today, by no scope exit.
    let analysis = analyze(&f6());
    assert!(analysis.is_accepted());
    assert!(sites(&analysis).is_empty());
    assert_eq!(
        exits(&analysis),
        vec![(ExitKind::Return, 99, vec![always("a")])]
    );

    // Declared in the body: one site after the last use; the two scope exits
    // release nothing.
    let analysis = analyze(&f6b());
    assert!(analysis.is_accepted());
    assert_eq!(
        sites(&analysis),
        vec![("a".to_string(), pt(2, 2), 5, ReleaseMode::Always)]
    );
    assert_eq!(exits(&analysis), vec![]);

    // Never used in the body: the site follows the allocation.
    let analysis = analyze(&loop_owner_never_used());
    assert!(analysis.is_accepted());
    assert_eq!(
        sites(&analysis),
        vec![("a".to_string(), pt(2, 1), 4, ReleaseMode::Always)]
    );
    assert_eq!(exits(&analysis), vec![]);

    // Live at the branch and dead in the block of the `break`: released by
    // the scope exit of the `break`, since no statement lies in between.
    let analysis = analyze(&f6b_live_at_the_break());
    assert!(analysis.is_accepted());
    assert_eq!(
        sites(&analysis),
        vec![("a".to_string(), pt(5, 1), 8, ReleaseMode::Always)]
    );
    assert_eq!(
        exits(&analysis),
        vec![(ExitKind::ScopeExit, 6, vec![always("a")])]
    );

    // Used after the loop: released after that use.
    let analysis = analyze(&f6_used_after_the_loop());
    assert!(analysis.is_accepted());
    assert_eq!(
        sites(&analysis),
        vec![("a".to_string(), pt(6, 1), 9, ReleaseMode::Always)]
    );
    assert_eq!(exits(&analysis), vec![]);
}

// T-S1-8 (F7): an owner dead before a failing call is freed before it.
#[test]
fn t_s1_08_the_ladder_of_an_owner_dead_before_the_call_is_empty() {
    let analysis = analyze(&f7());
    assert!(analysis.is_accepted());
    assert_eq!(
        sites(&analysis),
        vec![
            ("a".to_string(), pt(0, 1), 2, ReleaseMode::Always),
            ("b".to_string(), pt(0, 3), 4, ReleaseMode::Always),
        ]
    );
    assert_eq!(
        exits(&analysis),
        vec![],
        "the ladder and the return release nothing"
    );
}

// T-S1-9 (R6): the walk of the sites reports nothing on an accepted body,
// and the escapes of today stay.
#[test]
fn t_s1_09_the_walk_of_the_sites_reports_no_escape() {
    let mut with_sites_and_loans = 0;
    for (name, body) in fixtures() {
        let analysis = analyze(&body);
        if !analysis.is_accepted() {
            continue;
        }
        if !analysis.last_use_releases.is_empty() && !analysis.loans.is_empty() {
            with_sites_and_loans += 1;
        }
        assert!(
            analysis
                .diagnostics
                .iter()
                .all(|diagnostic| diagnostic.kind != DiagnosticKind::Escape),
            "{name}"
        );
    }
    assert!(
        with_sites_and_loans >= 6,
        "the corpus covers bodies with sites and loans: {with_sites_and_loans}"
    );
    // `research_02_d2_a_borrow_stored_in_an_outer_place_escapes_at_the_scope_exit`
    // keeps its `E-MEM-ESCAPE` in `tests/borrows.rs`; here the returned
    // reference of F1 keeps its own (T-S1-1).
}

// T-S1-10 and T-S1-20: the verdicts of the corpus.
#[test]
fn t_s1_10_the_verdicts_of_the_fixtures() {
    let refused: &[(&str, &[&str])] = &[
        ("f1_returned", &["E-MEM-ESCAPE"]),
        ("f4_use_after_release", &["E-MEM-MOVED"]),
        ("m4", &["E-MEM-ESCAPE"]),
        ("m4_move", &["E-MEM-ESCAPE"]),
        ("m4_through_reference", &["E-MEM-ESCAPE"]),
        ("m7_twin_loan_live", &["E-MEM-ACCESS", "E-MEM-MOVED-LOAN"]),
        ("g1_whole_used_after", &["E-MEM-MOVED"]),
        ("g2_release_a_leaf", &["E-MEM-ACCESS"]),
        ("g2_release_a_leaf_alone", &["E-MEM-ACCESS"]),
        ("g2_release_a_leaf_of_a_handle", &["E-MEM-ACCESS"]),
        ("g3_release_through_a_reference", &["E-MEM-ACCESS"]),
        ("g3_release_a_copied_local", &["E-MEM-ACCESS"]),
        ("g3_release_a_copied_local_then_used", &["E-MEM-ACCESS"]),
        ("g3_release_a_reference_local", &["E-MEM-ACCESS"]),
    ];
    for (name, body) in fixtures() {
        let analysis = analyze(&body);
        let expected: Vec<&str> = refused
            .iter()
            .find(|(refused, _)| *refused == name)
            .map_or(Vec::new(), |(_, ids)| ids.to_vec());
        assert_eq!(analysis.identifiers(), expected, "{name}");
    }
    // The three forms of M4 are the only bodies of this corpus whose verdict
    // differs from today's: refused for the rule L1, at the store.
    for (name, body, kind, place) in [
        ("m4", m4(), "shared", "v.x"),
        ("m4_move", m4_move(), "exclusive", "v"),
        (
            "m4_through_reference",
            m4_through_reference(),
            "shared",
            "v.x",
        ),
    ] {
        let analysis = analyze(&body);
        let diagnostic = &analysis.diagnostics[0];
        assert_eq!(diagnostic.position, position(6), "{name}");
        assert_eq!(
            diagnostic.message,
            format!("borrow of `{place}` escapes its owner"),
            "{name}"
        );
        assert_eq!(diagnostic.labels[0].position, position(5), "{name}");
        assert_eq!(
            diagnostic.labels[0].text,
            format!("{kind} borrow of `{place}` here"),
            "{name}"
        );
        assert!(
            diagnostic.labels[1].text.contains("plain local alone"),
            "{name}"
        );
    }
}

// T-S1-12 (M1, M1b, M1c): the mode of a site.
#[test]
fn t_s1_12_the_mode_of_a_site_is_read_from_the_initialization_tables() {
    // M1: released exactly once on each path where the owner was allocated,
    // never where it was not.
    let analysis = analyze(&m1());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(
        sites(&analysis),
        vec![("o.x".to_string(), pt(3, 1), 7, ReleaseMode::IfFlag(0))]
    );
    assert_eq!(exits(&analysis), vec![]);
    assert_eq!(
        flags(&analysis),
        vec![("o.x".to_string(), vec![4], vec![7])]
    );

    // M1b: the same, then a new allocation. The site releases the first
    // value under the flag, the assignment releases nothing, and the second
    // value has its own site (the third deduction of the design: an owner
    // never used is released right after its allocation).
    let body = m1b();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted());
    assert_eq!(
        sites(&analysis),
        vec![
            ("o.x".to_string(), pt(3, 1), 7, ReleaseMode::IfFlag(0)),
            ("o.x".to_string(), pt(3, 2), 9, ReleaseMode::Always),
        ]
    );
    assert_eq!(exits(&analysis), vec![]);
    assert_eq!(
        flags(&analysis),
        vec![("o.x".to_string(), vec![4, 9], vec![7, 9])]
    );
    assert!(implicit(&analysis).is_empty(), "no implicit release at 9");
    let state = state_at_line(&analysis, &body, 9).expect("the entry of line 9");
    assert!(
        state.moved.contains(&"o.x".to_string()),
        "released at the entry of 9: {:?}",
        state
    );

    // M1c: the loop form. On the first iteration the flag is clear; from the
    // second the previous allocation is released after the use of `r` when
    // the arm runs, and by the assignment at 8 otherwise, under one flag.
    let analysis = analyze(&m1c());
    assert!(analysis.is_accepted());
    assert_eq!(
        sites(&analysis),
        vec![("o.x".to_string(), pt(3, 1), 6, ReleaseMode::IfFlag(0))]
    );
    assert_eq!(
        exits(&analysis),
        vec![(ExitKind::Return, 99, vec![always("o.x")])]
    );
    // The return releases `o.x`, which clears the flag of the path.
    assert_eq!(
        flags(&analysis),
        vec![("o.x".to_string(), vec![8], vec![6, 99])]
    );
    assert_eq!(
        implicit(&analysis),
        vec![("o.x".to_string(), 8, ReleaseMode::IfFlag(0))]
    );
}

// T-S1-13 (M2): a chain of reborrows.
#[test]
fn t_s1_13_a_chain_of_reborrows_keeps_the_owner_live_to_the_last_use() {
    let analysis = analyze(&m2());
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(
        sites(&analysis),
        vec![("v".to_string(), pt(0, 4), 5, ReleaseMode::Always)]
    );
    assert_eq!(exits(&analysis), vec![]);
}

// T-S1-14 (M3): a reference passed to a call.
#[test]
fn t_s1_14_a_reference_passed_to_a_call_keeps_the_owner_live_to_the_call() {
    let analysis = analyze(&m3_ref());
    assert!(analysis.is_accepted());
    assert_eq!(
        sites(&analysis),
        vec![("v.x".to_string(), pt(0, 3), 4, ReleaseMode::Always)]
    );
    assert_eq!(exits(&analysis), vec![]);

    let analysis = analyze(&m3_borrow());
    assert!(analysis.is_accepted());
    assert_eq!(
        sites(&analysis),
        vec![("v".to_string(), pt(0, 2), 3, ReleaseMode::Always)]
    );
    assert_eq!(exits(&analysis), vec![]);
}

// T-S1-16 (M5): a loan across a `continue`.
#[test]
fn t_s1_16_a_loan_across_a_continue_keeps_the_owner_to_the_return() {
    for body in [m5(), m5_twin()] {
        let analysis = analyze(&body);
        assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
        assert!(sites(&analysis).is_empty());
        assert_eq!(
            exits(&analysis),
            vec![(ExitKind::Return, 99, vec![always("v.x")])]
        );
    }
}

// T-S1-17 (M6): a return and a fail between two uses.
#[test]
fn t_s1_17_a_return_between_two_uses_takes_the_release_of_its_path() {
    let analysis = analyze(&m6());
    assert!(analysis.is_accepted());
    assert_eq!(
        sites(&analysis),
        vec![
            ("a".to_string(), pt(1, 1), 6, ReleaseMode::Always),
            ("a".to_string(), pt(7, 1), 13, ReleaseMode::Always),
        ]
    );
    assert_eq!(
        exits(&analysis),
        vec![(ExitKind::ReturnError, 11, vec![always("a")])]
    );

    // The twin whose arm holds no use: the exit releases the owner.
    let analysis = analyze(&m6_twin());
    assert!(analysis.is_accepted());
    assert_eq!(
        sites(&analysis),
        vec![("a".to_string(), pt(7, 1), 12, ReleaseMode::Always)]
    );
    assert_eq!(
        exits(&analysis),
        vec![
            (ExitKind::Return, 6, vec![always("a")]),
            (ExitKind::ReturnError, 10, vec![always("a")]),
        ]
    );
}

// T-S1-18 (M7): a new initialization after a site.
#[test]
fn t_s1_18_a_new_initialization_after_a_site_releases_no_old_value() {
    let body = m7();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted());
    assert_eq!(
        sites(&analysis),
        vec![
            ("a".to_string(), pt(0, 2), 3, ReleaseMode::Always),
            ("a".to_string(), pt(0, 3), 5, ReleaseMode::Always),
        ]
    );
    assert!(implicit(&analysis).is_empty(), "no implicit release at 5");
    assert_eq!(
        exits(&analysis),
        vec![],
        "the second value has its own site"
    );
    let state = state_at_line(&analysis, &body, 5).expect("the entry of line 5");
    assert!(
        state.moved.contains(&"a".to_string()),
        "released at the entry of 5: {:?}",
        state
    );

    // The twin whose last use is a borrow that is never used after.
    let analysis = analyze(&m7_twin_borrow());
    assert!(analysis.is_accepted());
    assert_eq!(
        sites(&analysis),
        vec![
            ("a.x".to_string(), pt(0, 2), 3, ReleaseMode::Always),
            ("a.x".to_string(), pt(0, 3), 5, ReleaseMode::Always),
        ]
    );
    assert!(implicit(&analysis).is_empty());

    // The twin where the owner is used after its new initialization: the
    // first value is released at its last use, before the assignment.
    let analysis = analyze(&m7_twin_used_again());
    assert!(analysis.is_accepted());
    assert_eq!(
        sites(&analysis),
        vec![
            ("a".to_string(), pt(0, 2), 3, ReleaseMode::Always),
            ("a".to_string(), pt(0, 4), 7, ReleaseMode::Always),
        ]
    );
    assert!(implicit(&analysis).is_empty());

    // The twin where the reference is used after the new initialization.
    let analysis = analyze(&m7_twin_loan_live());
    assert_eq!(
        analysis.identifiers(),
        vec!["E-MEM-ACCESS", "E-MEM-MOVED-LOAN"]
    );
}

// T-S1-19 (M8): a call that may fail at the last use.
#[test]
fn t_s1_19_a_call_that_may_fail_at_the_last_use() {
    // (a) The owner is dead before the call: the ladder is empty.
    let analysis = analyze(&m8_a());
    assert!(analysis.is_accepted());
    assert_eq!(
        sites(&analysis),
        vec![("a".to_string(), pt(0, 2), 3, ReleaseMode::Always)]
    );
    assert_eq!(exits(&analysis), vec![]);

    // (b) The owner is live at the call: the ladder keeps it.
    let analysis = analyze(&m8_b());
    assert!(analysis.is_accepted());
    assert_eq!(
        sites(&analysis),
        vec![("a".to_string(), pt(0, 3), 4, ReleaseMode::Always)]
    );
    assert_eq!(
        exits(&analysis),
        vec![(ExitKind::ErrorBlock, 3, vec![always("a")])]
    );

    // (c) The last use is the call itself: the site follows the call and
    // the ladder keeps the owner for the error path.
    let analysis = analyze(&m8_c());
    assert!(analysis.is_accepted());
    assert_eq!(
        sites(&analysis),
        vec![("a.x".to_string(), pt(0, 3), 4, ReleaseMode::Always)]
    );
    assert_eq!(
        exits(&analysis),
        vec![(ExitKind::ErrorBlock, 4, vec![always("a.x")])]
    );

    // With an owner initialized on one path: one flag, read at the site and
    // at the ladder.
    let analysis = analyze(&m8_conditional());
    assert!(analysis.is_accepted());
    assert_eq!(
        sites(&analysis),
        vec![("a.x".to_string(), pt(3, 1), 8, ReleaseMode::IfFlag(0))]
    );
    assert_eq!(
        exits(&analysis),
        vec![(ExitKind::ErrorBlock, 8, vec![flagged("a.x", 0)])]
    );
    assert_eq!(
        flags(&analysis),
        vec![("a.x".to_string(), vec![5], vec![8])]
    );
}

// T-S1-11: exactly once, on every path. The model of `tests/model/mod.rs`
// walks every path of every fixture from the entry to an exit and executes
// the releases the analysis published: the sites, the assignments, the
// explicit releases and the cleanup of the exits. Each release must free an
// owner that holds a value, each exit must leave no owner that holds a value
// in the scopes it leaves, and each use through a reference must find the
// owner it refers to.
#[path = "last_use_release/model.rs"]
mod model;

// The property of the decision (198) (AZ-0148): every action of a cleanup
// clears the flag of its path at the position of that cleanup.
#[path = "last_use_release/property.rs"]
mod property;

#[test]
fn t_s1_11_every_path_releases_each_initialization_exactly_once() {
    let mut accepted = 0;
    for (name, body) in fixtures() {
        let analysis = analyze(&body);
        if !analysis.is_accepted() {
            continue;
        }
        accepted += 1;
        model::check(name, &body, &analysis);
    }
    assert!(accepted >= 39, "{accepted} accepted fixtures walked");
}

/// The traces the native programs of `azro-codegen/tests/last_use_release.rs`
/// must print, derived here by the model: the same fixtures, the same
/// numbering of the owners, the same alphabet.
#[test]
fn the_traces_of_the_native_programs() {
    for (name, body, expected) in [
        ("f1", f1(), vec!["a0u0r0L0;"]),
        ("f2", f2(), vec!["a0a1u0r0u1r1L0;"]),
        ("f5", f5(), vec!["L0;", "a1u1r1L0;"]),
        ("m1", m1(), vec!["u?L0;", "a1u1r1L0;"]),
        ("f6b", f6b(), vec!["a1u1r1L0;"]),
        ("m6", m6(), vec!["a0u0u0r0L0;", "a0u0r0L0;", "a0u0r0FL0;"]),
        ("m8_a", m8_a(), vec!["a0u0r0L0;", "a0u0r0EL0;"]),
        ("m8_b", m8_b(), vec!["a0u0r0L0;", "a0r0EL0;"]),
        ("x2_init", x2_init(), vec!["a0u0r0L0;"]),
        ("m1b", m1b(), vec!["u?a1r1L0;", "a1u1r1a1r1L0;"]),
        // The model merges the paths that reach a point in the same state,
        // so a loop completes the walk on its first iteration alone; the
        // native program runs the later iterations (the inputs 2 and 4 of
        // `m1c_...` in `azro-codegen/tests/last_use_release.rs`).
        ("m1c_loop", m1c_loop(), vec!["u?a1r1L0;"]),
    ] {
        let analysis = analyze(&body);
        assert!(analysis.is_accepted(), "{name}");
        model::check(name, &body, &analysis);
        let paths = model::paths();
        for trace in expected {
            assert!(
                paths.contains(trace),
                "{name}: {trace} is a path; the paths are {paths:?}"
            );
        }
    }
}

// ----- the counterexamples of the review VERIFY-19 -----

/// The names of the owners a table releases: `local` of each entry.
fn owners_of(names: impl IntoIterator<Item = LocalId>) -> BTreeSet<String> {
    names.into_iter().map(|local| local.0.to_string()).collect()
}

/// The owners released somewhere by the tables of `analysis`: at a site, at
/// an exit or by an assignment.
fn released_owners(analysis: &Analysis) -> BTreeSet<String> {
    let sites = analysis.last_use_releases.iter().map(|site| site.local);
    let exits = analysis
        .cleanup
        .iter()
        .flat_map(|cleanup| cleanup.actions.iter().map(|action| action.local));
    let assignments = analysis
        .implicit_releases
        .iter()
        .map(|release| release.local);
    owners_of(sites.chain(exits).chain(assignments))
}

/// The same body with every owner of pure memory an owner of a handle: no
/// site, every owner released on each exit when it holds a value there. The
/// tables the analysis computed before the decision, read from the code of
/// today.
fn as_handle_owners(body: &Body) -> Body {
    let mut today = body.clone();
    for local in &mut today.locals {
        if local.release == ReleaseEffect::Free {
            local.release = ReleaseEffect::Exit;
        }
    }
    today
}

// T-S1-20: the corpus against the tables of today, as a test. TYPES-07
// compared them by hand through a probe; here the tables of today are those
// the analysis computes when no owner is of pure memory, anchored to the
// exit tables TYPES-07 recorded at `23c212e`
// (`scratch/AZ-0142/types-07/tables-of-today-23c212e.txt`) for the fixtures
// whose text did not change since. The flags list since VERIFY-34 (Q2) the
// release of an exit among the clears of the path it names.
#[test]
fn t_s1_20_the_corpus_keeps_the_verdicts_and_the_released_owners_of_today() {
    type Today = (ExitTable, Vec<(String, Vec<usize>, Vec<usize>)>);
    let recorded: &[(&str, Today)] = &[
        (
            "f1",
            (
                vec![(ExitKind::Return, 99, vec![always("v.x")])],
                Vec::new(),
            ),
        ),
        (
            "f2",
            (
                vec![(ExitKind::Return, 99, vec![always("b"), always("a")])],
                Vec::new(),
            ),
        ),
        (
            "f3",
            (
                vec![(ExitKind::Return, 99, vec![always("p"), always("h")])],
                Vec::new(),
            ),
        ),
        (
            "f5",
            (
                vec![(ExitKind::Return, 99, vec![flagged("a", 0)])],
                vec![("a".to_string(), vec![5], vec![99])],
            ),
        ),
        (
            "f6b",
            (
                vec![
                    (ExitKind::ScopeExit, 3, vec![always("a")]),
                    (ExitKind::ScopeExit, 7, vec![always("a")]),
                ],
                Vec::new(),
            ),
        ),
        (
            "m6",
            (
                vec![
                    (ExitKind::Return, 7, vec![always("a")]),
                    (ExitKind::ReturnError, 11, vec![always("a")]),
                    (ExitKind::Return, 99, vec![always("a")]),
                ],
                Vec::new(),
            ),
        ),
        (
            "m8_conditional",
            (
                vec![
                    (ExitKind::ErrorBlock, 8, vec![flagged("a.x", 0)]),
                    (ExitKind::Return, 99, vec![flagged("a.x", 0)]),
                ],
                vec![("a.x".to_string(), vec![5], vec![99])],
            ),
        ),
    ];
    for (name, body) in fixtures() {
        let today = analyze(&as_handle_owners(&body));
        if let Some((_, (exits_of_today, flags_of_today))) =
            recorded.iter().find(|(recorded, _)| *recorded == name)
        {
            assert_eq!(exits(&today), *exits_of_today, "{name}: the exits of today");
            assert_eq!(flags(&today), *flags_of_today, "{name}: the flags of today");
        }
        assert!(today.last_use_releases.is_empty(), "{name}: no site today");
        let analysis = analyze(&body);
        // The verdict is a property of the body: the release at the last use
        // refuses nothing and accepts nothing. (The bodies of M4 are refused
        // for the rule L1, which the analysis did not have before the
        // decision: T-S1-10.)
        assert_eq!(analysis.identifiers(), today.identifiers(), "{name}");
        // The decision moves the release of an owner of pure memory from an
        // exit to its last use; it releases no owner that today released
        // not, and forgets none.
        assert_eq!(
            released_owners(&analysis),
            released_owners(&today),
            "{name}"
        );
    }
}

// T-S1-21 (X2): a write into a part of an owner is a use of its block
// (rule D2), never the definition of the owner. The owner is released after
// the write, once, and the write releases no old value: the element type of
// an owner of pure memory has no release.
#[test]
fn t_s1_21_a_write_into_a_part_of_an_owner_is_a_use_of_its_block() {
    for (name, body, line, index) in [
        ("x2_init", x2_init(), 3, 2),
        ("x2_copy", x2_copy(), 4, 3),
        ("x2_move", x2_move(), 4, 3),
    ] {
        let analysis = analyze(&body);
        assert!(
            analysis.is_accepted(),
            "{name}: {}",
            analysis.render("test.az")
        );
        assert_eq!(
            sites(&analysis),
            vec![("o.f".to_string(), pt(0, index), line, ReleaseMode::Always)],
            "{name}: released after the write"
        );
        assert_eq!(
            exits(&analysis),
            vec![],
            "{name}: the return releases nothing"
        );
        assert!(
            analysis.implicit_releases.is_empty(),
            "{name}: the write into a part releases no old value: {:?}",
            implicit(&analysis)
        );
        assert!(analysis.drop_flags.is_empty(), "{name}");
    }
    // The control: a plain write has no definition target and was already a
    // use.
    let analysis = analyze(&x2_write());
    assert!(analysis.is_accepted());
    assert_eq!(
        sites(&analysis),
        vec![("o.f".to_string(), pt(0, 2), 3, ReleaseMode::Always)]
    );
    assert_eq!(exits(&analysis), vec![]);
    assert!(analysis.implicit_releases.is_empty());
}

// T-S1-22 (X3): an unconditional site of a leaf that has a drop flag clears
// it. The table says so; the lowering must do so (`x3_...` in
// `azro-codegen/tests/last_use_release.rs`), or the path through the arm
// releases the owner twice.
#[test]
fn t_s1_22_an_unconditional_site_clears_the_flag_of_its_leaf() {
    let body = x3();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(
        sites(&analysis),
        vec![("a".to_string(), pt(1, 1), 6, ReleaseMode::Always)]
    );
    assert_eq!(
        exits(&analysis),
        vec![(ExitKind::Return, 99, vec![flagged("a", 0)])]
    );
    // The site at line 6 and the release of the return, under the flag.
    assert_eq!(
        flags(&analysis),
        vec![("a".to_string(), vec![2], vec![6, 99])]
    );
    model::check("x3", &body, &analysis);
    let paths = model::paths();
    assert_eq!(
        paths,
        BTreeSet::from(["a0r0L0;".to_string(), "a0u0r0L0;".to_string()])
    );
}

// T-S1-23 (X4): one release per owner per point. The leaves of one owner
// that hold a value at a release point form one release of its block; the
// model releases it once and the lowering emits one call (`x4_...` of
// `azro-codegen/tests/last_use_release.rs`).
#[test]
fn t_s1_23_two_leaves_of_one_owner_form_one_release() {
    let body = x4();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(
        sites(&analysis),
        vec![
            ("rec.a".to_string(), pt(0, 4), 5, ReleaseMode::Always),
            ("rec.b".to_string(), pt(0, 4), 5, ReleaseMode::Always),
        ],
        "the site names the two leaves the owner holds there"
    );
    assert_eq!(exits(&analysis), vec![]);
    assert!(
        analysis.implicit_releases.is_empty(),
        "a write into a part of an owner of pure memory releases no old value: {:?}",
        implicit(&analysis)
    );
    model::check("x4", &body, &analysis);
    assert_eq!(
        model::paths(),
        BTreeSet::from(["a0u0u0u0r0L0;".to_string()])
    );

    // At an exit: the two leaves of the owner of a handle form one release.
    let body = two_leaves_at_an_exit();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert!(
        sites(&analysis).is_empty(),
        "an owner of a handle has no site"
    );
    assert_eq!(
        exits(&analysis),
        vec![(ExitKind::Return, 99, vec![always("rec.a"), always("rec.b")])]
    );
    model::check("two_leaves_at_an_exit", &body, &analysis);
    assert_eq!(model::paths(), BTreeSet::from(["a0r0L0;".to_string()]));
}

/// The body of X4 as the review wrote it, the owner never initialized as a
/// whole: `let rec (2); rec.a = g() (3); rec.b = h() (4); use(rec.a) (5)`.
/// A write into a part of an owner is a use of its block: the analysis
/// refuses the body at its first write, as the model does, and no table
/// releases a block that was never allocated. Before the rule, the analysis
/// accepted the body with two `Always` sites.
#[test]
fn x4_unallocated_is_refused_at_its_first_write() {
    let body = x4_unallocated();
    let analysis = analyze(&body);
    assert_eq!(
        analysis.identifiers(),
        vec!["E-MEM-UNINIT", "E-MEM-UNINIT"],
        "{}",
        analysis.render("test.az")
    );
    assert_eq!(analysis.diagnostics[0].position, position(3));
    assert_eq!(
        analysis.diagnostics[0].message,
        "write into `rec.a`: `rec` is not initialized on every path"
    );
    assert_eq!(analysis.diagnostics[1].position, position(4));
    // The model refuses the body at the same write.
    let verdict = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        model::check("x4_unallocated", &body, &analysis)
    }));
    let refused = verdict
        .err()
        .and_then(|payload| payload.downcast_ref::<String>().cloned())
        .unwrap_or_default();
    assert!(
        refused.contains("use of `rec` that holds no value"),
        "the model refuses the first write: {refused}"
    );
}

// ----- the two latent gaps of AZ-0147 (TYPES-11) -----

// T-G1: an owner whose last leaf moved out is released at that point. The
// block of an owner exists on a path as long as the owner was initialized as
// a whole and was not moved or released as a whole: a leaf that moves out
// empties that leaf alone. A site names the leaves of its owner that hold a
// value there; when none does while the block may still exist, the site
// names the owner itself, and the mode is read at the owner.
#[test]
fn t_g1_an_owner_whose_last_leaf_moved_out_is_released_there() {
    // The body of the card: one site after the move, naming the owner.
    let body = g1_only_leaf_moved();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(
        sites(&analysis),
        vec![("rec".to_string(), pt(0, 3), 4, ReleaseMode::Always)],
        "the block is released right after the move of its last leaf"
    );
    assert_eq!(exits(&analysis), vec![], "the return releases nothing");
    assert!(analysis.drop_flags.is_empty());
    assert!(implicit(&analysis).is_empty());
    model::check("g1_only_leaf_moved", &body, &analysis);
    assert_eq!(model::paths(), BTreeSet::from(["a0u0r0L0;".to_string()]));

    // The other leaf used after the move: the site follows that use and
    // names the leaf that held a value.
    let body = g1_other_leaf_used();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(
        sites(&analysis),
        vec![("rec.b".to_string(), pt(0, 4), 5, ReleaseMode::Always)]
    );
    assert_eq!(exits(&analysis), vec![]);
    model::check("g1_other_leaf_used", &body, &analysis);
    assert_eq!(model::paths(), BTreeSet::from(["a0u0u0r0L0;".to_string()]));

    // Both leaves moved out: the site follows the last move.
    let body = g1_both_leaves_moved();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(
        sites(&analysis),
        vec![("rec".to_string(), pt(0, 5), 6, ReleaseMode::Always)]
    );
    assert_eq!(exits(&analysis), vec![]);
    model::check("g1_both_leaves_moved", &body, &analysis);

    // Initialized on one path only: the site is in the arm, unconditional,
    // since the move needs the block on every path that reaches it.
    let body = g1_conditional();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(
        sites(&analysis),
        vec![("rec".to_string(), pt(1, 2), 6, ReleaseMode::Always)]
    );
    assert_eq!(exits(&analysis), vec![]);
    assert!(analysis.drop_flags.is_empty());
    model::check("g1_conditional", &body, &analysis);
    assert_eq!(
        model::paths(),
        BTreeSet::from(["L0;".to_string(), "a0u0r0L0;".to_string()])
    );

    // An owner of a handle keeps the release on its exits: the exit releases
    // the block by an entry that names the owner.
    let body = g1_handle();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert!(
        sites(&analysis).is_empty(),
        "an owner of a handle has no site"
    );
    assert_eq!(
        exits(&analysis),
        vec![(ExitKind::Return, 99, vec![always("h")])]
    );
    model::check("g1_handle", &body, &analysis);
    assert_eq!(model::paths(), BTreeSet::from(["a0u0r0L0;".to_string()]));

    // The refused twin: the whole after a partial move.
    let analysis = analyze(&g1_whole_used_after());
    assert_eq!(analysis.identifiers(), vec!["E-MEM-MOVED"]);
}

// T-G2: a release of a part of an owner is refused. An owner is released as
// a whole, by `release(owner)` or by the release at its last use; a part has
// no storage of its own outside the block of its owner, and nothing releases
// a record in part (`NOGC_EXPLICIT_PATH.md`, section 1.3a).
#[test]
fn t_g2_a_release_of_a_part_is_refused() {
    for (name, body, owner) in [
        ("g2_release_a_leaf", g2_release_a_leaf(), "rec"),
        ("g2_release_a_leaf_alone", g2_release_a_leaf_alone(), "rec"),
        (
            "g2_release_a_leaf_of_a_handle",
            g2_release_a_leaf_of_a_handle(),
            "h",
        ),
    ] {
        let analysis = analyze(&body);
        assert_eq!(
            analysis.identifiers(),
            vec!["E-MEM-ACCESS"],
            "{name}: {}",
            analysis.render("test.az")
        );
        let diagnostic = &analysis.diagnostics[0];
        assert_eq!(diagnostic.position, position(3), "{name}");
        assert_eq!(
            diagnostic.message,
            format!("release of a part of `{owner}`: `{owner}.a` is released with `{owner}`"),
            "{name}"
        );
        // The statement releases nothing: no table records a move of the part.
        assert!(
            analysis
                .moves
                .iter()
                .all(|moved| moved.place != format!("{owner}.a")),
            "{name}: {:?}",
            analysis.moves
        );
        // The model reads the body the same way: it refuses the release.
        let verdict = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            model::check(name, &body, &analysis)
        }));
        let refused = verdict
            .err()
            .and_then(|payload| payload.downcast_ref::<String>().cloned())
            .unwrap_or_default();
        assert!(
            refused.contains(&format!("release of a part of `{owner}`")),
            "{name}: the model refuses the release: {refused}"
        );
    }

    // The control: the owner released as a whole (F4).
    let body = g2_release_the_owner();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert!(sites(&analysis).is_empty());
    assert!(analysis.cleanup.is_empty());
    model::check("g2_release_the_owner", &body, &analysis);
}

// ----- the three conditions of the review VERIFY-23 (TYPES-12) -----

// T-L1 (condition 1): the assignment releases of a whole owner name the owner
// itself when none of its leaves holds a value while its block may still
// exist. The `then` arm keeps `rec` live, so no site follows the move of its
// leaf; on the `else` path the assignment is the only release of the first
// block.
#[test]
fn t_l1_a_whole_definition_releases_the_block_whose_leaf_moved_out() {
    let body = l1_whole_definition_after_a_leaf_moved_out();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(
        sites(&analysis),
        vec![
            ("rec.a".to_string(), pt(1, 1), 7, ReleaseMode::Always),
            ("rec.a".to_string(), pt(2, 1), 8, ReleaseMode::Always),
        ],
        "each arm releases the value it leaves"
    );
    assert_eq!(exits(&analysis), vec![]);
    assert!(analysis.drop_flags.is_empty());
    assert_eq!(
        implicit(&analysis),
        vec![("rec".to_string(), 8, ReleaseMode::Always)],
        "the assignment of line 8 releases the first block by the owner itself"
    );
    // The walk passes: the assignment releases the first block before the
    // definition stores the new one. (The path of the `else` arm is not a
    // trace of its own: after the site of line 8 its state is the state of
    // the `then` arm at the join, so the walk ends there; T-L1b binds the
    // check of the definition itself.)
    model::check(
        "l1_whole_definition_after_a_leaf_moved_out",
        &body,
        &analysis,
    );
    assert_eq!(
        model::paths(),
        BTreeSet::from(["a0u0u0r0L0;".to_string()]),
        "the path that completes releases the block once"
    );
}

// T-L1b (condition 2): the model refuses a whole definition that overwrites a
// block the tables did not release. The tables of the body without its
// assignment release are those the analysis published before the fix
// (VERIFY-23, F1): the walk must fail there instead of overwriting the owner.
#[test]
fn t_l1b_the_model_refuses_a_whole_definition_over_an_unreleased_block() {
    let body = l1_whole_definition_after_a_leaf_moved_out();
    let mut analysis = analyze(&body);
    assert_eq!(implicit(&analysis).len(), 1);
    analysis.implicit_releases.clear();
    let verdict = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        model::check("l1 without its assignment release", &body, &analysis)
    }));
    let refused = verdict
        .err()
        .and_then(|payload| payload.downcast_ref::<String>().cloned())
        .unwrap_or_default();
    assert!(
        refused.contains("definition of `rec` overwrites a block not released"),
        "the model refuses the body: {refused}"
    );
}

// T-P (condition 3): the model walks an owner parameter. Its paths hold a
// value on entry, as an initialization as a whole marks them, so every
// release point that names a leaf or the owner finds a value.
#[test]
fn t_p_the_model_walks_an_owner_parameter() {
    for (name, body, expected_sites, expected_paths) in [
        (
            "p1_owner_parameter",
            p1_owner_parameter(),
            vec![("p.b".to_string(), pt(0, 3), 4, ReleaseMode::Always)],
            BTreeSet::from(["u0u0r0L0;".to_string()]),
        ),
        (
            "p2_owner_parameter_whole_released",
            p2_owner_parameter_whole_released(),
            vec![("p".to_string(), pt(0, 2), 3, ReleaseMode::Always)],
            BTreeSet::from(["u0r0L0;".to_string()]),
        ),
        (
            "p3_owner_parameter_redefined",
            p3_owner_parameter_redefined(),
            vec![("p".to_string(), pt(0, 1), 3, ReleaseMode::Always)],
            BTreeSet::from(["r0a0r0L0;".to_string()]),
        ),
    ] {
        let analysis = analyze(&body);
        assert!(
            analysis.is_accepted(),
            "{name}: {}",
            analysis.render("test.az")
        );
        assert_eq!(sites(&analysis), expected_sites, "{name}");
        assert_eq!(exits(&analysis), vec![], "{name}");
        assert!(analysis.drop_flags.is_empty(), "{name}");
        model::check(name, &body, &analysis);
        assert_eq!(model::paths(), expected_paths, "{name}");
    }
    // P3: the whole definition releases the block of the parameter first.
    let analysis = analyze(&p3_owner_parameter_redefined());
    assert_eq!(
        implicit(&analysis),
        vec![("p".to_string(), 3, ReleaseMode::Always)]
    );

    // The same bodies with an owner of a handle: no site, the release on the
    // exit, naming a leaf or the owner itself.
    for (name, body, expected_exits, expected_implicit) in [
        (
            "p1_owner_parameter",
            p1_owner_parameter(),
            vec![(ExitKind::Return, 99, vec![always("p.b")])],
            Vec::new(),
        ),
        (
            "p2_owner_parameter_whole_released",
            p2_owner_parameter_whole_released(),
            vec![(ExitKind::Return, 99, vec![always("p")])],
            Vec::new(),
        ),
        (
            "p3_owner_parameter_redefined",
            p3_owner_parameter_redefined(),
            vec![(ExitKind::Return, 99, vec![always("p")])],
            vec![("p".to_string(), 3, ReleaseMode::Always)],
        ),
    ] {
        let body = as_handle_owners(&body);
        let analysis = analyze(&body);
        assert!(
            analysis.is_accepted(),
            "{name}: {}",
            analysis.render("test.az")
        );
        assert!(sites(&analysis).is_empty(), "{name}");
        assert_eq!(exits(&analysis), expected_exits, "{name}");
        assert_eq!(implicit(&analysis), expected_implicit, "{name}");
        assert!(analysis.drop_flags.is_empty(), "{name}");
        model::check(name, &body, &analysis);
    }
}

// T-P5 (AZ-0147, the family of F5 of TYPES-12; VERIFY-25, F6): the drop flag
// of an owner parameter is set on entry. An owner parameter holds its block
// from the entry and no statement of the body initializes it: dead on one
// arm of a branch, released there or rebound there, it still holds the block
// on the other arm, where the exit releases it under its drop flag. Red
// before the fix: the flag was set nowhere (`set_at` was empty), so the exit
// released nothing on the path that kept the block, and the model refused
// the body (`exit release: the flag of `p` is clear and the leaf holds a
// value`). The release tables are those of before; the flag is set on entry.
#[test]
fn t_p5_the_drop_flag_of_an_owner_parameter_is_set_on_entry() {
    type Tables = (
        &'static str,
        Body,
        Vec<Site>,
        ExitTable,
        Vec<(String, Vec<usize>, Vec<usize>)>,
        Vec<(String, usize, ReleaseMode)>,
    );
    let cases: Vec<Tables> = vec![
        // P4: the site of the `then` arm releases the block after its last
        // use; the exit releases it on the `else` path alone, under the flag.
        (
            "p4_owner_parameter_dead_on_one_arm",
            p4_owner_parameter_dead_on_one_arm(),
            vec![("p".to_string(), pt(1, 1), 4, ReleaseMode::Always)],
            vec![(ExitKind::Return, 99, vec![flagged("p", 0)])],
            vec![("p".to_string(), Vec::new(), vec![4, 99])],
            Vec::new(),
        ),
        // P5: the release of the `then` arm takes the block away there; the
        // exit releases it on the `else` path alone, under the flag.
        (
            "p5_owner_parameter_released_on_one_arm",
            p5_owner_parameter_released_on_one_arm(),
            Vec::new(),
            vec![(ExitKind::Return, 99, vec![flagged("p", 0)])],
            vec![("p".to_string(), Vec::new(), vec![4, 99])],
            Vec::new(),
        ),
        // P6: the assignment releases the block of the parameter and the
        // site releases the new block, on the `then` path; the exit releases
        // the block of the parameter on the `else` path, under the flag the
        // assignment sets and the site clears again; the release of the exit
        // clears it there.
        (
            "p6_owner_parameter_rebound_on_one_arm",
            p6_owner_parameter_rebound_on_one_arm(),
            vec![("p".to_string(), pt(1, 1), 4, ReleaseMode::Always)],
            vec![(ExitKind::Return, 99, vec![flagged("p", 0)])],
            vec![("p".to_string(), vec![4], vec![4, 99])],
            vec![("p".to_string(), 4, ReleaseMode::Always)],
        ),
    ];
    let expected_paths: [BTreeSet<String>; 3] = [
        BTreeSet::from(["u0r0L0;".to_string(), "r0L0;".to_string()]),
        BTreeSet::from(["r0L0;".to_string()]),
        BTreeSet::from(["r0a0r0L0;".to_string(), "r0L0;".to_string()]),
    ];
    for (
        (name, body, expected_sites, expected_exits, expected_flags, expected_implicit),
        expected,
    ) in cases.into_iter().zip(expected_paths)
    {
        let analysis = analyze(&body);
        assert!(
            analysis.is_accepted(),
            "{name}: {}",
            analysis.render("test.az")
        );
        assert_eq!(sites(&analysis), expected_sites, "{name}: the sites");
        assert_eq!(exits(&analysis), expected_exits, "{name}: the exits");
        assert_eq!(
            flags(&analysis),
            expected_flags,
            "{name}: the flag is cleared where the block leaves"
        );
        assert_eq!(
            implicit(&analysis),
            expected_implicit,
            "{name}: the assignments"
        );
        // The flag no definition sets on every path is set on entry.
        assert_eq!(
            on_entry(&analysis),
            vec![0],
            "{name}: the flag is set on entry"
        );
        assert_eq!(analysis.drop_flags.len(), 1, "{name}");
        assert_eq!(analysis.drop_flags[0].local, LocalId(0), "{name}");
        model::check(name, &body, &analysis);
        assert_eq!(model::paths(), expected, "{name}: each path releases once");
    }
}

// T-P5b: the model reads the table of the flags set on entry and assumes
// nothing. Without the entry of `p`, the tables are those the analysis
// published before the fix, and the walk refuses the exit release.
#[test]
fn t_p5b_the_model_refuses_the_tables_without_the_flag_set_on_entry() {
    let body = p4_owner_parameter_dead_on_one_arm();
    let mut analysis = analyze(&body);
    assert_eq!(on_entry(&analysis), vec![0]);
    analysis.flags_on_entry.clear();
    let verdict = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        model::check("p4 without its flag set on entry", &body, &analysis)
    }));
    let refused = verdict
        .err()
        .and_then(|payload| payload.downcast_ref::<String>().cloned())
        .unwrap_or_default();
    assert!(
        refused.contains("exit release: the flag of `p` is clear and the leaf holds a value"),
        "the model refuses the tables: {refused}"
    );
}

// T-P6: a parameter released on every path needs no flag: the exit releases
// nothing, whether both arms release it (P7) or one releases it and the
// other uses it for the last time (P8). Pinned: green before the fix.
#[test]
fn t_p6_a_parameter_released_on_every_path_needs_no_flag() {
    for (name, body, expected_sites, expected_paths) in [
        (
            "p7_owner_parameter_released_in_both_arms",
            p7_owner_parameter_released_in_both_arms(),
            Vec::new(),
            BTreeSet::from(["r0L0;".to_string()]),
        ),
        (
            "p8_owner_parameter_released_on_every_path",
            p8_owner_parameter_released_on_every_path(),
            vec![("p".to_string(), pt(2, 1), 5, ReleaseMode::Always)],
            // Both arms reach the join with the parameter released, a state
            // the walk has met: the trace of the `else` arm is not one of
            // its own, as for L1. Its release is the site of the table.
            BTreeSet::from(["r0L0;".to_string()]),
        ),
    ] {
        let analysis = analyze(&body);
        assert!(
            analysis.is_accepted(),
            "{name}: {}",
            analysis.render("test.az")
        );
        assert_eq!(sites(&analysis), expected_sites, "{name}");
        assert_eq!(exits(&analysis), vec![], "{name}: nothing at the exit");
        assert!(analysis.drop_flags.is_empty(), "{name}");
        assert_eq!(on_entry(&analysis), Vec::<usize>::new(), "{name}");
        model::check(name, &body, &analysis);
        assert_eq!(model::paths(), expected_paths, "{name}");
    }
}

// T-P7: the same parameters as owners of a handle. No site releases them:
// the exit releases the block of P5 and of P8 under a flag set on entry,
// since the use of the `else` arm of P8 releases nothing for a handle owner;
// P4 and P6 hold a value on every path at the exit and P7 on none.
#[test]
fn t_p7_the_flag_of_a_handle_owner_parameter_is_set_on_entry() {
    for (name, body, expected_exits, expected_flags, expected_on_entry) in [
        (
            "p4_owner_parameter_dead_on_one_arm",
            p4_owner_parameter_dead_on_one_arm(),
            vec![(ExitKind::Return, 99, vec![always("p")])],
            Vec::new(),
            Vec::<usize>::new(),
        ),
        (
            "p5_owner_parameter_released_on_one_arm",
            p5_owner_parameter_released_on_one_arm(),
            vec![(ExitKind::Return, 99, vec![flagged("p", 0)])],
            vec![("p".to_string(), Vec::new(), vec![4, 99])],
            vec![0],
        ),
        (
            "p6_owner_parameter_rebound_on_one_arm",
            p6_owner_parameter_rebound_on_one_arm(),
            vec![(ExitKind::Return, 99, vec![always("p")])],
            Vec::new(),
            Vec::<usize>::new(),
        ),
        (
            "p7_owner_parameter_released_in_both_arms",
            p7_owner_parameter_released_in_both_arms(),
            Vec::new(),
            Vec::new(),
            Vec::<usize>::new(),
        ),
        (
            "p8_owner_parameter_released_on_every_path",
            p8_owner_parameter_released_on_every_path(),
            vec![(ExitKind::Return, 99, vec![flagged("p", 0)])],
            vec![("p".to_string(), Vec::new(), vec![4, 99])],
            vec![0],
        ),
    ] {
        let body = as_handle_owners(&body);
        let analysis = analyze(&body);
        assert!(
            analysis.is_accepted(),
            "{name}: {}",
            analysis.render("test.az")
        );
        assert!(sites(&analysis).is_empty(), "{name}");
        assert_eq!(exits(&analysis), expected_exits, "{name}");
        assert_eq!(flags(&analysis), expected_flags, "{name}");
        assert_eq!(on_entry(&analysis), expected_on_entry, "{name}");
        model::check(name, &body, &analysis);
    }
}

// T-G3: a release of a place that holds no block is refused with
// `E-MEM-ACCESS`, the message naming the cause: the analysis and its model
// read the body the same way.
#[test]
fn t_g3_a_release_of_a_place_that_holds_no_block_is_refused() {
    for (name, body, place, line, cause) in [
        (
            "g3_release_through_a_reference",
            g3_release_through_a_reference(),
            "(*p).a",
            2,
            "a place reached through a reference holds no block of its own",
        ),
        (
            "g3_release_a_copied_local",
            g3_release_a_copied_local(),
            "x",
            3,
            "`x` holds no block, only an owner is released",
        ),
        (
            "g3_release_a_copied_local_then_used",
            g3_release_a_copied_local_then_used(),
            "x",
            3,
            "`x` holds no block, only an owner is released",
        ),
        (
            "g3_release_a_reference_local",
            g3_release_a_reference_local(),
            "r",
            4,
            "`r` holds no block, only an owner is released",
        ),
    ] {
        let analysis = analyze(&body);
        assert_eq!(analysis.identifiers(), vec!["E-MEM-ACCESS"], "{name}");
        let diagnostic = &analysis.diagnostics[0];
        assert_eq!(diagnostic.position, position(line), "{name}");
        assert_eq!(diagnostic.place, place, "{name}");
        assert_eq!(
            diagnostic.message,
            format!("release of `{place}`: {cause}"),
            "{name}"
        );
        // The statement releases nothing and takes no value away.
        assert!(analysis.moves.is_empty(), "{name}: {:?}", analysis.moves);
        // The model refuses the body the same way.
        let verdict = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            model::check(name, &body, &analysis)
        }));
        let refused = verdict
            .err()
            .and_then(|payload| payload.downcast_ref::<String>().cloned())
            .unwrap_or_default();
        assert!(
            refused.contains(&format!("release of `{place}`")),
            "{name}: the model refuses the release: {refused}"
        );
    }
}

// T-S1-24 (X5): a last-use site releases the block of its owner, whatever
// path it names: the flag of every path of the owner is cleared there (rule
// R5), the owner's own flag when the site names a leaf. Otherwise a later
// release point that names the owner under that flag would release the block
// a second time on the path of the site.
#[test]
fn t_s1_24_a_site_clears_the_flag_of_every_path_of_its_owner() {
    let body = x5_site_of_a_leaf_then_the_owner_at_the_exit();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(
        sites(&analysis),
        vec![("rec.a".to_string(), pt(1, 1), 7, ReleaseMode::Always)]
    );
    assert_eq!(
        exits(&analysis),
        vec![(ExitKind::Return, 99, vec![flagged("rec", 0)])]
    );
    // The site at line 7 and the release of the return, under the flag.
    assert_eq!(
        flags(&analysis),
        vec![("rec".to_string(), vec![2], vec![7, 99])],
        "the flag of the owner is cleared by the site that released its block"
    );
    assert!(implicit(&analysis).is_empty());
    model::check(
        "x5_site_of_a_leaf_then_the_owner_at_the_exit",
        &body,
        &analysis,
    );
    assert_eq!(
        model::paths(),
        BTreeSet::from(["a0u0r0L0;".to_string(), "a0u0u0r0L0;".to_string()]),
        "each path releases the block once"
    );
}

// T-S1-25 (X6): the block of error handling serves every call that may fail.
// A path the ladder releases unconditionally holds a value on every error
// edge; a path released on some edges only is released under its drop flag,
// clear on an edge that does not hold it. The model walks every error edge
// and releases each owner once on each.
#[test]
fn t_s1_25_the_ladder_releases_each_owner_once_on_every_error_edge() {
    // Shape (i): `h` is acquired after the first call.
    let body = x6_handle_after_a_call();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(
        exits(&analysis),
        vec![
            (ExitKind::ErrorBlock, 6, vec![always("k"), flagged("h", 0)]),
            (ExitKind::Return, 99, vec![always("h"), always("k")]),
        ]
    );
    // The flag is set by the acquisition at line 5 and cleared by the
    // release of the return, which is unconditional.
    assert_eq!(flags(&analysis), vec![("h".to_string(), vec![5], vec![99])]);
    model::check("x6_handle_after_a_call", &body, &analysis);
    assert_eq!(
        model::paths(),
        BTreeSet::from([
            "a0r0EL0;".to_string(),
            "a0a1r0r1EL0;".to_string(),
            "a0a1r1r0L0;".to_string(),
        ]),
        "the first call fails: `h` is not released; the second: both are"
    );

    // Shape (ii): the first block has its site before the second call.
    let body = x6_block_released_before_a_call();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(
        sites(&analysis),
        vec![
            ("a".to_string(), pt(0, 2), 3, ReleaseMode::Always),
            ("a".to_string(), pt(0, 6), 8, ReleaseMode::Always),
        ]
    );
    assert_eq!(
        exits(&analysis),
        vec![(ExitKind::ErrorBlock, 7, vec![flagged("a", 0)])]
    );
    assert_eq!(
        flags(&analysis),
        vec![("a".to_string(), vec![2, 6], vec![3, 8])]
    );
    assert!(implicit(&analysis).is_empty());
    model::check("x6_block_released_before_a_call", &body, &analysis);
    assert_eq!(
        model::paths(),
        BTreeSet::from([
            "a0u0r0EL0;".to_string(),
            "a0u0r0a0r0EL0;".to_string(),
            "a0u0r0a0u0r0L0;".to_string(),
        ]),
        "the first call fails: the first block is released by its site alone"
    );

    // The third shape: two edges name different paths of one owner and the
    // third none, the block being released at its last use before the third
    // call. Each path keeps its own flag; the entries form one release.
    let body = x6_two_paths_of_one_owner();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(
        sites(&analysis),
        vec![("rec.a".to_string(), pt(0, 9), 10, ReleaseMode::Always)]
    );
    assert_eq!(
        exits(&analysis),
        vec![(
            ExitKind::ErrorBlock,
            11,
            vec![flagged("rec.b", 0), flagged("rec.a", 1)]
        )]
    );
    assert_eq!(
        flags(&analysis),
        vec![
            ("rec.b".to_string(), vec![2], vec![8, 10]),
            ("rec.a".to_string(), vec![2, 6], vec![4, 10]),
        ]
    );
    assert!(implicit(&analysis).is_empty());
    model::check("x6_two_paths_of_one_owner", &body, &analysis);
    assert_eq!(
        model::paths(),
        BTreeSet::from([
            "a0u0r0EL0;".to_string(),
            "a0u0u0u0r0EL0;".to_string(),
            "a0u0u0u0u0r0EL0;".to_string(),
            "a0u0u0u0u0r0L0;".to_string(),
        ]),
        "each error edge releases the block once, the last one by its site"
    );

    // An owner parameter released between the two calls: the flag of the
    // ladder is set on entry to the function.
    let body = x6_owner_parameter_released_between_two_calls();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(
        exits(&analysis),
        vec![(ExitKind::ErrorBlock, 4, vec![flagged("p", 0)])]
    );
    assert_eq!(
        flags(&analysis),
        vec![("p".to_string(), Vec::new(), vec![3])]
    );
    assert_eq!(on_entry(&analysis), vec![0]);
    model::check(
        "x6_owner_parameter_released_between_two_calls",
        &body,
        &analysis,
    );
    assert_eq!(
        model::paths(),
        BTreeSet::from(["r0EL0;".to_string(), "r0L0;".to_string()]),
        "released by the ladder when the first call fails, by the release before the second"
    );
}

// O2 (the review VERIFY-35, AZ-0147): an owner whose leaves all moved out on
// one arm of a branch is released by the owner itself at a release point
// where no leaf holds a value on every path. The entry of the owner makes
// the release unconditional when its block exists on every path, and runs
// otherwise under the drop flag of the owner, which its initialization as a
// whole sets and the moves of its leaves do not clear. The model walks each
// path: no owner holds a value at an exit (`L0` on every path).
#[test]
fn t_o2_an_owner_whose_leaves_moved_out_on_one_arm_is_released_by_itself() {
    // The body of the review, an owner of a handle: the block exists on every
    // path, so the ladder and the return release it unconditionally. A handle
    // owner has no site; before the rule the two exits named the leaves under
    // their flags alone and the block leaked on the arm of the moves.
    let body = o2_handle_leaves_moved_on_one_arm();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert!(sites(&analysis).is_empty());
    assert_eq!(
        exits(&analysis),
        vec![
            (
                ExitKind::ErrorBlock,
                9,
                vec![flagged("h.a", 0), flagged("h.b", 1), always("h")]
            ),
            (
                ExitKind::Return,
                99,
                vec![flagged("h.a", 0), flagged("h.b", 1), always("h")]
            ),
        ]
    );
    assert_eq!(
        flags(&analysis),
        vec![
            ("h.a".to_string(), vec![2], vec![7, 99]),
            ("h.b".to_string(), vec![2], vec![8, 99])
        ]
    );
    assert!(implicit(&analysis).is_empty());
    model::check("o2_handle_leaves_moved_on_one_arm", &body, &analysis);
    assert_eq!(
        model::paths(),
        BTreeSet::from([
            "a0u0u0r0EL0;".to_string(),
            "a0u0u0r0L0;".to_string(),
            "a0r0EL0;".to_string(),
            "a0r0L0;".to_string(),
        ]),
        "the arm of the moves releases the block by the owner itself"
    );

    // The same body at an assignment: the whole definition releases the old
    // block by the owner itself too.
    let body = o2_handle_rebound_after_the_arm();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(
        implicit(&analysis),
        vec![
            ("h.a".to_string(), 9, ReleaseMode::IfFlag(0)),
            ("h.b".to_string(), 9, ReleaseMode::IfFlag(1)),
            ("h".to_string(), 9, ReleaseMode::Always)
        ]
    );
    assert_eq!(
        exits(&analysis),
        vec![(ExitKind::Return, 99, vec![always("h.a"), always("h.b")])]
    );
    model::check("o2_handle_rebound_after_the_arm", &body, &analysis);
    // The path through the empty arm reaches the assignment with the leaves
    // held and the path through the moves without them; both release the old
    // block there and merge into one state, which the walk meets once.
    assert_eq!(
        model::paths(),
        BTreeSet::from(["a0u0u0r0a0r0L0;".to_string()])
    );

    // The owner initialized in the arm: the block exists on one path alone
    // and no leaf ever held a value on the other, so the owner itself was the
    // only path named already (AZ-0147), under the flag of its initialization.
    let body = o2_handle_initialized_in_the_arm();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(
        exits(&analysis),
        vec![
            (ExitKind::ErrorBlock, 10, vec![flagged("h", 0)]),
            (ExitKind::Return, 99, vec![flagged("h", 0)])
        ]
    );
    assert_eq!(flags(&analysis), vec![("h".to_string(), vec![7], vec![99])]);
    model::check("o2_handle_initialized_in_the_arm", &body, &analysis);
    assert_eq!(
        model::paths(),
        BTreeSet::from([
            "a0u0u0r0EL0;".to_string(),
            "a0u0u0r0L0;".to_string(),
            "EL0;".to_string(),
            "L0;".to_string(),
        ])
    );

    // The control with an owner of pure memory: the site of the arm releases
    // the block there and the exit releases it on the other path; the owner
    // itself is named at the exit under the flag the site clears.
    let body = o2_pure_memory_owner();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(
        sites(&analysis),
        vec![("rec".to_string(), pt(1, 2), 8, ReleaseMode::Always)]
    );
    assert_eq!(
        exits(&analysis),
        vec![(
            ExitKind::Return,
            99,
            vec![flagged("rec.a", 0), flagged("rec.b", 1), flagged("rec", 2)]
        )]
    );
    assert_eq!(
        flags(&analysis),
        vec![
            ("rec.a".to_string(), vec![2], vec![7, 8, 99]),
            ("rec.b".to_string(), vec![2], vec![8, 8, 99]),
            ("rec".to_string(), vec![2], vec![8, 99])
        ]
    );
    model::check("o2_pure_memory_owner", &body, &analysis);
    assert_eq!(
        model::paths(),
        BTreeSet::from(["a0r0L0;".to_string(), "a0u0u0r0L0;".to_string()])
    );

    // An owner of pure memory and a second branch: the second branch keeps
    // the owner live past its last move, so no site follows the arm; on the
    // path through the arm and the empty other arm the exit released nothing
    // before the rule. The owner itself releases the block there.
    let body = o2_pure_memory_two_branches();
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(
        sites(&analysis),
        vec![
            ("rec.a".to_string(), pt(4, 1), 11, ReleaseMode::Always),
            ("rec.b".to_string(), pt(4, 1), 11, ReleaseMode::IfFlag(0))
        ]
    );
    assert_eq!(
        exits(&analysis),
        vec![(
            ExitKind::Return,
            99,
            vec![flagged("rec.a", 1), flagged("rec.b", 0), flagged("rec", 2)]
        )]
    );
    assert_eq!(
        flags(&analysis),
        vec![
            ("rec.b".to_string(), vec![2], vec![8, 11, 11, 99]),
            ("rec.a".to_string(), vec![2, 11], vec![7, 11, 11, 99]),
            ("rec".to_string(), vec![2], vec![11, 11, 99])
        ]
    );
    model::check("o2_pure_memory_two_branches", &body, &analysis);
    assert_eq!(
        model::paths(),
        BTreeSet::from([
            "a0r0L0;".to_string(),
            "a0u0u0r0L0;".to_string(),
            "a0u0u0u0r0L0;".to_string(),
        ]),
        "the path through the arm and the empty second arm (`a0u0u0r0L0;`) releases the block by \
         the owner at the exit, with no site between"
    );
}

/// A8 (AZ-0145, TYPES-20): the site of an owner whose last use precedes a
/// statement that may fail lies at the entry of that statement, and the
/// analysis names that statement: the release runs before it, so the error
/// edge of the statement finds the block released already.
#[test]
fn a_last_use_before_a_statement_that_may_fail_is_released_before_it() {
    use azro_ownership::{BodyBuilder, LocalKind, Operand, Position, analyze};
    let at = Position::new(2, 5);
    let division = Position::new(3, 18);
    let mut builder = BodyBuilder::new("hold", "probe.azro");
    let a = builder.local("a", LocalKind::Owner, at);
    builder.raising_init(BodyBuilder::place(a), at);
    builder.read(BodyBuilder::place(a), Position::new(3, 13));
    builder.call("division", Vec::new(), true, division);
    builder.return_(Operand::None, Position::new(3, 5));
    let body = builder.finish(Position::new(4, 1));
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("probe.azro"));
    assert_eq!(analysis.last_use_releases.len(), 1);
    assert_eq!(analysis.last_use_releases[0].before_raise, Some(division));
    assert!(
        analysis
            .cleanup_of(azro_ownership::ExitKind::ErrorBlock)
            .is_empty()
    );
    assert!(analysis.drop_flags.is_empty());
    // A site that follows a last use before a statement that cannot fail
    // names no operation.
    let mut builder = BodyBuilder::new("hold", "probe.azro");
    let a = builder.local("a", LocalKind::Owner, at);
    builder.raising_init(BodyBuilder::place(a), at);
    builder.read(BodyBuilder::place(a), Position::new(3, 13));
    builder.return_(Operand::None, Position::new(3, 5));
    let analysis = analyze(&builder.finish(Position::new(4, 1)));
    assert_eq!(analysis.last_use_releases.len(), 1);
    assert_eq!(analysis.last_use_releases[0].before_raise, None);
}

/// A8 (AZ-0145; C1 of the review VERIFY-64): the last use of an owner lies
/// in one block of the body and a statement that may fail in a block its
/// terminator reaches (a conditional expression or a short-circuit operand of
/// the statement of the last use). The site lies at the entry of the
/// terminator of the block of the last use: the owner is dead on every path
/// that terminator leads to, and the release precedes the error edge of the
/// statement. Without the statement that may fail the site stays right after
/// the last use, and a path that defines the owner ends the search there.
#[test]
fn a_last_use_before_a_statement_that_may_fail_of_another_block_is_released_at_the_end_of_its_block()
 {
    use azro_ownership::{BodyBuilder, LocalKind, Operand, Position, analyze};
    let at = Position::new(2, 5);
    let read = Position::new(3, 13);
    let header = Position::new(3, 20);
    let branch = Position::new(3, 18);
    let division = Position::new(3, 24);
    let body = |then: &dyn Fn(&mut BodyBuilder), otherwise: &dyn Fn(&mut BodyBuilder)| {
        let mut builder = BodyBuilder::new("hold", "probe.azro");
        let a = builder.local("a", LocalKind::Owner, at);
        let c = builder.parameter("c", LocalKind::Copy, at);
        builder.raising_init(BodyBuilder::place(a), at);
        builder.read(BodyBuilder::place(a), read);
        builder.read(BodyBuilder::place(c), header);
        builder.if_else(c, branch, then, otherwise);
        builder.return_(Operand::None, Position::new(3, 5));
        builder.finish(Position::new(4, 1))
    };
    let divide = |builder: &mut BodyBuilder| {
        builder.call("division", Vec::new(), true, division);
    };
    let rebind = |builder: &mut BodyBuilder| {
        let a = LocalId(0);
        builder.raising_init(BodyBuilder::place(a), division);
    };
    let nothing = |_builder: &mut BodyBuilder| {};
    // `own a = alloc; let t = *a; return t + (4 // c if c else 1)`: the
    // division lies in a block the branch of the block of the last use
    // reaches; the release moves to the entry of that branch.
    let analysis = analyze(&body(&divide, &nothing));
    assert!(analysis.is_accepted(), "{}", analysis.render("probe.azro"));
    assert_eq!(analysis.last_use_releases.len(), 1);
    let site = &analysis.last_use_releases[0];
    assert!(site.at_terminator, "{site:?}");
    assert_eq!(site.before_raise, None);
    assert_eq!(site.point, pt(0, 3), "{site:?}");
    assert_eq!(site.position, read);
    assert_eq!(site.mode, ReleaseMode::Always);
    // The owner is released before the error edge of the division and holds
    // nothing on the error edge of its own allocation: no rung, no flag.
    assert!(analysis.cleanup_of(ExitKind::ErrorBlock).is_empty());
    assert!(analysis.drop_flags.is_empty());
    // The twin without the statement that may fail: the site follows the
    // last use.
    let analysis = analyze(&body(&nothing, &nothing));
    let analysis_sites = sites(&analysis);
    assert_eq!(
        analysis_sites,
        vec![("a".to_string(), pt(0, 2), 3, ReleaseMode::Always)]
    );
    assert!(!analysis.last_use_releases[0].at_terminator);
    // A path that defines the owner ends the search: with the rebind alone
    // the first block stays released after its last use (the second is
    // released after the rebind, which no statement reads); the division on
    // the other path moves the first site to the branch again.
    let analysis = analyze(&body(&rebind, &nothing));
    assert_eq!(
        sites(&analysis),
        vec![
            ("a".to_string(), pt(0, 2), 3, ReleaseMode::Always),
            ("a".to_string(), pt(1, 1), 3, ReleaseMode::Always),
        ]
    );
    assert!(!analysis.last_use_releases[0].at_terminator);
    let analysis = analyze(&body(&rebind, &divide));
    assert_eq!(
        sites(&analysis),
        vec![
            ("a".to_string(), pt(0, 3), 3, ReleaseMode::Always),
            ("a".to_string(), pt(1, 1), 3, ReleaseMode::Always),
        ]
    );
    assert!(analysis.last_use_releases[0].at_terminator);
    assert!(!analysis.last_use_releases[1].at_terminator);
}

/// AZ-0145 (BACKEND-75; F1 of the findings of BACKEND-73): the last use of
/// an owner lies inside the statement that defines it again, `a = alloc
/// int(*a)`. In the body the read of the old block precedes the `Init` of
/// the new one, and the site of the old block stands at the entry of that
/// `Init`: the `at` point of the defining statement, with the position of
/// the read. The `Init` defines the owner, so the site names no operation
/// that may fail (`before_raise` is `None`); the second pass treats the site
/// as a move out, so the `Init` publishes no assignment release and the
/// ladder of the error edge of the allocation names nothing: the old block
/// is released before the service R20 is called. The plan of the lowering
/// places that release before the instruction of the allocation, after the
/// read (`crates/azro-codegen/tests/release_plan.rs`).
#[test]
fn a_last_use_inside_the_statement_that_defines_the_owner_stands_at_its_entry() {
    use azro_ownership::{BodyBuilder, LocalKind, Operand, Point, Position, analyze};
    let at = Position::new(2, 5);
    let statement = Position::new(3, 5);
    let read = Position::new(3, 19);
    let mut builder = BodyBuilder::new("hold", "probe.azro");
    let a = builder.local("a", LocalKind::Owner, at);
    builder.raising_init(BodyBuilder::place(a), at);
    builder.read(BodyBuilder::place(a), read);
    builder.raising_init(BodyBuilder::place(a), statement);
    builder.read(BodyBuilder::place(a), Position::new(4, 13));
    builder.return_(Operand::None, Position::new(4, 5));
    let body = builder.finish(Position::new(5, 1));
    assert_eq!(
        body.blocks[0].statements[2].kind,
        StatementKind::Init {
            target: BodyBuilder::place(a),
            can_fail: true
        }
    );
    let analysis = analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("probe.azro"));
    // The body: `Init` (0), `Read` (1), `Init` (2), `Read` (3), the
    // terminator (4). Two sites: the old block at the entry of the `Init`
    // that replaces it, the new one at the entry of the terminator, after
    // the read of `return`.
    assert_eq!(analysis.last_use_releases.len(), 2, "{analysis:?}");
    let site = &analysis.last_use_releases[0];
    assert_eq!((site.local, site.place.as_str()), (a, "a"), "{site:?}");
    assert_eq!(site.point, Point::new(BlockId(0), 2), "{site:?}");
    assert_eq!(site.position, read, "{site:?}");
    assert_eq!(site.before_raise, None, "{site:?}");
    assert_eq!(site.mode, ReleaseMode::Always, "{site:?}");
    assert_eq!(
        analysis.last_use_releases[1].point,
        Point::new(BlockId(0), 4),
        "{:?}",
        analysis.last_use_releases[1]
    );
    // One release of the old block: no assignment release for the `Init`
    // and no rung of the ladder for the error edge of its allocation.
    assert!(analysis.implicit_releases.is_empty(), "{analysis:?}");
    assert!(
        analysis
            .cleanup_of(azro_ownership::ExitKind::ErrorBlock)
            .is_empty()
    );
    assert!(analysis.drop_flags.is_empty(), "{analysis:?}");

    // The shape whose statement reads another local after the owner: the
    // site follows the read of the owner alone, at the entry of the next
    // statement of the body, inside the same source statement.
    let mut builder = BodyBuilder::new("hold", "probe.azro");
    let c = builder.parameter("c", LocalKind::Copy, Position::new(1, 9));
    let a = builder.local("a", LocalKind::Owner, at);
    builder.raising_init(BodyBuilder::place(a), at);
    builder.read(BodyBuilder::place(a), read);
    builder.read(BodyBuilder::place(c), Position::new(3, 24));
    builder.raising_init(BodyBuilder::place(a), statement);
    builder.read(BodyBuilder::place(a), Position::new(4, 13));
    builder.return_(Operand::None, Position::new(4, 5));
    let analysis = analyze(&builder.finish(Position::new(5, 1)));
    assert!(analysis.is_accepted(), "{}", analysis.render("probe.azro"));
    assert_eq!(analysis.last_use_releases.len(), 2, "{analysis:?}");
    assert_eq!(
        analysis.last_use_releases[0].point,
        Point::new(BlockId(0), 2),
        "{:?}",
        analysis.last_use_releases[0]
    );
    assert_eq!(analysis.last_use_releases[0].position, read);
    assert!(analysis.implicit_releases.is_empty(), "{analysis:?}");
}
