//! The ownership facts of a call, of an allocation and of a print recorded by
//! the translation (AZ-0145, slices 3 and 4; F1 and F2 of the findings of
//! BACKEND-66, F3 and the condition 3 of VERIFY-50): a function marked
//! `mem explicit` that holds an owner across a statement that may fail
//! publishes, from its source text alone, the error edge of that statement
//! and the ladder of the block of error handling that releases every owner
//! it holds there. Before the events `Call`, the raising `Init` and `Print`
//! of `translate.rs`, the translation recorded none of them in the ownership
//! body and these sources published no cleanup and no ladder: the owner
//! leaked on the failure.

use azro_ownership::{Cleanup, ExitKind, Position, ReleaseMode};
use azro_parser::parse;
use azro_verify_pipeline::{ExplicitFunction, TranslateError, translate_module_with_ownership};

/// The function that may fail: `1 // 0` raises on the path `x` is 0.
const BOOM: &str = "fn boom(x: int) -> int:\n    return 1 // x\n\n";

/// Two owners held across a call that may fail.
const TWO_OWNERS: &str = "fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
                          own b = alloc int(2)\n    let t = boom(c)\n    \
                          return *a + *b + t\n\n";
/// A path acquired after the first call that may fail.
const LATE_PATH: &str = "fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
                         let u = boom(c)\n    own b = alloc int(2)\n    let v = boom(1 - c)\n    \
                         return *a + *b + u + v\n\n";
/// An owner released at its last use before the call.
const EARLY_LAST_USE: &str = "fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
                              let t = *a\n    own b = alloc int(2)\n    let v = boom(c)\n    \
                              return t + *b + v\n\n";
/// A call in a function of the explicit domain that holds no owner across
/// it: no ladder, and the function is admitted.
const NO_OWNER_ACROSS: &str =
    "fn hold(c: int) mem explicit -> int:\n    let t = boom(c)\n    return t\n\n";
/// An owner held across a print.
const ACROSS_A_PRINT: &str = "fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
                              print(c)\n    return *a\n\n";
/// An owner held across the allocation of another.
const ACROSS_AN_ALLOCATION: &str = "fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
     own b = alloc int(2)\n    return *a + *b\n\n";
/// An owner rebound by an allocation: no owner is held across it.
const REBOUND: &str = "fn hold(c: int) mem explicit -> int:\n    own b = alloc int(1)\n    \
                       b = alloc int(2)\n    return *b\n\n";
/// An owner held across a call that may fail, then rebound under a condition
/// by an allocation and read after: the ladder releases it under its drop
/// flag (it holds nothing on the error edges of the two allocations), and
/// the assignment release of the old block is unconditional, since every path
/// that reaches the assignment holds it. That release must clear the flag:
/// the ladder runs on the error edge of that assignment too, where the old
/// block is released already.
const REBOUND_UNDER_A_FLAG: &str = "fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
                                    let t = boom(c)\n    if c != 0\n        a = alloc int(2)\n    \
                                    return *a + t\n\n";

/// The analysis the translation publishes for `hold` of `BOOM` followed by
/// `hold`: the function is admitted (no diagnostic).
fn analysis(hold: &str) -> ExplicitFunction {
    let source = format!("{BOOM}{hold}? hold(1)\n");
    let module = parse(&source).expect("the source parses");
    let mut translated = translate_module_with_ownership(&module, "ownership_call", &source)
        .unwrap_or_else(|error| panic!("does not translate: {error:?}"));
    assert!(
        translated
            .module
            .functions
            .iter()
            .any(|f| f.name.as_str() == "boom"),
        "the callee is in the module"
    );
    let publication = translated
        .explicit
        .remove("hold")
        .expect("`hold` is published");
    assert!(
        publication.analysis.diagnostics.is_empty(),
        "{:?}",
        publication.analysis.diagnostics
    );
    publication
}

/// The cleanup of the exit `ErrorBlock` of `analysis`: the ladder, one.
fn ladder(explicit: &ExplicitFunction) -> &Cleanup {
    let mut ladders = explicit
        .analysis
        .cleanup
        .iter()
        .filter(|cleanup| cleanup.exit == ExitKind::ErrorBlock);
    let ladder = ladders.next().expect("the ladder is published");
    assert!(ladders.next().is_none(), "{:?}", explicit.analysis.cleanup);
    ladder
}

/// The places the ladder releases, with their mode, in its order.
fn rungs(ladder: &Cleanup) -> Vec<(&str, ReleaseMode)> {
    ladder
        .actions
        .iter()
        .map(|action| (action.place.as_str(), action.mode))
        .collect()
}

/// Whether `mode` releases under a drop flag.
fn under_a_flag(mode: ReleaseMode) -> bool {
    matches!(mode, ReleaseMode::IfFlag(_))
}

#[test]
fn two_owners_held_across_the_call_are_released_by_the_ladder() {
    let explicit = analysis(TWO_OWNERS);
    let ladder = ladder(&explicit);
    // The position of the call: the statement of line 7 holds it.
    assert_eq!(ladder.position.line, 7, "{ladder:?}");
    assert!(
        explicit
            .statements
            .iter()
            .any(|statement| statement.contains(ladder.position)),
        "the position of the ladder lies in a statement: {ladder:?}"
    );
    assert_eq!(ladder.point.index, 0, "{ladder:?}");
    let mut rungs = rungs(ladder);
    rungs.sort_by(|a, b| a.0.cmp(b.0));
    // Both under their flag (AZ-0145, the error edges of an allocation): on
    // the error edge of its own first allocation each owner holds nothing.
    assert_eq!(rungs.len(), 2, "{rungs:?}");
    assert!(
        rungs.iter().all(|(_, mode)| under_a_flag(*mode)),
        "{rungs:?}"
    );
    assert_eq!(
        rungs.iter().map(|(place, _)| *place).collect::<Vec<_>>(),
        ["a", "b"]
    );
    let mut sites: Vec<(&str, usize)> = explicit
        .analysis
        .last_use_releases
        .iter()
        .map(|site| (site.place.as_str(), site.position.line))
        .collect();
    sites.sort_unstable();
    assert_eq!(sites, vec![("a", 8), ("b", 8)]);
    assert_eq!(
        explicit.analysis.drop_flags.len(),
        2,
        "{:?}",
        explicit.analysis.drop_flags
    );
}

#[test]
fn a_path_acquired_after_a_call_is_released_under_its_flag() {
    let explicit = analysis(LATE_PATH);
    let ladder = ladder(&explicit);
    // The ladder is recorded for the last statement that may fail, the
    // second call, and releases both owners under their drop flags.
    assert_eq!(ladder.position.line, 8, "{ladder:?}");
    let mut rungs = rungs(ladder);
    rungs.sort_by(|a, b| a.0.cmp(b.0));
    assert_eq!(rungs.len(), 2, "{rungs:?}");
    assert!(
        rungs.iter().all(|(_, mode)| under_a_flag(*mode)),
        "{rungs:?}"
    );
    let b = explicit
        .analysis
        .drop_flags
        .iter()
        .find(|flag| flag.place == "b")
        .expect("the flag of `b`");
    assert_eq!(b.set_at, vec![Position { line: 7, column: 5 }], "{b:?}");
    assert!(
        b.clear_at.contains(&Position {
            line: 9,
            column: 18
        }),
        "cleared by its last use in the `return`: {b:?}"
    );
}

#[test]
fn an_owner_released_before_the_call_is_absent_from_the_ladder() {
    let explicit = analysis(EARLY_LAST_USE);
    let ladder = ladder(&explicit);
    assert_eq!(rungs(ladder).len(), 1, "{:?}", rungs(ladder));
    assert_eq!(rungs(ladder)[0].0, "b");
    assert!(under_a_flag(rungs(ladder)[0].1), "{:?}", rungs(ladder));
    // `a` is released at its last use, before the call of line 8.
    let a = explicit
        .analysis
        .last_use_releases
        .iter()
        .find(|site| site.place == "a")
        .expect("the site of `a`");
    assert_eq!(a.position.line, 6);
}

#[test]
fn a_call_that_holds_no_owner_publishes_no_ladder() {
    let explicit = analysis(NO_OWNER_ACROSS);
    assert!(
        explicit
            .analysis
            .cleanup
            .iter()
            .all(|cleanup| cleanup.exit != ExitKind::ErrorBlock),
        "{:?}",
        explicit.analysis.cleanup
    );
    assert!(explicit.analysis.last_use_releases.is_empty());
}

#[test]
fn an_owner_held_across_a_print_is_released_by_the_ladder() {
    let explicit = analysis(ACROSS_A_PRINT);
    let ladder = ladder(&explicit);
    // The print of line 6 is the statement that may fail.
    assert_eq!(ladder.position.line, 6, "{ladder:?}");
    assert_eq!(rungs(ladder).len(), 1, "{:?}", rungs(ladder));
    assert_eq!(rungs(ladder)[0].0, "a");
    // `a` holds nothing on the error edge of its own allocation: under its
    // flag.
    assert!(under_a_flag(rungs(ladder)[0].1), "{:?}", rungs(ladder));
}

#[test]
fn an_owner_held_across_an_allocation_is_released_by_the_ladder() {
    let explicit = analysis(ACROSS_AN_ALLOCATION);
    let ladder = ladder(&explicit);
    // The allocation of `b`, line 6.
    assert_eq!(ladder.position.line, 6, "{ladder:?}");
    assert_eq!(rungs(ladder).len(), 1, "{:?}", rungs(ladder));
    assert_eq!(
        rungs(ladder)[0].0,
        "a",
        "`b` holds nothing on the edge of its own allocation"
    );
    assert!(under_a_flag(rungs(ladder)[0].1), "{:?}", rungs(ladder));
}

#[test]
fn an_owner_rebound_by_an_allocation_names_no_rung() {
    let explicit = analysis(REBOUND);
    assert!(
        explicit
            .analysis
            .cleanup
            .iter()
            .all(|cleanup| cleanup.exit != ExitKind::ErrorBlock),
        "{:?}",
        explicit.analysis.cleanup
    );
}

#[test]
fn the_assignment_release_of_an_owner_under_a_flag_clears_its_flag() {
    let explicit = analysis(REBOUND_UNDER_A_FLAG);
    let ladder = ladder(&explicit);
    let rungs = rungs(ladder);
    // One rung, `a`, under its flag: it holds its block on the error edge of
    // the call (line 6) alone, and nothing on those of the allocations.
    assert_eq!(rungs.len(), 1, "{rungs:?}");
    assert_eq!(rungs[0].0, "a");
    assert!(under_a_flag(rungs[0].1), "{rungs:?}");
    assert_eq!(ladder.position.line, 8, "{ladder:?}");
    let flag = &explicit.analysis.drop_flags[0];
    assert_eq!(flag.place, "a", "{flag:?}");
    // The assignment release of line 8 (`a = alloc int(2)`) is unconditional
    // and clears the flag: on the error edge of that allocation the old block
    // is released already, and the ladder reads the flag clear there.
    let assignment = explicit
        .analysis
        .implicit_releases
        .iter()
        .find(|release| release.position.line == 8)
        .unwrap_or_else(|| {
            panic!(
                "the assignment release of `a`: {:?}",
                explicit.analysis.implicit_releases
            )
        });
    assert_eq!(assignment.place, "a", "{assignment:?}");
    assert_eq!(assignment.mode, ReleaseMode::Always, "{assignment:?}");
    assert!(flag.clear_at.contains(&assignment.position), "{flag:?}");
    // The flag is set again after the assignment succeeds, and cleared by the
    // read of the `return`.
    assert_eq!(
        flag.set_at,
        vec![
            Position { line: 5, column: 5 },
            Position { line: 8, column: 9 }
        ],
        "{flag:?}"
    );
    assert!(
        flag.clear_at.contains(&Position {
            line: 9,
            column: 13
        }),
        "{flag:?}"
    );
}

#[test]
fn an_owner_is_still_no_argument_of_a_call() {
    // AZ-0145, section 3.6, rule 4: refused by the translation, before the
    // analysis; the call event is not recorded for it.
    let source = format!(
        "{BOOM}{}",
        "fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
         let t = boom(a)\n    return t + *a\n\n"
    );
    let module = parse(&source).expect("the source parses");
    let error = translate_module_with_ownership(&module, "ownership_call", &source)
        .expect_err("an owner is no argument");
    let TranslateError::Outside(diagnostics) = error else {
        panic!("expected a refusal of the translation, got {error:?}");
    };
    assert!(
        diagnostics.iter().any(|diagnostic| diagnostic
            .message
            .contains("does not cross a function boundary")),
        "{diagnostics:?}"
    );
}
