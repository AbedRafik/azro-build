//! The ownership facts of a call recorded by the translation (AZ-0145, slice
//! 3; F1 and F2 of the findings of BACKEND-66): a function marked
//! `mem explicit` that holds an owner across a call that may fail publishes,
//! from its source text alone, the error edge of the call and the ladder of
//! the block of error handling that releases every owner it holds there.
//! Before the event `Call` of `translate.rs`, the translation recorded no
//! call in the ownership body and these three sources published two last-use
//! sites, no cleanup and no ladder: the owner leaked on the failure.

use azro_ownership::{Cleanup, DropFlag, ExitKind, ReleaseMode};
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
    // The point of the ladder is the entry of the error block, the last
    // block of the body: after the entry block and the block of the return.
    assert_eq!(ladder.point.index, 0, "{ladder:?}");
    let mut rungs = rungs(ladder);
    rungs.sort_by(|a, b| a.0.cmp(b.0));
    assert_eq!(
        rungs,
        vec![("a", ReleaseMode::Always), ("b", ReleaseMode::Always)]
    );
    // The ordinary path releases both at their last use, in the `return`.
    let mut sites: Vec<(&str, usize)> = explicit
        .analysis
        .last_use_releases
        .iter()
        .map(|site| (site.place.as_str(), site.position.line))
        .collect();
    sites.sort_unstable();
    assert_eq!(sites, vec![("a", 8), ("b", 8)]);
    assert!(explicit.analysis.drop_flags.is_empty());
}

#[test]
fn a_path_acquired_after_a_call_is_released_under_its_flag() {
    let explicit = analysis(LATE_PATH);
    let ladder = ladder(&explicit);
    // The ladder is recorded for the last call that may fail, and releases
    // `b` under its drop flag: at the first call `b` holds nothing.
    assert_eq!(ladder.position.line, 8, "{ladder:?}");
    let mut rungs = rungs(ladder);
    rungs.sort_by(|a, b| a.0.cmp(b.0));
    assert_eq!(
        rungs,
        vec![("a", ReleaseMode::Always), ("b", ReleaseMode::IfFlag(0))]
    );
    assert_eq!(
        explicit.analysis.drop_flags,
        vec![DropFlag {
            id: 0,
            local: azro_ownership::LocalId(3),
            place: "b".to_owned(),
            set_at: vec![azro_ownership::Position { line: 7, column: 5 }],
            clear_at: vec![azro_ownership::Position {
                line: 9,
                column: 18
            }],
        }],
        "set by the allocation of `b`, cleared by its last use in the `return`"
    );
}

#[test]
fn an_owner_released_before_the_call_is_absent_from_the_ladder() {
    let explicit = analysis(EARLY_LAST_USE);
    let ladder = ladder(&explicit);
    assert_eq!(rungs(ladder), vec![("b", ReleaseMode::Always)]);
    // `a` is released at its last use, before the call of line 8.
    let a = explicit
        .analysis
        .last_use_releases
        .iter()
        .find(|site| site.place == "a")
        .expect("the site of `a`");
    assert_eq!(a.position.line, 6);
    assert!(explicit.analysis.drop_flags.is_empty());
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
