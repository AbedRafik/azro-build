//! Whether the source language can write the shape of the observation O2 of
//! the review VERIFY-35 (AZ-0147): a handle owner whose leaves all moved out
//! on one arm of a branch, `if c { x = move rec.a; y = move rec.b }; g()!;
//! return`, whose block leaks on that arm.
//!
//! It cannot (2026-12-30, build `main` at `936226e`). The shape needs four
//! things and the front end refuses each before the ownership analysis runs:
//! a move out of a leaf of an owner (`move` is no word of the language and a
//! field access is outside the subset), an owner with leaves (an explicit
//! block holds one value of `int` or `float`), a call that may fail (`!` is
//! no character of the lexer) and an owner of a handle (no form declares
//! one: every owner the translation declares is released like an owner of
//! pure memory). The repair of O2 in `azro-ownership` is therefore defensive:
//! no program of today reaches the analysis with that shape. The day a slice
//! admits one of the four, the test that binds it here turns red and names
//! the slice that makes the repair reachable.

use azro_ownership::ReleaseMode;
use azro_parser::parse;
use azro_verify_pipeline::{ExplicitFunction, TranslateError, translate_module_with_ownership};

/// The shape of O2 as the review wrote it, in the syntax of the domain.
const SHAPE: &str = "fn f(c: int) mem explicit -> int:\n    own rec = alloc int(1)\n    let x = 0\n    \
                     let y = 0\n    if c != 0\n        x = move rec.a\n        y = move rec.b\n    \
                     g()!\n    return 0\n";

/// The shape without the call that may fail.
const MOVES: &str = "fn f(c: int) mem explicit -> int:\n    own rec = alloc int(1)\n    let x = 0\n    \
                     let y = 0\n    if c != 0\n        x = move rec.a\n        y = move rec.b\n    \
                     return 0\n";

/// The shape with one move alone and no call that may fail.
const MOVE: &str = "fn f(c: int) mem explicit -> int:\n    own rec = alloc int(1)\n    let x = 0\n    \
                    if c != 0\n        x = move rec.a\n    return 0\n";

/// The shape with the leaves read instead of moved.
const LEAVES: &str = "fn f(c: int) mem explicit -> int:\n    own rec = alloc int(1)\n    let x = 0\n    \
                      let y = 0\n    if c != 0\n        x = rec.a\n        y = rec.b\n    \
                      return 0\n";

/// An owner of an aggregate, the only way a block would have leaves.
const AGGREGATE: &str =
    "fn f() mem explicit -> int:\n    own rec = alloc Point(1, 2)\n    return 0\n";

/// An owner of a handle.
const ROOTED: &str = "fn f() mem explicit -> int:\n    let h = rooted<int>(1)\n    return 0\n";

/// Two owners released on one arm of a branch: the nearest form the source
/// writes. Each owner is a block of its own, and the exit releases each one
/// under its flag.
const TWO_OWNERS: &str = "fn f(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
                          own b = alloc int(2)\n    if c != 0\n        release(a)\n        \
                          release(b)\n    return 0\n";

/// Two owners dead before the return of the function.
const LAST_USE: &str = "fn f() mem explicit -> int:\n    own a = alloc int(1)\n    \
                        own b = alloc int(2)\n    let t = *a + *b\n    return t\n";

/// What the front end says of `source`: the error of the lexer or of the
/// parser, the first diagnostic of the translation with its position and
/// the number of diagnostics, or the analysis the translation publishes for
/// the function `f`.
fn verdict(source: &str) -> Result<ExplicitFunction, String> {
    let module = parse(source).map_err(|error| format!("{error}"))?;
    match translate_module_with_ownership(&module, "shape", source) {
        Ok(mut translated) => Ok(translated
            .explicit
            .remove("f")
            .expect("a function `f` of the explicit domain")),
        Err(TranslateError::Outside(diagnostics)) => {
            let first = &diagnostics[0];
            Err(format!(
                "{} at {}:{} ({} diagnostic{})",
                first.message,
                first.line,
                first.column,
                diagnostics.len(),
                if diagnostics.len() == 1 { "" } else { "s" }
            ))
        }
        Err(TranslateError::Ownership(refusal)) => {
            panic!("an ownership refusal: {:?}", refusal.describe())
        }
    }
}

/// Refused before the analysis, with a message that contains `rule`.
fn refused_before_the_analysis(source: &str, rule: &str) {
    let verdict = verdict(source).expect_err("the front end refuses the shape");
    assert!(verdict.contains(rule), "{source:?}: {verdict}");
}

#[test]
fn the_shape_of_o2_is_refused_by_the_front_end_before_the_analysis() {
    // The call that may fail: `!` is no character of the lexer.
    refused_before_the_analysis(SHAPE, "lex error: 8:9: unexpected character `!`");
    // The move out of a leaf: `move` names nothing. The translation stops
    // at the first construct outside the subset of a function, so the first
    // move alone is reported, at 6:13 (the `move` of the sixth line); the
    // second, on the seventh, is not reached (F-T17-4 of TYPES-17: one of
    // two identical diagnostics, by design). A single move is reported at
    // its own line.
    refused_before_the_analysis(
        MOVES,
        "`move`, which is neither a parameter nor a local of the function at 6:13 (1 diagnostic)",
    );
    refused_before_the_analysis(
        MOVE,
        "`move`, which is neither a parameter nor a local of the function at 5:13 (1 diagnostic)",
    );
    // The leaf itself: a field access is outside the subset.
    refused_before_the_analysis(LEAVES, "a field access at 6:13 (1 diagnostic)");
    // An owner with leaves: an explicit block holds one value.
    refused_before_the_analysis(AGGREGATE, "parse error: 2:28");
    // An owner of a handle: no form declares one.
    refused_before_the_analysis(ROOTED, "parse error: 2:23");
}

/// The names of every place the four tables of the releases name.
fn named_places(analysis: &azro_ownership::Analysis) -> Vec<String> {
    let mut names = Vec::new();
    names.extend(
        analysis
            .last_use_releases
            .iter()
            .map(|site| site.place.clone()),
    );
    names.extend(analysis.drop_flags.iter().map(|flag| flag.place.clone()));
    names.extend(
        analysis
            .implicit_releases
            .iter()
            .map(|release| release.place.clone()),
    );
    names.extend(analysis.cleanup.iter().flat_map(|cleanup| {
        cleanup
            .actions
            .iter()
            .map(|action| action.place.clone())
            .collect::<Vec<_>>()
    }));
    names
}

#[test]
fn every_owner_the_source_declares_is_an_owner_of_pure_memory_without_a_leaf() {
    // Two owners released on one arm of a branch: the nearest form the
    // source writes. Each owner is a block of its own, and the exit releases
    // each one under the flag that its release cleared.
    let analysis = &verdict(TWO_OWNERS)
        .expect("the nearest form translates")
        .analysis;
    assert!(analysis.is_accepted(), "{}", analysis.render("shape.az"));
    assert!(analysis.last_use_releases.is_empty());
    // The allocations raise too (AZ-0145): the ladder of the block of error
    // handling is published beside the exit; the return is the one read here.
    let exits: Vec<_> = analysis
        .cleanup
        .iter()
        .filter(|cleanup| cleanup.exit != azro_ownership::ExitKind::ErrorBlock)
        .collect();
    assert_eq!(exits.len(), 1);
    assert_eq!(
        (
            exits[0].actions[0].place.as_str(),
            exits[0].actions[0].mode,
            exits[0].actions[1].place.as_str(),
            exits[0].actions[1].mode
        ),
        ("b", ReleaseMode::IfFlag(0), "a", ReleaseMode::IfFlag(1))
    );

    // Two owners dead before the return: each is released right after its
    // last use and the exit releases nothing. That is the release of an owner
    // of pure memory alone (rule D5); an owner of a handle keeps its release
    // for the exit and has no site.
    let analysis = &verdict(LAST_USE)
        .expect("two owners dead before the return translate")
        .analysis;
    assert!(analysis.is_accepted(), "{}", analysis.render("shape.az"));
    let sites: Vec<(&str, String, ReleaseMode)> = analysis
        .last_use_releases
        .iter()
        .map(|site| (site.place.as_str(), site.position.to_string(), site.mode))
        .collect();
    assert_eq!(
        sites,
        vec![
            ("a", "4:14".to_owned(), ReleaseMode::Always),
            ("b", "4:19".to_owned(), ReleaseMode::Always)
        ]
    );
    // The allocations raise too (AZ-0145): the ladders stay out of the
    // count, as above; no other exit releases anything.
    assert!(
        analysis
            .cleanup
            .iter()
            .all(|cleanup| cleanup.exit == azro_ownership::ExitKind::ErrorBlock),
        "{}",
        analysis.render("shape.az")
    );

    // No table of either publication names a leaf of an owner: no owner the
    // source declares has a part.
    for source in [TWO_OWNERS, LAST_USE] {
        let analysis = verdict(source).expect("translates");
        for name in named_places(&analysis.analysis) {
            assert!(
                !name.contains(['.', '[', '(']),
                "{source:?}: `{name}` is a leaf of an owner"
            );
        }
    }
}
