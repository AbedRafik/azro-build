//! The error edges of a division and of a modulo inside a `mem explicit`
//! function, recorded by the translation (AZ-0145, section 3.6, rule 8; V2 of
//! the review VERIFY-57): `/`, `//` and `%` lower to a row that tests its
//! divisor and raises, so an owner held across one of them is released by the
//! ladder of the block of error handling when it fails. Before the event
//! `Division` of `translate.rs`, the ownership body held no statement that may
//! fail at the division: the analysis published no error edge for it and the
//! ladder did not name the owner, and the lowering, whose block of the raise
//! returned without entering the block of error handling, leaked it (status 1
//! and 0 releases for `? hold(0)`; the native test is
//! `an_owner_held_across_a_self_tested_division_is_released_once` of
//! `azro-codegen`).
//!
//! The terminators `ret_err` and `raise` (the item 3 of the brief of
//! BACKEND-70): the translation emits `ret_err` in the block of error handling
//! alone, where the ladder runs before it, and `raise` nowhere. The lowering
//! refuses both elsewhere in a `mem explicit` function
//! (`explicit_refuses_raising_terminator.rs` of `azro-codegen`).

use azro_ir::Terminator;
use azro_ownership::{ExitKind, Position, ReleaseMode};
use azro_parser::parse;
use azro_verify_pipeline::{ExplicitFunction, translate_module_with_ownership};

/// The divisions of the language on a divisor the caller may make zero: the
/// integer true division (`itrue_div`, whose divisor the lowering tests
/// itself), the integer floor division and modulo (R5 and R6), and the float
/// division, floor division and modulo (`fdiv`, `ffloor_div` and `fmod`,
/// self-tested; a float operand makes the operation one on floats).
const DIVISIONS: &[&str] = &["4 / c", "4 // c", "4 % c", "4.0 / c", "4.0 // c", "4.0 % c"];

/// `fn hold(c: int) mem explicit -> int`: an owner allocated on line 3, held
/// across the division of line 4 and read on line 5 (lines 5, 6 and 7 of the
/// file, after the two lines of [`BOOM`] and the blank one).
fn holding(division: &str) -> String {
    format!(
        "fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
         let t = {division}\n    return *a\n\n"
    )
}

/// The function that may fail: `1 // 0` raises on the path `x` is 0.
const BOOM: &str = "fn boom(x: int) -> int:\n    return 1 // x\n\n";

/// The other shapes of an explicit function that raise: a call, a print, an
/// allocation, a rebinding under a condition, a `return` in an arm.
const RAISING: &[&str] = &[
    "fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
     let t = boom(c)\n    return *a + t\n\n",
    "fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    print(c)\n    \
     return *a\n\n",
    "fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
     own b = alloc int(2)\n    return *a + *b\n\n",
    "fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
     if c != 0:\n        a = alloc int(2)\n    return *a\n\n",
    "fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
     if c != 0:\n        return *a\n    return 1\n\n",
];

/// The analysis the translation publishes for `hold`: the function is
/// admitted (no diagnostic).
fn analysis(hold: &str) -> ExplicitFunction {
    let source = format!("{BOOM}{hold}? hold(1)\n");
    let module = parse(&source).expect("the source parses");
    let mut translated = translate_module_with_ownership(&module, "division_edges", &source)
        .unwrap_or_else(|error| panic!("does not translate: {error:?}"));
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

/// The places the ladder releases, with their mode, in its order.
fn rungs(explicit: &ExplicitFunction) -> Vec<(&str, ReleaseMode)> {
    let mut ladders = explicit
        .analysis
        .cleanup
        .iter()
        .filter(|cleanup| cleanup.exit == ExitKind::ErrorBlock);
    let ladder = ladders.next().expect("the ladder is published");
    assert!(ladders.next().is_none(), "{:?}", explicit.analysis.cleanup);
    ladder
        .actions
        .iter()
        .map(|action| (action.place.as_str(), action.mode))
        .collect()
}

/// The position of the ladder of `explicit`: the one of the last statement
/// that may fail.
fn ladder_position(explicit: &ExplicitFunction) -> Position {
    explicit
        .analysis
        .cleanup
        .iter()
        .find(|cleanup| cleanup.exit == ExitKind::ErrorBlock)
        .expect("the ladder is published")
        .position
}

#[test]
fn an_owner_held_across_a_division_is_released_by_the_ladder() {
    for division in DIVISIONS {
        let explicit = analysis(&holding(division));
        // The statement that may fail is the division of line 6: the ladder
        // is recorded for the last error edge, which leaves from it.
        assert_eq!(
            ladder_position(&explicit),
            Position {
                line: 6,
                column: 13
            },
            "{division}: {:?}",
            explicit.analysis.cleanup
        );
        // `a` holds nothing on the error edge of its own allocation: the one
        // rung is under its drop flag.
        assert_eq!(
            rungs(&explicit),
            vec![("a", ReleaseMode::IfFlag(0))],
            "{division}"
        );
        let flag = &explicit.analysis.drop_flags[0];
        assert_eq!(flag.place, "a", "{division}");
        // Set by the allocation of line 5 alone; cleared by the read of line
        // 7, the last use of `a` in the `return`.
        assert_eq!(
            flag.set_at,
            vec![Position { line: 5, column: 5 }],
            "{division}: {flag:?}"
        );
        assert!(
            flag.clear_at.contains(&Position {
                line: 7,
                column: 13
            }),
            "{division}: {flag:?}"
        );
    }
}

#[test]
fn an_owner_released_before_the_division_is_absent_from_the_ladder() {
    // The last use of `a` is the read of line 4, before the division of
    // line 5: released at its site, the owner is not named by the ladder,
    // which publishes nothing at all.
    let source = "fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
                  let t = *a\n    let u = 4 / c\n    return t\n\n";
    let module = parse(source).expect("the source parses");
    let mut translated =
        translate_module_with_ownership(&module, "division_edges", source).expect("translates");
    let explicit = translated
        .explicit
        .remove("hold")
        .expect("`hold` is published");
    assert!(
        explicit
            .analysis
            .cleanup
            .iter()
            .all(|cleanup| cleanup.exit != ExitKind::ErrorBlock),
        "{:?}",
        explicit.analysis.cleanup
    );
    assert!(explicit.analysis.drop_flags.is_empty());
}

#[test]
fn an_augmented_division_gives_its_error_edge_too() {
    // `t /= c` (line 3) reads `t`, divides and writes `t`: the statement may
    // fail, and the ladder is recorded for it.
    let source = "fn hold(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    \
                  let t = 4\n    t /= c\n    return *a\n\n";
    let module = parse(source).expect("the source parses");
    let mut translated =
        translate_module_with_ownership(&module, "division_edges", source).expect("translates");
    let explicit = translated
        .explicit
        .remove("hold")
        .expect("`hold` is published");
    assert_eq!(
        ladder_position(&explicit),
        Position { line: 4, column: 5 },
        "{:?}",
        explicit.analysis.cleanup
    );
    assert_eq!(rungs(&explicit), vec![("a", ReleaseMode::IfFlag(0))]);
}

/// A translated `mem explicit` function holds `ret_err` in its block of
/// error handling alone, which is bare, and no `raise` terminator: the
/// lowering refuses both elsewhere in such a function, and no translated
/// program meets that refusal.
#[test]
fn a_translated_explicit_function_holds_ret_err_in_its_error_block_alone() {
    let mut holds: Vec<String> = DIVISIONS.iter().map(|division| holding(division)).collect();
    holds.extend(RAISING.iter().map(|hold| (*hold).to_owned()));
    for hold in &holds {
        let source = format!("{BOOM}{hold}? hold(1)\n");
        let module = parse(&source).expect("the source parses");
        let translated = translate_module_with_ownership(&module, "division_edges", &source)
            .unwrap_or_else(|error| panic!("does not translate: {error:?}"));
        let function = translated
            .module
            .functions
            .iter()
            .find(|f| f.name.as_str() == "hold")
            .expect("`hold` is in the module");
        let mut error_blocks = 0;
        for block in &function.blocks {
            assert!(
                !matches!(block.term, Terminator::Raise { .. }),
                "{hold}: a `raise` terminator in {}",
                block.label
            );
            if block.term == Terminator::RetErr {
                assert_eq!(block.label.as_str(), "err", "{hold}");
                assert!(block.params.is_empty() && block.instrs.is_empty(), "{hold}");
                error_blocks += 1;
            }
        }
        assert_eq!(error_blocks, 1, "{hold}: one block of error handling");
    }
}
