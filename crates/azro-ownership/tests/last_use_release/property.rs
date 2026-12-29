//! The property of the decision (198) (AZ-0148): over every fixture of the
//! corpus, every action of a cleanup other than the ladder has, in `clear_at`
//! of the drop flag of its path, the position of that cleanup, whatever the
//! mode of the action.
//!
//! The rule was repaired by TYPES-15 (`5d022b7`) and the review VERIFY-35
//! found it true on the corpus by a script; this test binds it. A cleanup of
//! an exit releases a path at its position and the release clears the drop
//! flag of that path, as a last-use site does: an unconditional release
//! takes no flag of its own, so this clear alone stops a later release of
//! the path under its flag (the ladder of the error block, on an edge that
//! does not name the path) from freeing the block a second time.
//!
//! The property is read twice: over the fixtures as they are, and over the
//! same fixtures with every owner as an owner of a handle, which keeps its
//! release for each exit and so gives more exits an action under a flag.
//! The ladder of the block of error handling stays outside the property:
//! its position is that of the last call that may fail, a point of the
//! ordinary path where nothing is released.

use super::*;

/// The fixtures with every owner declared as an owner of a handle
/// (`ReleaseEffect::Exit`).
fn fixtures_as_handle_owners() -> Vec<(&'static str, Body)> {
    fixtures()
        .into_iter()
        .map(|(name, mut body)| {
            for local in &mut body.locals {
                if local.kind == LocalKind::Owner {
                    local.release = ReleaseEffect::Exit;
                }
            }
            (name, body)
        })
        .collect()
}

/// The violations of the property in the tables of `body`, each as one line
/// that names the fixture, the cleanup and the flag; returns also the number
/// of actions read and the number of them under a flag.
fn violations(name: &str, body: &Body, lines: &mut Vec<String>) -> (usize, usize) {
    let analysis = analyze(body);
    let mut actions = 0;
    let mut flagged = 0;
    for cleanup in &analysis.cleanup {
        if cleanup.exit == ExitKind::ErrorBlock {
            continue;
        }
        for action in &cleanup.actions {
            actions += 1;
            for flag in analysis
                .drop_flags
                .iter()
                .filter(|flag| flag.local == action.local && flag.place == action.place)
            {
                flagged += 1;
                if flag.clear_at.contains(&cleanup.position) {
                    continue;
                }
                lines.push(format!(
                    "{name}: the cleanup of the exit {:?} at {} releases `{}` under {:?}, \
                     and the flag {} of `{}` clears at {:?} alone",
                    cleanup.exit,
                    cleanup.position,
                    action.place,
                    action.mode,
                    flag.id,
                    flag.place,
                    flag.clear_at,
                ));
            }
        }
    }
    (actions, flagged)
}

#[test]
fn every_action_of_a_cleanup_clears_the_flag_of_its_path_at_the_position_of_that_cleanup() {
    let mut lines = Vec::new();
    let mut actions = 0;
    let mut flagged = 0;
    for (label, fixtures) in [
        ("the fixtures", fixtures()),
        ("the fixtures as handle owners", fixtures_as_handle_owners()),
    ] {
        for (name, body) in fixtures {
            let (a, f) = violations(&format!("{name} ({label})"), &body, &mut lines);
            actions += a;
            flagged += f;
        }
    }
    assert!(
        lines.is_empty(),
        "{} violations of the decision (198), over {actions} actions of the cleanups \
         ({flagged} under a flag):\n{}",
        lines.len(),
        lines.join("\n")
    );
    // The property was read over something.
    assert!(flagged > 0, "{flagged} actions read a flag");
}
