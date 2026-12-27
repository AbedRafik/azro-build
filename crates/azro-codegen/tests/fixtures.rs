//! The fixtures without LLVM: every fixture is a legal Typed IR module and
//! each corpus case of the subset has its `.az`, `.out` and `.status` files.

mod common;

use azro_ir::{printer, verify};
use common::{corpus_dir, fixtures, read_case, recorded_case};

#[test]
fn every_fixture_passes_the_verifier_and_prints() {
    for (name, module) in fixtures() {
        verify::verify_module(&module)
            .unwrap_or_else(|error| panic!("fixture {name} is not legal Typed IR: {error}"));
        let text = printer::print_module(&module);
        assert!(
            text.contains("fn @module() -> none"),
            "fixture {name} has no module body:\n{text}"
        );
        assert!(module.slots.is_empty(), "fixture {name} must have no slot");
        println!("=== {name}\n{text}");
    }
}

#[test]
fn every_corpus_case_of_the_subset_has_its_files_and_expectations() {
    let dir = corpus_dir();
    let mut corpus_cases = 0;
    for (name, _module) in fixtures() {
        if name == "stack_overflow" {
            // This fixture has no corpus case: its expectation is the
            // interpreter's OBSERVED X18 of RUNTIME_ABI 10.3 and RET-6.
            continue;
        }
        if recorded_case(name).is_some() {
            // The program and the output of the interpreter of this fixture
            // are recorded in `common`: the corpus is not written by this
            // crate.
            continue;
        }
        let case = read_case(&dir, name).unwrap_or_else(|error| panic!("fixture {name}: {error}"));
        assert!(case.program.is_file(), "{}", case.program.display());
        corpus_cases += 1;
    }
    assert_eq!(
        corpus_cases, 25,
        "the slice_str_literal and stack_overflow fixtures have no corpus case"
    );
}

/// The program recorded for a fixture without a corpus case is a program the
/// interpreter runs to its end, with one printed line per `?` line.
#[test]
fn the_recorded_programs_run_on_the_interpreter() {
    for name in ["slice_str_literal", "print_value_kinds"] {
        let case = recorded_case(name).unwrap_or_else(|| panic!("the recorded case {name}"));
        assert_eq!(
            case.program
                .lines()
                .filter(|line| line.starts_with("? "))
                .count(),
            case.stdout.iter().filter(|byte| **byte == b'\n').count(),
            "{name}: one printed line per `?` line"
        );
        azro_interpreter::run(case.program)
            .unwrap_or_else(|error| panic!("{name}: the interpreter runs the program: {error}"));
    }
}
