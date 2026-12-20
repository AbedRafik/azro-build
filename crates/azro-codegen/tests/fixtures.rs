//! The fixtures without LLVM: every fixture is a legal Typed IR module and
//! each corpus case of the subset has its `.az`, `.out` and `.status` files.

mod common;

use azro_ir::{printer, verify};
use common::{corpus_dir, fixtures, read_case};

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
        let case = read_case(&dir, name).unwrap_or_else(|error| panic!("fixture {name}: {error}"));
        assert!(case.program.is_file(), "{}", case.program.display());
        corpus_cases += 1;
    }
    assert_eq!(
        corpus_cases, 22,
        "the stack_overflow fixture has no corpus case"
    );
}
