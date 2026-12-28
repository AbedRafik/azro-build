//! `azroc run` on the examples of `examples/` (slice R5: the interpreter is
//! retired, `azroc run` goes through the native entry or refuses; nothing is
//! executed otherwise). Every example is a verified file today: the
//! verification gate admits it and the native entry decides then.

use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

fn example() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../../examples/verify_contracts.az")
}

fn run_azroc(file: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_azroc"))
        .arg("run")
        .arg(file)
        .stdin(Stdio::null())
        .output()
        .expect("`azroc` runs")
}

#[cfg(not(feature = "llvm23-1"))]
mod without_llvm {
    use super::*;

    /// Without LLVM nothing runs: the refusal `LLVM_NOT_COMPILED_IN`, the
    /// code of a failure, nothing on the output stream.
    #[test]
    fn run_refuses_every_example_without_llvm_support() {
        let output = run_azroc(&example());
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert!(output.stdout.is_empty(), "{output:?}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            stderr.contains("LLVM support is not compiled in"),
            "{stderr}"
        );
        assert!(!stderr.contains('\x1b'), "{stderr:?}");
    }
}

#[cfg(feature = "llvm23-1")]
mod with_llvm {
    use super::*;

    /// The example is a verified file the gate admits (`azroc verify` of it
    /// prints PASS). The native entry translates no verified file: `run`
    /// refuses it with the construct and its position, and nothing runs.
    #[test]
    fn run_of_the_verified_example_is_refused_by_the_native_entry() {
        let output = run_azroc(&example());
        assert_eq!(output.status.code(), Some(1), "{output:?}");
        assert!(output.stdout.is_empty(), "{output:?}");
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            stderr.contains(
                "a verified file (a `@verify` directive), which the native entry does not translate in the top level of the file"
            ),
            "{stderr}"
        );
        assert!(stderr.contains("verify_contracts.az:1:1"), "{stderr}");
    }
}
