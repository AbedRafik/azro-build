//! `check` and `verify` answer the same refusal for a function defined
//! after a binding of its name at the top level of a file (AZ-0192): since
//! AZ-0183 the two commands give the static answer of `run`, which needs no
//! LLVM for a refusal of the translation.

/// The output stream of `azroc command` on the program, whether it
/// succeeded, and the path of the program as the command was given it.
fn answer(command: &str) -> (String, bool, String) {
    let file = std::env::temp_dir().join(format!(
        "azro_defined_after_binding_{command}_{}.az",
        std::process::id()
    ));
    std::fs::write(&file, "let g = 5\nfn g(a)\n    return a\n? g(1)\n")
        .expect("the source is written");
    let output = std::process::Command::new(env!("CARGO_BIN_EXE_azroc"))
        .arg(command)
        .arg(&file)
        .output()
        .expect("`azroc` runs");
    let _ = std::fs::remove_file(&file);
    (
        String::from_utf8_lossy(&output.stdout).to_string(),
        output.status.success(),
        file.file_name().map_or_else(
            || file.display().to_string(),
            |name| name.to_string_lossy().into_owned(),
        ),
    )
}

/// The two commands print the same diagnostic lines, in the form of the
/// discovery: the refusal at the definition, then the call of the name, a
/// local since the binding; each names the file, the position and the
/// construct, then the top level of the file.
#[test]
fn check_and_verify_refuse_a_function_defined_after_a_binding_of_its_name_alike() {
    let (check, check_ok, check_file) = answer("check");
    let (verify, verify_ok, verify_file) = answer("verify");
    assert!(!check_ok, "{check}");
    assert!(!verify_ok, "{verify}");
    let refusal = "the function `g` is defined after a binding of `g` at the top level of the file";
    for (command, out, file) in [
        ("check", &check, check_file.as_str()),
        ("verify", &verify, verify_file.as_str()),
    ] {
        // Each diagnostic names the file, the position and the construct,
        // then ends with the note that names the top level of the file.
        assert!(
            out.contains(&format!("{file}:2:1: error: {refusal}"))
                && out.contains("\n  in the top level of the file\n")
                && out.contains(&format!(
                    "{file}:4:3: error: a call of `g`, which is a local of the function\n  in the \
                     top level of the file\n"
                )),
            "{command}: {out}"
        );
    }
}
