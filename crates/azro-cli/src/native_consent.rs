use std::io::{self, IsTerminal, Write};
use std::path::Path;

/// Warn before running Cargo for a native package. Cargo build scripts and
/// procedural macros from the package or its dependencies execute as programs.
pub fn confirm_native_build(
    package_name: &str,
    package_dir: &Path,
    repository: Option<&str>,
    skip_confirmation: bool,
) -> Result<(), String> {
    eprintln!();
    eprintln!("⚠ SECURITY WARNING: native package build");
    eprintln!("  Package: {}", terminal_safe(package_name));
    eprintln!(
        "  Directory: {}",
        terminal_safe(&package_dir.display().to_string())
    );
    eprintln!(
        "  Repository: {}",
        terminal_safe(&azro_pkg::sanitize_package_source_url(
            repository.unwrap_or("not declared in package.toml")
        ))
    );
    eprintln!("  Cargo may execute build.rs scripts, procedural macros, rustc wrappers,");
    eprintln!("  linkers, and tools configured by Cargo settings with this user's");
    eprintln!("  process permissions.");
    eprintln!("  This can read or modify accessible files, access secrets, use the");
    eprintln!("  network, or start processes. Review the source and dependencies first.");

    if skip_confirmation {
        eprintln!("  Proceeding because -y/--yes was supplied; this warning is not suppressed.");
        return Ok(());
    }
    if !io::stdin().is_terminal() || !io::stderr().is_terminal() {
        return Err(format!(
            "refusing to build native package '{}' without visible interactive approval; rerun with -y/--yes to proceed (the warning remains visible)",
            terminal_safe(package_name)
        ));
    }

    eprint!("  Run Cargo build for this native package? [y/N]: ");
    io::stderr()
        .flush()
        .map_err(|error| format!("cannot display native-build confirmation prompt: {error}"))?;
    let mut answer = String::new();
    io::stdin()
        .read_line(&mut answer)
        .map_err(|error| format!("cannot read native-build confirmation: {error}"))?;
    if accepts_confirmation(&answer) {
        eprintln!("  Native package build approved.");
        Ok(())
    } else {
        Err(format!(
            "native package '{}' build was cancelled (approval not given)",
            terminal_safe(package_name)
        ))
    }
}

fn accepts_confirmation(answer: &str) -> bool {
    matches!(answer.trim().to_ascii_lowercase().as_str(), "y" | "yes")
}

fn terminal_safe(value: &str) -> String {
    azro_pkg::sanitize_terminal_text(value, 240)
}

#[cfg(test)]
mod tests {
    use super::accepts_confirmation;

    #[test]
    fn accepts_explicit_yes_only() {
        assert!(accepts_confirmation("y"));
        assert!(accepts_confirmation("Y"));
        assert!(accepts_confirmation(" yes "));
        assert!(accepts_confirmation("YES"));
    }

    #[test]
    fn defaults_to_deny_for_everything_else() {
        assert!(!accepts_confirmation(""));
        assert!(!accepts_confirmation("n"));
        assert!(!accepts_confirmation("no"));
        assert!(!accepts_confirmation("sure"));
        assert!(!accepts_confirmation("true"));
    }
}
