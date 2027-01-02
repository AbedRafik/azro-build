//! The phases of the start of a process, as a trace for measurements: when
//! `AZRO_STARTUP_TRACE` is set in the environment, each mark prints one line
//! on the error stream with the wall time since the entry of `main` and the
//! CPU time of the process so far. Off by default: a program that does not
//! set the variable prints nothing of this module and runs the same code.
use std::sync::OnceLock;
use std::time::Instant;

/// The environment variable that turns the trace on.
const ENV: &str = "AZRO_STARTUP_TRACE";

static ON: OnceLock<bool> = OnceLock::new();
static T0: OnceLock<Instant> = OnceLock::new();

/// Whether the trace is on: the environment is read once, at the first mark.
fn on() -> bool {
    *ON.get_or_init(|| std::env::var_os(ENV).is_some())
}

/// The user and system CPU time of the process so far, in ms, from `/proc/self/stat`.
fn cpu_ms() -> (f64, f64) {
    let Ok(stat) = std::fs::read_to_string("/proc/self/stat") else {
        return (0.0, 0.0);
    };
    let fields: Vec<&str> = stat
        .rsplit(')')
        .next()
        .unwrap_or("")
        .split_whitespace()
        .collect();
    let ticks = |index: usize| {
        fields
            .get(index)
            .and_then(|f| f.parse::<f64>().ok())
            .unwrap_or(0.0)
    };
    (ticks(11) * 10.0, ticks(12) * 10.0)
}

/// Records a phase: the wall time since the first mark and the CPU time of the process.
pub fn mark(name: &str) {
    if !on() {
        return;
    }
    let now = Instant::now();
    let t0 = *T0.get_or_init(|| now);
    let (user, sys) = cpu_ms();
    eprintln!(
        "azro-start {:>7.3} ms  cpu user {:>8.1} sys {:>6.1}  {}",
        (now - t0).as_secs_f64() * 1e3,
        user,
        sys,
        name
    );
}
