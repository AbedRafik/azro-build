//! The smallest heap the collector serves: the workloads of the doc of
//! [`super::super::MIN_HEAP_BYTES`] at every size, each in a child process
//! under a watchdog that names the step that did not return (the pattern of
//! [`super::lifecycle`]).
//!
//! A point is one size of the heap ([`super::super::HEAP_BYTES_ENV`], read by
//! R1) and one workload ([`WORKLOAD_ENV`]) in one child process
//! ([`the_point`]). A size below the minimum ends the child at R1 with the
//! status 16, before the collector exists: the points below it say so in the
//! table; the measurements below a minimum are taken with the constant
//! lowered in a working tree, since R1 and [`super::super::initialize`] read
//! the constant and nothing else does.
//!
//! The child enters each step of its workload ([`step`]); a step that does not
//! return within [`WATCHDOG`] ends the process with the status
//! [`WATCHDOG_STATUS`] and names the step. The parent ([`measure`]) reads the
//! line of the point and classifies the repetition: [`Outcome::Passed`],
//! [`Outcome::Hung`] at a step, [`Outcome::Refused`] with a code at a step,
//! or [`Outcome::Failed`] at a step (a check that did not hold).
//!
//! [`the_table_of_every_size`] runs every workload at every size from 64 KiB
//! to 312 KiB by steps of 4 KiB, [`REPETITIONS`] times each, and prints the
//! table (ignored: it takes minutes; [`FIRST_ENV`], [`LAST_ENV`],
//! [`REPETITIONS_ENV`] and [`WORKLOADS_ENV`] bound another table).
//! [`the_smallest_heap_serves_the_binding_workload`] pins the minimum: below
//! it R1 refuses the start, and at it the workload that binds the minimum
//! ([`BINDING`]) passes under the watchdog.

use std::io::Read;
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

use super::{SCENARIO, child_command};
use crate::err;
use crate::explicit::rooted::{ManagedRef, Rooted};
use crate::explicit::status::Status;
use crate::heap::{self, Element, HeapError, StringOperand};
use crate::{
    ABI_VERSION_1, AzroEntry, AzroFnDesc, AzroKwarg, AzroParam, AzroThread, AzroValue,
    DEFAULT_MAX_CALL_DEPTH, azro_closure_get, azro_closure_new, azro_dy_call, azro_list_append,
    azro_list_get, azro_list_len, azro_list_new, azro_list_set, azro_rt_init,
    azro_rt_release_handle, azro_str_concat, azro_str_get, azro_str_len, azro_str_repeat,
    azro_str_slice, azro_type_name, kind,
};

/// The variable that names the workload of a point.
const WORKLOAD_ENV: &str = "AZRO_HEAP_WORKLOAD";
/// The variables that bound the table: its first and last size in KiB and
/// its repetitions per point; unset, they are the first measurements.
const FIRST_ENV: &str = "AZRO_TABLE_FIRST_KIB";
const LAST_ENV: &str = "AZRO_TABLE_LAST_KIB";
const REPETITIONS_ENV: &str = "AZRO_TABLE_REPETITIONS";
/// The variable that keeps a few workloads in the table (their names, by
/// commas); unset, every workload runs.
const WORKLOADS_ENV: &str = "AZRO_TABLE_WORKLOADS";
const WATCHDOG: Duration = Duration::from_secs(5);
const LIMIT: Duration = Duration::from_secs(20);
const WATCHDOG_STATUS: i32 = 99;
const R1_REFUSAL: i32 = err::CONFIG;
const FIRST_KIB: usize = 64;
const LAST_KIB: usize = 312;
const STEP_KIB: usize = 4;
const REPETITIONS: usize = 3;

/// A size in KiB or a count of repetitions of the table from the
/// environment, or `default`.
fn from_environment(name: &str, default: usize) -> usize {
    std::env::var(name)
        .ok()
        .and_then(|value| value.trim().parse().ok())
        .unwrap_or(default)
}
/// The workload that binds the minimum, the one whose hang reaches the
/// largest size (the doc of `MIN_HEAP_BYTES`).
const BINDING: &str = "large-kept-live";

/// A workload of the table and whether it runs under the hook of the heap
/// (a collection before every allocation), as the tests it mirrors do.
struct Workload {
    name: &'static str,
    run: fn(&mut AzroThread) -> Result<(), Stop>,
    hook: bool,
}

const fn workload(
    name: &'static str,
    run: fn(&mut AzroThread) -> Result<(), Stop>,
    hook: bool,
) -> Workload {
    Workload { name, run, hook }
}

/// The workloads: the five of the doc of the minimum, then the tests of the
/// heap that read the minimum (each shape of a large request, with its
/// variant under the hook), then one for each kind of allocation of the
/// heap's tests (a list, a dict, a cycle, a global handle, a closure, the
/// string services and the lifecycle of a state).
static WORKLOADS: [Workload; 26] = [
    workload("garbage-loop", garbage_loop, false),
    workload("large-after-churn", large_after_churn, false),
    workload("survives-a-collection", survives_a_collection, false),
    workload("large-served", large_served, false),
    workload("large-loop-kept", large_loop_kept, false),
    workload("large-kept-small", large_kept_small, false),
    workload(
        "large-refused-beside-kept",
        large_refused_beside_kept,
        false,
    ),
    workload(
        "large-refused-beside-kept-hook",
        large_refused_beside_kept,
        true,
    ),
    workload("large-kept-live", large_kept_live_full, true),
    workload("large-kept-live-plain", large_kept_live_full, false),
    workload("three-large-strings", three_large_strings, true),
    workload("three-large-strings-plain", three_large_strings, false),
    workload("smallest-heap-test", smallest_heap_test, false),
    workload("live-data-fills-the-heap", live_data_fills_the_heap, false),
    workload("concat-doubles", concat_doubles, false),
    workload("list-appends-8000", list_appends_8000, false),
    workload("list-service-8000", list_service_8000, false),
    workload("list-too-large", list_too_large, false),
    workload("list-growth", list_growth, false),
    workload("list-of-strings", list_of_strings, false),
    workload("dict-growth", dict_growth, false),
    workload("cycle-collected", cycle_collected, false),
    workload("global-handle", global_handle, false),
    workload("closures", closures, false),
    workload("string-services", string_services, false),
    workload("lifecycle", lifecycle, false),
];

/// Why a workload stopped before its end: the code of the refusal (0 when a
/// check did not hold), the step and what was asked or seen.
#[derive(Debug, Clone, PartialEq, Eq)]
struct Stop {
    code: i32,
    step: &'static str,
    detail: String,
}

/// A check that did not hold at `step`.
fn failed(step: &'static str, detail: impl Into<String>) -> Stop {
    Stop {
        code: 0,
        step,
        detail: detail.into(),
    }
}

/// The answer of an entry of the heap at `step`: a refusal ends the workload
/// with its code.
fn served<T>(step: &'static str, result: Result<T, HeapError>) -> Result<T, Stop> {
    result.map_err(|error| Stop {
        code: error.code(),
        step,
        detail: error.text(),
    })
}

/// The status of an ABI service at `step`: a status that is not AZ_OK ends
/// the workload with its code.
fn ok(status: i32, ctx: &AzroThread, step: &'static str) -> Result<(), Stop> {
    if status == err::OK {
        Ok(())
    } else {
        Err(Stop {
            code: status,
            step,
            detail: ctx.text.clone(),
        })
    }
}

/// A check at `step`: it ends the workload when it does not hold.
fn held(condition: bool, step: &'static str, detail: impl Into<String>) -> Result<(), Stop> {
    if condition {
        Ok(())
    } else {
        Err(failed(step, detail))
    }
}

/// A box that carries no value yet.
fn zero() -> AzroValue {
    AzroValue {
        meta: 0,
        payload: 0,
    }
}

fn int_box(value: i64) -> AzroValue {
    AzroValue {
        meta: u64::from(kind::INT),
        payload: value as u64,
    }
}

fn int(value: u64) -> Element {
    Element::immediate(u64::from(kind::INT), value)
}

/// A box of a static string (ABI 3.2): its bytes live in the executable.
fn static_box(text: &'static [u8]) -> AzroValue {
    AzroValue {
        meta: u64::from(kind::STR_STATIC) | ((text.len() as u64) << 8),
        payload: text.as_ptr() as u64,
    }
}

/// The concatenation of two static strings through R18.
fn built(
    ctx: &mut AzroThread,
    step: &'static str,
    left: &'static [u8],
    right: &'static [u8],
) -> Result<AzroValue, Stop> {
    let mut out = AzroValue {
        meta: 7,
        payload: 9,
    };
    let status = unsafe { azro_str_concat(ctx, &static_box(left), &static_box(right), &mut out) };
    ok(status, ctx, step)?;
    Ok(out)
}

/// The bytes of a built string through the handle of its box.
fn bytes_of_box(
    ctx: &mut AzroThread,
    step: &'static str,
    value: &AzroValue,
) -> Result<Vec<u8>, Stop> {
    served(
        step,
        heap::with_string_handle(ctx, value.payload, <[u8]>::to_vec),
    )
}

/// R19 over the handle of a box.
fn release(ctx: &mut AzroThread, step: &'static str, handle: u64) -> Result<(), Stop> {
    ok(unsafe { azro_rt_release_handle(ctx, handle) }, ctx, step)
}

/// The reference a rooted handle names.
fn reference_of<T>(
    ctx: &mut AzroThread,
    step: &'static str,
    rooted: &Rooted<T>,
) -> Result<ManagedRef, Stop> {
    rooted
        .load(ctx)
        .map_err(|status| failed(step, format!("the handle does not load: {status:?}")))
}

/// A list box built through R23 from boxes that carry no handle.
fn list_box(
    ctx: &mut AzroThread,
    step: &'static str,
    elements: &[AzroValue],
) -> Result<AzroValue, Stop> {
    let mut out = zero();
    let status = unsafe { azro_list_new(ctx, elements.len() as u64, elements.as_ptr(), &mut out) };
    ok(status, ctx, step)?;
    Ok(out)
}

/// The length of a list through its box (R24).
fn list_length(ctx: &mut AzroThread, step: &'static str, list: &AzroValue) -> Result<u64, Stop> {
    let mut length = 5;
    let status = unsafe { azro_list_len(ctx, list, &mut length) };
    ok(status, ctx, step)?;
    Ok(length)
}

/// The element `index` of a list through its box (R25).
fn list_element(
    ctx: &mut AzroThread,
    step: &'static str,
    list: &AzroValue,
    index: i64,
) -> Result<AzroValue, Stop> {
    let mut out = zero();
    let status = unsafe { azro_list_get(ctx, list, index, &mut out) };
    ok(status, ctx, step)?;
    Ok(out)
}

/// The capture `index` of a closure through its box.
fn captured(
    ctx: &mut AzroThread,
    step: &'static str,
    closure: &AzroValue,
    index: u64,
) -> Result<AzroValue, Stop> {
    let mut out = zero();
    let status = unsafe { azro_closure_get(ctx, closure, index, &mut out) };
    ok(status, ctx, step)?;
    Ok(out)
}

const START: &str = "the start of the heap (R1)";

/// The step the child entered last and when: the watchdog names it.
static STEP: Mutex<(&'static str, Option<Instant>)> = Mutex::new((START, None));

/// The child enters the step `name`.
fn step(name: &'static str) {
    *STEP.lock().unwrap_or_else(|poisoned| poisoned.into_inner()) = (name, Some(Instant::now()));
}

#[cfg(target_os = "linux")]
fn print_threads() {
    let Ok(tasks) = std::fs::read_dir("/proc/self/task") else {
        return;
    };
    for task in tasks.flatten() {
        let base = task.path();
        let read = |file: &str| {
            std::fs::read_to_string(base.join(file))
                .unwrap_or_default()
                .trim()
                .to_owned()
        };
        eprintln!(
            "    thread {:>7} {:>16}: {}",
            task.file_name().to_string_lossy(),
            read("comm"),
            read("wchan")
        );
    }
}

/// The watchdog of the child: a step that does not return within
/// [`WATCHDOG`] ends the process with the status [`WATCHDOG_STATUS`] and the
/// step is named.
fn watch(done: Arc<AtomicBool>) {
    std::thread::Builder::new()
        .name("watchdog".to_owned())
        .spawn(move || {
            loop {
                if done.load(Ordering::SeqCst) {
                    return;
                }
                let (step, began) = *STEP.lock().unwrap_or_else(|poisoned| poisoned.into_inner());
                if began.is_some_and(|began| began.elapsed() >= WATCHDOG) {
                    eprintln!("POINT hung {step}");
                    #[cfg(target_os = "linux")]
                    print_threads();
                    std::process::exit(WATCHDOG_STATUS);
                }
                std::thread::sleep(Duration::from_millis(20));
            }
        })
        .expect("the watchdog thread starts");
}

/// One point of the table, in a process of its own: the heap starts through
/// R1 from `AZRO_HEAP_BYTES` (a size below the minimum ends the process with
/// the status 16 and one diagnostic) and the workload named by
/// [`WORKLOAD_ENV`] runs under the watchdog. The line of the point
/// (`POINT ...`) is on the error output.
#[test]
fn the_point() {
    if std::env::var(SCENARIO).ok().as_deref() != Some("the_point") {
        return;
    }
    let name = std::env::var(WORKLOAD_ENV).expect("the workload is named");
    let workload = WORKLOADS
        .iter()
        .find(|workload| workload.name == name)
        .unwrap_or_else(|| panic!("no workload is named {name:?}"));
    let done = Arc::new(AtomicBool::new(false));
    watch(Arc::clone(&done));
    step(START);
    // SAFETY: the heap starts through R1 once, in this process, on this thread.
    let ctx = unsafe { &mut *azro_rt_init(ABI_VERSION_1) };
    let outcome = (workload.run)(ctx);
    done.store(true, Ordering::SeqCst);
    match &outcome {
        Ok(()) => eprintln!("POINT passed"),
        Err(stop) => {
            eprintln!("POINT detail {}", stop.detail);
            eprintln!("POINT stopped {} {}", stop.code, stop.step)
        }
    }
    std::process::exit(0);
}

/// What one repetition of one point did.
#[derive(Debug, Clone, PartialEq, Eq)]
enum Outcome {
    Passed,
    Hung { step: String },
    Refused { code: i32, step: String },
    Failed { step: String, detail: String },
}

/// Runs the child of one point and classifies what it did.
fn measure(bytes: usize, workload: &Workload) -> (Outcome, Duration) {
    let size = bytes.to_string();
    let mut env = vec![
        (heap::HEAP_BYTES_ENV, size.as_str()),
        (WORKLOAD_ENV, workload.name),
    ];
    if workload.hook {
        env.push((heap::COLLECT_BEFORE_ALLOC_ENV, "1"));
    }
    let mut command = child_command("the_point", "heap::tests::minimum::the_point", &env);
    let began = Instant::now();
    let (output, killed) = run_under_limit(&mut command);
    let took = began.elapsed();
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr)
    );
    if killed {
        return (
            Outcome::Hung {
                step: "unnamed: the watchdog did not end the child and the parent killed it"
                    .to_owned(),
            },
            took,
        );
    }
    let line = text
        .lines()
        .filter_map(|line| {
            line.split_once("POINT ")
                .map(|(_, rest)| rest.trim().to_owned())
        })
        .find(|rest| !rest.starts_with("detail "));
    let Some(line) = line else {
        let diagnostic = text.trim().to_owned();
        if output.status.code() == Some(R1_REFUSAL) && diagnostic.contains("below the minimum") {
            return (
                Outcome::Refused {
                    code: R1_REFUSAL,
                    step: START.to_owned(),
                },
                took,
            );
        }
        return (
            Outcome::Failed {
                step: START.to_owned(),
                detail: format!(
                    "the child ended with {} and no line of the point\n{diagnostic}",
                    output.status
                ),
            },
            took,
        );
    };
    let detail = text
        .lines()
        .filter_map(|line| line.split_once("POINT detail "))
        .map(|(_, detail)| detail.trim().to_owned())
        .next()
        .unwrap_or_default();
    let outcome = if line == "passed" {
        Outcome::Passed
    } else if let Some(step) = line.strip_prefix("hung ") {
        Outcome::Hung {
            step: step.to_owned(),
        }
    } else if let Some((code, step)) = line
        .strip_prefix("stopped ")
        .and_then(|rest| rest.split_once(' '))
    {
        let code = code.parse().unwrap_or(0);
        if code == 0 {
            Outcome::Failed {
                step: step.to_owned(),
                detail,
            }
        } else {
            Outcome::Refused {
                code,
                step: step.to_owned(),
            }
        }
    } else {
        Outcome::Failed {
            step: "the line of the point".to_owned(),
            detail: line.to_owned(),
        }
    };
    (outcome, took)
}

/// Runs the child with its outputs piped (they are drained while it runs)
/// and kills it when it does not end within [`LIMIT`]: the watchdog did not
/// fire. The second answer says whether it was killed.
fn run_under_limit(command: &mut Command) -> (Output, bool) {
    command.stdout(Stdio::piped()).stderr(Stdio::piped());
    let began = Instant::now();
    let mut child = command.spawn().expect("the child process starts");
    let stdout = drain(
        child
            .stdout
            .take()
            .expect("the output of the child is piped"),
    );
    let stderr = drain(
        child
            .stderr
            .take()
            .expect("the error output of the child is piped"),
    );
    let mut killed = false;
    let status = loop {
        if let Some(status) = child.try_wait().expect("the child is polled") {
            break status;
        }
        if !killed && began.elapsed() >= LIMIT {
            killed = true;
            let _ = child.kill();
        }
        std::thread::sleep(Duration::from_millis(10));
    };
    (
        Output {
            status,
            stdout: stdout.join().unwrap_or_default().into_bytes(),
            stderr: stderr.join().unwrap_or_default().into_bytes(),
        },
        killed,
    )
}

fn drain(mut pipe: impl Read + Send + 'static) -> JoinHandle<String> {
    std::thread::spawn(move || {
        let mut text = String::new();
        let _ = pipe.read_to_string(&mut text);
        text
    })
}

/// One cell of the table: the repetitions of one workload at one size.
#[derive(Default)]
struct Cell {
    passed: usize,
    outcomes: Vec<(Outcome, Duration)>,
}

impl Cell {
    /// The first repetition at which a check did not hold.
    fn first_failure(&self) -> Outcome {
        self.outcomes
            .iter()
            .find(|(outcome, _)| matches!(outcome, Outcome::Failed { .. }))
            .map_or(Outcome::Passed, |(outcome, _)| outcome.clone())
    }

    fn add(&mut self, outcome: Outcome, took: Duration) {
        if outcome == Outcome::Passed {
            self.passed += 1;
        }
        self.outcomes.push((outcome, took));
    }

    /// The cell of the table: the passes, the steps that did not pass, and
    /// the longest repetition in milliseconds.
    fn text(&self) -> String {
        let mut notes = Vec::new();
        for (outcome, _) in &self.outcomes {
            let note = match outcome {
                Outcome::Passed => continue,
                Outcome::Hung { step } => format!("H:{step}"),
                Outcome::Refused { code, step } => format!("{code}:{step}"),
                Outcome::Failed { step, detail } => format!("F:{step} ({detail})"),
            };
            if !notes.contains(&note) {
                notes.push(note);
            }
        }
        let longest = self
            .outcomes
            .iter()
            .map(|(_, took)| took.as_millis())
            .max()
            .unwrap_or_default();
        format!(
            "{}/{} {}ms {}",
            self.passed,
            self.outcomes.len(),
            longest,
            notes.join(" | ")
        )
    }

    fn letter(&self) -> char {
        if self.outcomes.is_empty() {
            return '?';
        }
        let every = |wanted: &dyn Fn(&Outcome) -> bool| {
            self.outcomes.iter().all(|(outcome, _)| wanted(outcome))
        };
        if every(&|outcome| outcome == &Outcome::Passed) {
            '.'
        } else if every(&|outcome| matches!(outcome, Outcome::Hung { .. })) {
            'H'
        } else if every(
            &|outcome| matches!(outcome, Outcome::Refused { code, .. } if *code == R1_REFUSAL),
        ) {
            'g'
        } else if every(&|outcome| matches!(outcome, Outcome::Refused { .. })) {
            'r'
        } else if every(&|outcome| matches!(outcome, Outcome::Failed { .. })) {
            'F'
        } else {
            'M'
        }
    }
}

/// Every workload at every size from 64 KiB to 312 KiB by steps of 4 KiB,
/// [`REPETITIONS`] times each: the table. Ignored, since a hang costs the
/// watchdog and the table takes minutes; run it alone with `--ignored
/// --nocapture`. One line per point gives the passes over the repetitions,
/// the longest repetition and the steps that did not pass; the matrix at the
/// end gives one letter per point: `.` passed, `H` hung, `g` refused at R1
/// (below the minimum), `r` refused by the heap, `F` failed, `M` mixed.
/// The test fails when a check does not hold at a size the heap served, or
/// when a workload does not pass at 312 KiB.
#[test]
#[ignore = "the table of every size takes minutes: run it alone with --ignored --nocapture"]
fn the_table_of_every_size() {
    let began = Instant::now();
    let first = from_environment(FIRST_ENV, FIRST_KIB);
    let last = from_environment(LAST_ENV, LAST_KIB);
    let repetitions = from_environment(REPETITIONS_ENV, REPETITIONS).max(1);
    let kept: Vec<String> = std::env::var(WORKLOADS_ENV)
        .ok()
        .map(|names| {
            names
                .split(',')
                .map(|name| name.trim().to_owned())
                .collect()
        })
        .unwrap_or_default();
    let workloads: Vec<&Workload> = WORKLOADS
        .iter()
        .filter(|workload| kept.is_empty() || kept.contains(&workload.name.to_owned()))
        .collect();
    assert!(
        !workloads.is_empty(),
        "no workload of the table is named {kept:?}"
    );
    let mut failures = Vec::new();
    let sizes = (first..=last)
        .step_by(STEP_KIB)
        .filter(|kib| kib % STEP_KIB == 0)
        .collect::<Vec<_>>();
    println!(
        "the table: {} workloads x {} sizes from {first} to {last} KiB x {repetitions} repetitions",
        workloads.len(),
        sizes.len()
    );
    println!("KiB\tworkload\tpassed, the longest repetition and the steps that did not pass");
    let mut matrix = Vec::new();
    for kib in sizes {
        let mut row = Vec::new();
        for workload in &workloads {
            let mut cell = Cell::default();
            for _ in 0..repetitions {
                let (outcome, took) = measure(kib * 1024, workload);
                cell.add(outcome, took);
            }
            println!("{kib}\t{}\t{}", workload.name, cell.text());
            if let Outcome::Failed { step, detail } = cell.first_failure() {
                failures.push(format!("{kib} KiB, {}: {step}: {detail}", workload.name));
            }
            if kib == LAST_KIB && cell.passed != repetitions {
                failures.push(format!("{kib} KiB, {}: {}", workload.name, cell.text()));
            }
            row.push(cell.letter());
        }
        matrix.push((kib, row));
    }
    println!(
        "\nthe matrix: . passed, H hung, g refused at R1, r refused by the heap, F failed, M mixed"
    );
    print!("KiB\t");
    for workload in &workloads {
        print!("{}\t", workload.name);
    }
    println!();
    for (kib, row) in &matrix {
        print!("{kib}\t");
        for letter in row {
            print!("{letter}\t");
        }
        println!();
    }
    println!("the table took {:#?}", began.elapsed());
    assert!(
        failures.is_empty(),
        "the points where a check did not hold:\n{}",
        failures.join("\n")
    );
}

/// Pins the smallest heap the collector serves: below the minimum R1 refuses
/// the start with the error 16, before the collector exists (the hang of the
/// workload below the minimum is not testable without lowering the gate:
/// the table measures it), and at the minimum the workload that binds the
/// minimum passes under the watchdog.
#[test]
fn the_smallest_heap_serves_the_binding_workload() {
    let binding = WORKLOADS
        .iter()
        .find(|workload| workload.name == BINDING)
        .expect("the binding workload is named in the table");
    let (below, _) = measure(super::super::MIN_HEAP_BYTES - STEP_KIB * 1024, binding);
    assert_eq!(
        below,
        Outcome::Refused {
            code: R1_REFUSAL,
            step: START.to_owned(),
        },
        "below the minimum the start is refused"
    );
    let (at, _) = measure(super::super::MIN_HEAP_BYTES, binding);
    assert_eq!(at, Outcome::Passed, "at the minimum {BINDING} passes");
}

// The workloads.

const GARBAGE: &str = "the loop of garbage";

/// The loop of garbage of the doc: 20 000 strings of 64 bytes, each read
/// back and released at once.
fn garbage_loop(ctx: &mut AzroThread) -> Result<(), Stop> {
    step(GARBAGE);
    let mut text = [0u8; 64];
    for round in 0..20_000u32 {
        text[0] = round as u8;
        let string = served(GARBAGE, heap::new_string(ctx, &text))?;
        let read = served(
            GARBAGE,
            heap::with_string_bytes(ctx, &string, <[u8]>::to_vec),
        )?;
        held(read == text, GARBAGE, "the string does not read back")?;
        held(
            string.remove(ctx) == Status::Ok,
            GARBAGE,
            "the handle is not released",
        )?;
    }
    Ok(())
}

const CHURN: &str = "the churn of small strings";
const LARGE_AFTER: &str = "the large object after the churn";
const BIG: &[u8] = &[b'L'; 20_000];

/// A large object allocated after a churn of small strings of the doc: 20 000
/// strings of 64 bytes, one live at a time, then a string of 40 KiB.
fn large_after_churn(ctx: &mut AzroThread) -> Result<(), Stop> {
    step(CHURN);
    let mut keep: Option<Rooted<heap::ManagedString>> = None;
    for round in 0..20_000u32 {
        let next = served(CHURN, heap::new_string(ctx, &[round as u8; 64]))?;
        if let Some(previous) = keep.replace(next) {
            held(
                previous.remove(ctx) == Status::Ok,
                CHURN,
                "the handle is not released",
            )?;
        }
    }
    if let Some(previous) = keep.take() {
        held(
            previous.remove(ctx) == Status::Ok,
            CHURN,
            "the handle is not released",
        )?;
    }
    step(LARGE_AFTER);
    let (wide, _) = served(
        LARGE_AFTER,
        heap::concat(ctx, StringOperand::Static(BIG), StringOperand::Static(BIG)),
    )?;
    let bytes = served(
        LARGE_AFTER,
        heap::with_string_bytes(ctx, &wide, <[u8]>::to_vec),
    )?;
    held(
        bytes.len() == 2 * BIG.len() && bytes.iter().all(|&byte| byte == b'L'),
        LARGE_AFTER,
        format!("{} bytes", bytes.len()),
    )?;
    held(
        wide.remove(ctx) == Status::Ok,
        LARGE_AFTER,
        "the handle is not released",
    )
}

const ALLOCATED: &str = "the allocation of a string";
const COLLECTION: &str = "the collection";
const READ_BACK: &str = "the read after the collection";

/// A string is allocated, survives a collection and reads back.
fn survives_a_collection(ctx: &mut AzroThread) -> Result<(), Stop> {
    step(ALLOCATED);
    let string = served(ALLOCATED, heap::new_string(ctx, b"smallest"))?;
    step(COLLECTION);
    served(COLLECTION, heap::collect(ctx))?;
    step(READ_BACK);
    let bytes = served(
        READ_BACK,
        heap::with_string_bytes(ctx, &string, <[u8]>::to_vec),
    )?;
    held(
        bytes == b"smallest",
        READ_BACK,
        "the string does not read back",
    )?;
    let reference = reference_of(ctx, READ_BACK, &string)?;
    held(
        heap::is_live(reference),
        READ_BACK,
        "the handle names nothing live",
    )?;
    held(
        string.remove(ctx) == Status::Ok,
        READ_BACK,
        "the handle is not released",
    )
}

const LARGE: &str = "a string of 128 KiB is served";

/// A large object is served: a string of 128 KiB, read back.
fn large_served(ctx: &mut AzroThread) -> Result<(), Stop> {
    step(LARGE);
    let text = vec![b'x'; 128 * 1024];
    let string = served(LARGE, heap::new_string(ctx, &text))?;
    let bytes = served(LARGE, heap::with_string_bytes(ctx, &string, <[u8]>::to_vec))?;
    held(
        bytes == text,
        LARGE,
        format!("{} bytes read back", bytes.len()),
    )?;
    held(
        string.remove(ctx) == Status::Ok,
        LARGE,
        "the handle is not released",
    )
}

const LARGE_KEPT_SMALL: &str = "a small string beside a kept string of 128 KiB";

/// A string of 128 KiB is served and kept, and the heap still serves a
/// small string beside it (the test `a_string_of_128_kib_is_served_on_the_smallest_heap`).
fn large_kept_small(ctx: &mut AzroThread) -> Result<(), Stop> {
    step(LARGE);
    let text = vec![b'x'; 128 * 1024];
    let kept = served(LARGE, heap::new_string(ctx, &text))?;
    step(LARGE_KEPT_SMALL);
    let small = served(LARGE_KEPT_SMALL, heap::new_string(ctx, b"still served"))?;
    let bytes = served(
        LARGE_KEPT_SMALL,
        heap::with_string_bytes(ctx, &small, <[u8]>::to_vec),
    )?;
    held(
        bytes == b"still served",
        LARGE_KEPT_SMALL,
        "the small string does not read back",
    )?;
    held(
        small.remove(ctx) == Status::Ok,
        LARGE_KEPT_SMALL,
        "the handle is not released",
    )?;
    held(
        kept.remove(ctx) == Status::Ok,
        LARGE_KEPT_SMALL,
        "the handle is not released",
    )?;
    Ok(())
}

const LARGE_LOOP: &str = "the loop of large objects and small strings";
const LARGE_KEPT: &str = "large objects kept until the heap is full";
const RELEASED: &str = "the release of the large objects and the collection";

/// Large objects are served: 400 rounds of a large object and a small string
/// (one large object live at a time), then large objects kept until the heap
/// refuses one with the error 15, then released, collected, and the heap
/// serves again.
fn large_loop_kept(ctx: &mut AzroThread) -> Result<(), Stop> {
    step(LARGE_LOOP);
    let mut keep: Option<Rooted<heap::ManagedString>> = None;
    for round in 0..400u32 {
        let (next, _) = served(
            LARGE_LOOP,
            heap::concat(ctx, StringOperand::Static(BIG), StringOperand::Static(BIG)),
        )?;
        let small = served(LARGE_LOOP, heap::new_string(ctx, &[round as u8; 64]))?;
        held(
            small.remove(ctx) == Status::Ok,
            LARGE_LOOP,
            format!("round {round}: the small string is not released"),
        )?;
        if let Some(previous) = keep.replace(next) {
            held(
                previous.remove(ctx) == Status::Ok,
                LARGE_LOOP,
                format!("round {round}: the large object is not released"),
            )?;
        }
    }
    if let Some(previous) = keep.take() {
        held(
            previous.remove(ctx) == Status::Ok,
            LARGE_LOOP,
            "the handle is not released",
        )?;
    }
    step(LARGE_KEPT);
    let mut strings = Vec::new();
    let stopped: Result<(), Stop> = loop {
        match heap::concat(ctx, StringOperand::Static(BIG), StringOperand::Static(BIG)) {
            Ok((next, _)) => {
                strings.push(next);
                if strings.len() >= 100 {
                    break Err(failed(
                        LARGE_KEPT,
                        "100 large objects did not fill the heap",
                    ));
                }
            }
            Err(error) => {
                break Err(Stop {
                    code: error.code(),
                    step: LARGE_KEPT,
                    detail: error.text(),
                });
            }
        }
    };
    // The refusal is the end of the loop when the heap served at least one.
    if let Err(stop) = stopped
        && !(stop.code == err::OUT_OF_MEMORY && !strings.is_empty())
    {
        return Err(stop);
    }
    held(
        ctx.pending_error == err::OUT_OF_MEMORY,
        LARGE_KEPT,
        format!("the thread holds the code {}", ctx.pending_error),
    )?;
    step(RELEASED);
    for string in strings {
        held(
            string.remove(ctx) == Status::Ok,
            RELEASED,
            "a handle is not released",
        )?;
    }
    served(RELEASED, heap::collect(ctx))?;
    let small = served(RELEASED, heap::new_string(ctx, b"still served"))?;
    let bytes = served(
        RELEASED,
        heap::with_string_bytes(ctx, &small, <[u8]>::to_vec),
    )?;
    held(
        bytes == b"still served",
        RELEASED,
        "the heap does not serve again",
    )?;
    held(
        small.remove(ctx) == Status::Ok,
        RELEASED,
        "the handle is not released",
    )?;
    held(ctx.roots().live_slots() == 0, RELEASED, "a slot stays live")
}

const DOUBLING_SIZES: &str = "the large objects of doubling size";

/// Strings of 64 KiB and 128 KiB are served one after the other (the first is
/// dropped), a string of 256 KiB is refused with the error 15, and the heap
/// still serves a small string beside the string of 128 KiB (the test
/// `a_large_object_the_smallest_heap_cannot_hold_is_refused_at_once`).
fn large_refused_beside_kept(ctx: &mut AzroThread) -> Result<(), Stop> {
    step(DOUBLING_SIZES);
    let mut kept: Vec<Rooted<heap::ManagedString>> = Vec::new();
    for (len, asked) in [(64 * 1024, true), (128 * 1024, true), (256 * 1024, false)] {
        let text = vec![b'x'; len];
        match heap::new_string(ctx, &text) {
            Ok(string) => {
                if !asked {
                    return Err(failed(
                        DOUBLING_SIZES,
                        format!("{len} bytes were served where a refusal was asked"),
                    ));
                }
                for previous in kept.drain(..) {
                    held(
                        previous.remove(ctx) == Status::Ok,
                        DOUBLING_SIZES,
                        "the handle is not released",
                    )?;
                }
                kept.push(string);
            }
            Err(error) => {
                if asked {
                    return Err(Stop {
                        code: error.code(),
                        step: DOUBLING_SIZES,
                        detail: format!("{len} bytes: {}", error.text()),
                    });
                }
                held(
                    error.code() == err::OUT_OF_MEMORY,
                    DOUBLING_SIZES,
                    format!("the refusal of {len} bytes is {}", error.text()),
                )?;
            }
        }
    }
    served(DOUBLING_SIZES, heap::new_string(ctx, b"still served"))?.remove(ctx);
    step(LARGE_KEPT_SMALL);
    let small = served(LARGE_KEPT_SMALL, heap::new_string(ctx, b"still served"))?;
    let bytes = served(
        LARGE_KEPT_SMALL,
        heap::with_string_bytes(ctx, &small, <[u8]>::to_vec),
    )?;
    held(
        bytes == b"still served",
        LARGE_KEPT_SMALL,
        "the small string does not read back",
    )?;
    held(
        small.remove(ctx) == Status::Ok,
        LARGE_KEPT_SMALL,
        "the handle is not released",
    )?;
    for string in kept.drain(..) {
        held(
            string.remove(ctx) == Status::Ok,
            LARGE_KEPT_SMALL,
            "the handle is not released",
        )?;
    }
    Ok(())
}

const KEPT_LIVE: &str = "strings of 100 KiB kept until the heap is full";

/// Strings of 100 KiB are asked four times, each kept; the heap refuses the
/// third and the fourth with the error 15 at the minimum (a refusal earlier
/// is a smaller heap: one string at least is kept), and still serves a small
/// string beside the kept ones (the test
/// `large_strings_kept_live_are_refused_once_the_heap_is_full_under_the_hook`).
fn large_kept_live_full(ctx: &mut AzroThread) -> Result<(), Stop> {
    step(KEPT_LIVE);
    let mut kept = Vec::new();
    let mut count = 0usize;
    let mut refused = false;
    for _ in 0..4 {
        let text = vec![b'x'; 100 * 1024];
        if refused {
            continue;
        }
        match heap::new_string(ctx, &text) {
            Ok(string) => {
                count += 1;
                kept.push(string);
            }
            Err(error) => {
                held(
                    error.code() == err::OUT_OF_MEMORY,
                    KEPT_LIVE,
                    format!("round {count}: {}", error.text()),
                )?;
                refused = true;
            }
        }
    }
    held(
        (1..=2).contains(&count),
        KEPT_LIVE,
        format!("{count} strings of 100 KiB were served"),
    )?;
    step(LARGE_KEPT_SMALL);
    let small = served(LARGE_KEPT_SMALL, heap::new_string(ctx, b"still served"))?;
    let bytes = served(
        LARGE_KEPT_SMALL,
        heap::with_string_bytes(ctx, &small, <[u8]>::to_vec),
    )?;
    held(
        bytes == b"still served",
        LARGE_KEPT_SMALL,
        "the small string does not read back",
    )?;
    held(
        small.remove(ctx) == Status::Ok,
        LARGE_KEPT_SMALL,
        "the handle is not released",
    )?;
    for string in kept {
        held(
            string.remove(ctx) == Status::Ok,
            LARGE_KEPT_SMALL,
            "the handle is not released",
        )?;
    }
    Ok(())
}

const THREE: &str = "three strings of 80 KiB are kept";
const THREE_COLLECT: &str = "the collection over the kept strings and a small string";

/// Three strings of 80 KiB are kept, the collection over them ends, and a
/// small string is refused with the error 15 (the test
/// `a_collection_and_a_small_allocation_over_large_objects_end_at_once`).
fn three_large_strings(ctx: &mut AzroThread) -> Result<(), Stop> {
    step(THREE);
    let mut kept = Vec::new();
    for _ in 0..3 {
        kept.push(served(THREE, heap::new_string(ctx, &[b'x'; 80 * 1024]))?);
    }
    step(THREE_COLLECT);
    served(THREE_COLLECT, heap::collect(ctx))?;
    match heap::new_string(ctx, b"small") {
        Ok(string) => {
            let _ = string.remove(ctx);
            return Err(failed(
                THREE_COLLECT,
                "a small string was served where the error 15 was asked",
            ));
        }
        Err(error) => held(
            error.code() == err::OUT_OF_MEMORY,
            THREE_COLLECT,
            error.text(),
        )?,
    }
    for string in kept {
        held(
            string.remove(ctx) == Status::Ok,
            THREE_COLLECT,
            "the handle is not released",
        )?;
    }
    Ok(())
}

const APPENDS_8000: &str = "a list of 8 000 elements and its refused appends";

/// A list of 20 000 elements is refused with the error 15; a list of 8 000
/// elements is served, its appends are refused with the error 15 and its
/// elements read back; the heap serves a small string (the test
/// `under_the_smallest_heap_appends_end_with_the_error_15`).
fn list_appends_8000(ctx: &mut AzroThread) -> Result<(), Stop> {
    step(APPENDS_8000);
    let elements = vec![int_box(0); 20_000];
    let mut out = AzroValue {
        meta: 7,
        payload: 9,
    };
    let status = unsafe { azro_list_new(ctx, elements.len() as u64, elements.as_ptr(), &mut out) };
    held(
        status == err::OUT_OF_MEMORY
            && out.meta == 7
            && out.payload == 9
            && ctx.roots().live_slots() == 0,
        APPENDS_8000,
        format!(
            "the list of 20 000 elements answered {status} with the box ({}, {}) and {} live slots",
            out.meta,
            out.payload,
            ctx.roots().live_slots()
        ),
    )?;
    let elements = vec![int_box(0); 8_000];
    let full = list_box(ctx, APPENDS_8000, &elements)?;
    for _ in 0..3 {
        let value = int_box(8_000);
        let status = unsafe { azro_list_append(ctx, &full, &value) };
        held(
            status == err::OUT_OF_MEMORY,
            APPENDS_8000,
            format!("the append answered {status}"),
        )?;
        held(
            list_length(ctx, APPENDS_8000, &full)? == 8_000,
            APPENDS_8000,
            "the length moved",
        )?;
        held(
            ctx.roots().live_slots() == 1,
            APPENDS_8000,
            "a slot stays live",
        )?;
    }
    for index in [0, 4_000, 7_999] {
        let got = list_element(ctx, APPENDS_8000, &full, index)?;
        held(
            got.meta == int_box(0).meta && got.payload == 0,
            APPENDS_8000,
            "an element differs",
        )?;
    }
    let value = int_box(99);
    let status = unsafe { azro_list_set(ctx, &full, 3, &value) };
    ok(status, ctx, APPENDS_8000)?;
    let got = list_element(ctx, APPENDS_8000, &full, 3)?;
    held(
        got.payload == 99,
        APPENDS_8000,
        "the store does not read back",
    )?;
    release(ctx, APPENDS_8000, full.payload)?;
    let small = served(APPENDS_8000, heap::new_string(ctx, b"served"))?;
    let bytes = served(
        APPENDS_8000,
        heap::with_string_bytes(ctx, &small, <[u8]>::to_vec),
    )?;
    held(
        bytes == b"served",
        APPENDS_8000,
        "the heap does not serve again",
    )?;
    held(
        small.remove(ctx) == Status::Ok,
        APPENDS_8000,
        "the handle is not released",
    )
}

const SERVICE_8000: &str = "the list service over a list of 8 000 elements";

/// Through the list service: a list of two and an append, the refused append
/// of a box of no kind; a list of 8 000 elements, its refused appends and
/// its reads (the test
/// `the_list_service_appends_and_a_failed_growth_leaves_the_list`).
fn list_service_8000(ctx: &mut AzroThread) -> Result<(), Stop> {
    step(SERVICE_8000);
    let list = list_box(ctx, SERVICE_8000, &[int_box(1), int_box(2)])?;
    let status = unsafe { azro_list_append(ctx, &list, &int_box(3)) };
    ok(status, ctx, SERVICE_8000)?;
    held(
        list_length(ctx, SERVICE_8000, &list)? == 3,
        SERVICE_8000,
        "the length is not 3",
    )?;
    let status = unsafe { azro_list_append(ctx, &list, &zero()) };
    held(
        status == err::INTERNAL,
        SERVICE_8000,
        format!("the append of a box of no kind answered {status}"),
    )?;
    held(
        list_length(ctx, SERVICE_8000, &list)? == 3,
        SERVICE_8000,
        "the length moved",
    )?;
    release(ctx, SERVICE_8000, list.payload)?;
    let elements = vec![int_box(0); 8_000];
    let full = list_box(ctx, SERVICE_8000, &elements)?;
    for _ in 0..3 {
        let status = unsafe { azro_list_append(ctx, &full, &int_box(8_000)) };
        held(
            status == err::OUT_OF_MEMORY,
            SERVICE_8000,
            format!("the append answered {status}"),
        )?;
        held(
            list_length(ctx, SERVICE_8000, &full)? == 8_000,
            SERVICE_8000,
            "the length moved",
        )?;
    }
    for index in [0, 7_999] {
        let got = list_element(ctx, SERVICE_8000, &full, index)?;
        held(got.payload == 0, SERVICE_8000, "an element differs")?;
    }
    release(ctx, SERVICE_8000, full.payload)
}

const TOO_LARGE: &str = "a list of 20 000 elements is refused";

/// A list of 20 000 elements is refused with the error 15 and roots nothing;
/// a list of one element is served (the test
/// `a_list_too_large_for_the_heap_is_the_error_15`).
fn list_too_large(ctx: &mut AzroThread) -> Result<(), Stop> {
    step(TOO_LARGE);
    let elements = vec![int_box(0); 20_000];
    let mut out = AzroValue {
        meta: 7,
        payload: 9,
    };
    let status = unsafe { azro_list_new(ctx, elements.len() as u64, elements.as_ptr(), &mut out) };
    held(
        status == err::OUT_OF_MEMORY
            && out.meta == 7
            && out.payload == 9
            && ctx.roots().live_slots() == 0,
        TOO_LARGE,
        format!(
            "the list of 20 000 elements answered {status} with the box ({}, {}) and {} live slots",
            out.meta,
            out.payload,
            ctx.roots().live_slots()
        ),
    )?;
    let list = list_box(ctx, TOO_LARGE, &[int_box(1)])?;
    release(ctx, TOO_LARGE, list.payload)
}

const SMALLEST: &str = "the test of the smallest heap";

/// The test `the_smallest_heap_allocates_and_collects` as one workload: a
/// string survives a collection, a churn of small strings then a large
/// object, 400 rounds of a large object and a small string, large objects
/// kept until the error 15, strings of 8 KiB kept until the error 15, and
/// the heap serves again.
fn smallest_heap_test(ctx: &mut AzroThread) -> Result<(), Stop> {
    step(SMALLEST);
    let string = served(SMALLEST, heap::new_string(ctx, b"smallest"))?;
    served(SMALLEST, heap::collect(ctx))?;
    let bytes = served(
        SMALLEST,
        heap::with_string_bytes(ctx, &string, <[u8]>::to_vec),
    )?;
    held(
        bytes == b"smallest",
        SMALLEST,
        "the string does not read back",
    )?;
    held(
        heap::is_live(reference_of(ctx, SMALLEST, &string)?),
        SMALLEST,
        "the handle names nothing live",
    )?;
    held(
        string.remove(ctx) == Status::Ok,
        SMALLEST,
        "the handle is not released",
    )?;
    let mut keep: Option<Rooted<heap::ManagedString>> = None;
    for round in 0..20_000u32 {
        let next = served(SMALLEST, heap::new_string(ctx, &[round as u8; 64]))?;
        if let Some(previous) = keep.replace(next) {
            held(
                previous.remove(ctx) == Status::Ok,
                SMALLEST,
                "the handle is not released",
            )?;
        }
    }
    if let Some(previous) = keep.take() {
        held(
            previous.remove(ctx) == Status::Ok,
            SMALLEST,
            "the handle is not released",
        )?;
    }
    let wide = built(ctx, SMALLEST, BIG, BIG)?;
    held(
        bytes_of_box(ctx, SMALLEST, &wide)?.len() == 2 * BIG.len(),
        SMALLEST,
        "the large object does not read back",
    )?;
    release(ctx, SMALLEST, wide.payload)?;
    let mut keep: Option<AzroValue> = None;
    for round in 0..400u32 {
        let next = built(ctx, SMALLEST, BIG, BIG)?;
        let small = served(SMALLEST, heap::new_string(ctx, &[round as u8; 64]))?;
        held(
            small.remove(ctx) == Status::Ok,
            SMALLEST,
            format!("round {round}: the small string is not released"),
        )?;
        if let Some(previous) = keep.replace(next) {
            release(ctx, SMALLEST, previous.payload)?;
        }
    }
    if let Some(previous) = keep.take() {
        release(ctx, SMALLEST, previous.payload)?;
    }
    let mut strings = Vec::new();
    let mut refused = false;
    while !refused {
        match built(ctx, SMALLEST, BIG, BIG) {
            Ok(next) => {
                strings.push(next);
                if strings.len() >= 100 {
                    return Err(failed(SMALLEST, "100 large objects did not fill the heap"));
                }
            }
            Err(stop) => {
                if stop.code != err::OUT_OF_MEMORY {
                    return Err(stop);
                }
                refused = true;
            }
        }
    }
    held(!strings.is_empty(), SMALLEST, "no large object was served")?;
    for string in strings {
        release(ctx, SMALLEST, string.payload)?;
    }
    served(SMALLEST, heap::collect(ctx))?;
    let mut strings = Vec::new();
    strings.push(built(ctx, SMALLEST, TEXT, TEXT)?);
    let mut refused = false;
    while !refused {
        match built(ctx, SMALLEST, TEXT, TEXT) {
            Ok(next) => {
                strings.push(next);
                if strings.len() >= 100 {
                    return Err(failed(SMALLEST, "100 strings did not fill the heap"));
                }
            }
            Err(stop) => {
                if stop.code != err::OUT_OF_MEMORY {
                    return Err(stop);
                }
                refused = true;
            }
        }
    }
    held(
        ctx.pending_error == err::OUT_OF_MEMORY,
        SMALLEST,
        "the thread holds another code",
    )?;
    for string in strings {
        release(ctx, SMALLEST, string.payload)?;
    }
    served(SMALLEST, heap::collect(ctx))?;
    let small = built(ctx, SMALLEST, b"still ", b"served")?;
    let bytes = bytes_of_box(ctx, SMALLEST, &small)?;
    held(
        bytes == b"still served",
        SMALLEST,
        "the heap does not serve again",
    )?;
    release(ctx, SMALLEST, small.payload)?;
    held(ctx.roots().live_slots() == 0, SMALLEST, "a slot stays live")
}

const FILL: &str = "live strings fill the heap";
const READ: &str = "the live strings read back";
const RECLAIMED: &str = "the release of the live strings and the collection";
const TEXT: &[u8] = &[b'l'; 4096];

/// Live data fills the heap and is refused with the error 15: strings of
/// 8 KiB kept live until the heap refuses one, read back, then released,
/// collected, and the heap serves again.
fn live_data_fills_the_heap(ctx: &mut AzroThread) -> Result<(), Stop> {
    step(FILL);
    let mut strings: Vec<Rooted<heap::ManagedString>> = Vec::new();
    let stopped: Result<(), Stop> = loop {
        match heap::concat(
            ctx,
            StringOperand::Static(TEXT),
            StringOperand::Static(TEXT),
        ) {
            Ok((next, _)) => {
                strings.push(next);
                if strings.len() >= 200 {
                    break Err(failed(FILL, "200 strings did not fill the heap"));
                }
            }
            Err(error) => {
                break Err(Stop {
                    code: error.code(),
                    step: FILL,
                    detail: error.text(),
                });
            }
        }
    };
    if let Err(stop) = stopped
        && !(stop.code == err::OUT_OF_MEMORY && !strings.is_empty())
    {
        return Err(stop);
    }
    held(
        ctx.pending_error == err::OUT_OF_MEMORY,
        FILL,
        format!("the thread holds the code {}", ctx.pending_error),
    )?;
    step(READ);
    for string in &strings {
        let bytes = served(READ, heap::with_string_bytes(ctx, string, <[u8]>::to_vec))?;
        held(
            bytes.len() == 2 * TEXT.len() && bytes.iter().all(|&byte| byte == b'l'),
            READ,
            format!("{} bytes read back", bytes.len()),
        )?;
    }
    served(READ, heap::collect(ctx))?;
    held(
        ctx.roots().live_slots() == strings.len(),
        READ,
        "a live string was released by the collection",
    )?;
    step(RECLAIMED);
    for string in strings {
        held(
            string.remove(ctx) == Status::Ok,
            RECLAIMED,
            "a handle is not released",
        )?;
    }
    served(RECLAIMED, heap::collect(ctx))?;
    // The reclamation is bound by the heap serving a string of the size of
    // the live ones again. `is_live` on the address of a released object
    // answered live at some sizes after two collections while a string of
    // 128 KiB was served: the answer comes from the mark bits of the space,
    // not from the reclamation.
    let (again, _) = served(
        RECLAIMED,
        heap::concat(
            ctx,
            StringOperand::Static(TEXT),
            StringOperand::Static(TEXT),
        ),
    )?;
    held(
        again.remove(ctx) == Status::Ok,
        RECLAIMED,
        "the handle is not released",
    )?;
    let small = built(ctx, RECLAIMED, b"still ", b"served")?;
    let bytes = bytes_of_box(ctx, RECLAIMED, &small)?;
    held(
        bytes == b"still served",
        RECLAIMED,
        "the heap does not serve again",
    )?;
    release(ctx, RECLAIMED, small.payload)
}

const DOUBLING: &str = "the doubling concatenation";

/// A string doubles at each round through R18, one live at a time, until the
/// heap refuses with the error 15; the heap still serves a small string.
fn concat_doubles(ctx: &mut AzroThread) -> Result<(), Stop> {
    step(DOUBLING);
    let mut current = built(ctx, DOUBLING, b"x", b"x")?;
    let mut rounds = 0usize;
    let status = loop {
        rounds += 1;
        let mut next = zero();
        let status = unsafe { azro_str_concat(ctx, &current, &current, &mut next) };
        if status != err::OK {
            break status;
        }
        held(
            (next.meta >> 8) as usize == 2usize << rounds.min(62),
            DOUBLING,
            format!("round {rounds}: {} bytes", (next.meta >> 8) as usize),
        )?;
        release(ctx, DOUBLING, current.payload)?;
        current = next;
    };
    held(
        status == err::OUT_OF_MEMORY && rounds >= 10,
        DOUBLING,
        format!("the status {status} after {rounds} rounds"),
    )?;
    held(
        ctx.pending_error == err::OUT_OF_MEMORY,
        DOUBLING,
        format!("the thread holds the code {}", ctx.pending_error),
    )?;
    let small = built(ctx, DOUBLING, b"still ", b"served")?;
    let bytes = bytes_of_box(ctx, DOUBLING, &small)?;
    held(
        bytes == b"still served",
        DOUBLING,
        "the heap does not serve again",
    )?;
    release(ctx, DOUBLING, small.payload)?;
    release(ctx, DOUBLING, current.payload)
}

const APPENDS: &str = "the appends of a list";
const LIST_READ: &str = "the reads of the list and the collection";

/// A list grows by appends until the heap refuses one with the error 15; its
/// elements read back; it is released and the heap serves again.
fn list_growth(ctx: &mut AzroThread) -> Result<(), Stop> {
    step(APPENDS);
    let list = served(APPENDS, heap::new_list(ctx, 8))?;
    let mut appended = 0usize;
    let status = loop {
        match heap::list_append(ctx, &list, int(appended as u64)) {
            Ok(_) => appended += 1,
            Err(error) => break error,
        }
        if appended >= 200_000 {
            return Err(failed(APPENDS, "200 000 appends did not fill the heap"));
        }
    };
    held(
        status.code() == err::OUT_OF_MEMORY && appended > 0,
        APPENDS,
        format!("{appended} appends, then {status:?}"),
    )?;
    step(LIST_READ);
    held(
        served(LIST_READ, heap::list_len(ctx, &list))? == appended,
        LIST_READ,
        "the length differs from the count of the appends",
    )?;
    for index in [0, appended / 2, appended - 1] {
        held(
            served(LIST_READ, heap::list_get(ctx, &list, index))?.payload == index as u64,
            LIST_READ,
            format!("the element {index} does not read back"),
        )?;
    }
    served(LIST_READ, heap::list_set(ctx, &list, 3, int(99)))?;
    held(
        served(LIST_READ, heap::list_get(ctx, &list, 3))?.payload == 99,
        LIST_READ,
        "the store does not read back",
    )?;
    held(
        list.remove(ctx) == Status::Ok,
        LIST_READ,
        "the handle is not released",
    )?;
    served(LIST_READ, heap::collect(ctx))?;
    let small = served(LIST_READ, heap::new_string(ctx, b"served"))?;
    let bytes = served(
        LIST_READ,
        heap::with_string_bytes(ctx, &small, <[u8]>::to_vec),
    )?;
    held(
        bytes == b"served",
        LIST_READ,
        "the heap does not serve again",
    )?;
    held(
        small.remove(ctx) == Status::Ok,
        LIST_READ,
        "the handle is not released",
    )
}

const STRINGS_INTO_LIST: &str = "the built strings into a list";
const LIST_AFTER_PAUSE: &str = "the list reads back after a collection";

/// Built strings stored into a list until the heap is full, kept live by
/// their handles; the list reads back after a collection; everything is
/// released and the heap serves again.
fn list_of_strings(ctx: &mut AzroThread) -> Result<(), Stop> {
    step(STRINGS_INTO_LIST);
    let list = served(STRINGS_INTO_LIST, heap::new_list(ctx, 8))?;
    let mut strings: Vec<Rooted<heap::ManagedString>> = Vec::new();
    loop {
        let text = format!("string {}", strings.len());
        let string = match heap::new_string(ctx, text.as_bytes()) {
            Ok(string) => string,
            Err(error) if error == HeapError::OutOfMemory && !strings.is_empty() => break,
            Err(error) => {
                return Err(Stop {
                    code: error.code(),
                    step: STRINGS_INTO_LIST,
                    detail: error.text(),
                });
            }
        };
        let reference = reference_of(ctx, STRINGS_INTO_LIST, &string)?;
        served(
            STRINGS_INTO_LIST,
            heap::list_append(ctx, &list, Element::referenced(kind::STR, reference)),
        )?;
        strings.push(string);
        if strings.len() >= 2_000 {
            break;
        }
    }
    step(LIST_AFTER_PAUSE);
    served(LIST_AFTER_PAUSE, heap::collect(ctx))?;
    for (index, string) in strings.iter().enumerate() {
        let element = served(LIST_AFTER_PAUSE, heap::list_get(ctx, &list, index))?;
        let bytes = served(
            LIST_AFTER_PAUSE,
            heap::with_string_reference(ctx, element.reference, <[u8]>::to_vec),
        )?;
        held(
            element.reference == reference_of(ctx, LIST_AFTER_PAUSE, string)?
                && bytes == format!("string {index}").as_bytes(),
            LIST_AFTER_PAUSE,
            format!("the element {index} does not read back"),
        )?;
    }
    served(LIST_AFTER_PAUSE, heap::collect(ctx))?;
    for string in strings {
        held(
            string.remove(ctx) == Status::Ok,
            LIST_AFTER_PAUSE,
            "a handle is not released",
        )?;
    }
    held(
        list.remove(ctx) == Status::Ok,
        LIST_AFTER_PAUSE,
        "the handle is not released",
    )?;
    served(LIST_AFTER_PAUSE, heap::collect(ctx))?;
    let small = served(LIST_AFTER_PAUSE, heap::new_string(ctx, b"still served"))?;
    let bytes = served(
        LIST_AFTER_PAUSE,
        heap::with_string_bytes(ctx, &small, <[u8]>::to_vec),
    )?;
    held(
        bytes == b"still served",
        LIST_AFTER_PAUSE,
        "the heap does not serve again",
    )?;
    held(
        small.remove(ctx) == Status::Ok,
        LIST_AFTER_PAUSE,
        "the handle is not released",
    )
}

const INSERTS: &str = "the insertions into a dict";
const KEY_AFTER_PAUSE: &str = "the built key after a collection and a growth";

/// A dict holds a built string as a key and grows by insertions until the
/// heap refuses one with the error 15 (at least two growths of its storage);
/// the key survives the collection and reads back; the dict is released and
/// the heap serves again.
fn dict_growth(ctx: &mut AzroThread) -> Result<(), Stop> {
    step(INSERTS);
    let dict = served(INSERTS, heap::new_dict(ctx, heap::FIRST_DICT_CAPACITY))?;
    let string = served(INSERTS, heap::new_string(ctx, b"built key"))?;
    let key = Element::referenced(kind::STR, reference_of(ctx, INSERTS, &string)?);
    served(INSERTS, heap::dict_set(ctx, &dict, key, int(1)))?;
    held(
        string.remove(ctx) == Status::Ok,
        INSERTS,
        "the handle is not released",
    )?;
    let mut inserted = 0usize;
    let mut growths = 0usize;
    let status = loop {
        match heap::dict_set(ctx, &dict, int(inserted as u64), int(inserted as u64 + 100)) {
            Ok(None) => inserted += 1,
            Ok(Some(_old)) => {
                inserted += 1;
                growths += 1;
            }
            Err(error) => break error,
        }
        if inserted >= 200_000 {
            return Err(failed(INSERTS, "200 000 insertions did not fill the heap"));
        }
    };
    held(
        status.code() == err::OUT_OF_MEMORY && growths >= 2,
        INSERTS,
        format!("{inserted} insertions, {growths} growths, then {status:?}"),
    )?;
    step(KEY_AFTER_PAUSE);
    served(KEY_AFTER_PAUSE, heap::collect(ctx))?;
    let probe = Element::immediate(
        u64::from(kind::STR_STATIC) | ((b"built key".len() as u64) << 8),
        b"built key".as_ptr() as u64,
    );
    held(
        served(KEY_AFTER_PAUSE, heap::dict_has(ctx, &dict, probe))?
            && served(KEY_AFTER_PAUSE, heap::dict_get(ctx, &dict, probe))? == int(1),
        KEY_AFTER_PAUSE,
        "the built key is not found after the collection",
    )?;
    served(KEY_AFTER_PAUSE, heap::collect(ctx))?;
    held(
        served(KEY_AFTER_PAUSE, heap::dict_has(ctx, &dict, probe))?,
        KEY_AFTER_PAUSE,
        "the built key is not found after the second collection",
    )?;
    held(
        dict.remove(ctx) == Status::Ok,
        KEY_AFTER_PAUSE,
        "the handle is not released",
    )?;
    served(KEY_AFTER_PAUSE, heap::collect(ctx))?;
    let small = served(KEY_AFTER_PAUSE, heap::new_string(ctx, b"still served"))?;
    let bytes = served(
        KEY_AFTER_PAUSE,
        heap::with_string_bytes(ctx, &small, <[u8]>::to_vec),
    )?;
    held(
        bytes == b"still served",
        KEY_AFTER_PAUSE,
        "the heap does not serve again",
    )?;
    held(
        small.remove(ctx) == Status::Ok,
        KEY_AFTER_PAUSE,
        "the handle is not released",
    )
}

const CYCLE_BUILT: &str = "two lists that contain each other";
const CYCLE_KEPT: &str = "the collection that keeps the cycle";
const CYCLE_RECLAIMED: &str = "the collection that reclaims the cycle";

/// A cycle of two lists survives a collection and is reclaimed by the next
/// full pause once nothing roots it.
fn cycle_collected(ctx: &mut AzroThread) -> Result<(), Stop> {
    step(CYCLE_BUILT);
    let first = served(CYCLE_BUILT, heap::new_list(ctx, 4))?;
    let second = served(CYCLE_BUILT, heap::new_list(ctx, 4))?;
    let second_reference = reference_of(ctx, CYCLE_BUILT, &second)?;
    served(
        CYCLE_BUILT,
        heap::list_append(
            ctx,
            &first,
            Element::referenced(kind::LIST, second_reference),
        ),
    )?;
    let first_reference = reference_of(ctx, CYCLE_BUILT, &first)?;
    served(
        CYCLE_BUILT,
        heap::list_append(
            ctx,
            &second,
            Element::referenced(kind::LIST, first_reference),
        ),
    )?;
    step(CYCLE_KEPT);
    served(CYCLE_KEPT, heap::collect(ctx))?;
    let a = reference_of(ctx, CYCLE_KEPT, &first)?;
    let b = reference_of(ctx, CYCLE_KEPT, &second)?;
    held(
        heap::is_live(a) && heap::is_live(b),
        CYCLE_KEPT,
        "a list of the cycle is not live after the collection",
    )?;
    held(
        served(CYCLE_KEPT, heap::list_get(ctx, &first, 0))? == Element::referenced(kind::LIST, b),
        CYCLE_KEPT,
        "the first list no longer names the second",
    )?;
    held(
        first.remove(ctx) == Status::Ok,
        CYCLE_KEPT,
        "the handle is not released",
    )?;
    held(
        second.remove(ctx) == Status::Ok,
        CYCLE_KEPT,
        "the handle is not released",
    )?;
    step(CYCLE_RECLAIMED);
    served(CYCLE_RECLAIMED, heap::collect(ctx))?;
    held(
        !heap::is_live(a) && !heap::is_live(b),
        CYCLE_RECLAIMED,
        "the cycle is not reclaimed",
    )?;
    held(
        ctx.pending_error == err::OK,
        CYCLE_RECLAIMED,
        format!("the thread holds the code {}", ctx.pending_error),
    )
}

const REGISTERED: &str = "a string registered in the global table";
const GLOBAL_AFTER_PAUSE: &str = "the global handle after a collection";
const GLOBAL_RELEASED: &str = "the release of the global handle";

/// A built string registered in the global table (a module-level binding)
/// survives a collection and a comparison; the global handle is released and
/// the heap serves again.
fn global_handle(ctx: &mut AzroThread) -> Result<(), Stop> {
    step(REGISTERED);
    let string = built(ctx, REGISTERED, b"azro ", b"global")?;
    let global = served(REGISTERED, heap::global_register(ctx, string.payload))?;
    release(ctx, REGISTERED, string.payload)?;
    held(
        ctx.roots().live_slots() == 0 && heap::global_live_slots() == 1,
        REGISTERED,
        "the frame holds a slot or the table holds none",
    )?;
    let binding = AzroValue {
        meta: string.meta,
        payload: global,
    };
    step(GLOBAL_AFTER_PAUSE);
    served(GLOBAL_AFTER_PAUSE, heap::collect(ctx))?;
    let bytes = bytes_of_box(ctx, GLOBAL_AFTER_PAUSE, &binding)?;
    held(
        bytes == b"azro global",
        GLOBAL_AFTER_PAUSE,
        "the global handle does not read back after the collection",
    )?;
    let mut longer = zero();
    let status = unsafe { azro_str_concat(ctx, &binding, &static_box(b" root"), &mut longer) };
    ok(status, ctx, GLOBAL_AFTER_PAUSE)?;
    let bytes = bytes_of_box(ctx, GLOBAL_AFTER_PAUSE, &longer)?;
    held(
        bytes == b"azro global root",
        GLOBAL_AFTER_PAUSE,
        "the concatenation does not read back",
    )?;
    release(ctx, GLOBAL_AFTER_PAUSE, longer.payload)?;
    step(GLOBAL_RELEASED);
    served(GLOBAL_RELEASED, heap::global_release(ctx, global))?;
    served(GLOBAL_RELEASED, heap::collect(ctx))?;
    let small = served(GLOBAL_RELEASED, heap::new_string(ctx, b"still served"))?;
    let bytes = served(
        GLOBAL_RELEASED,
        heap::with_string_bytes(ctx, &small, <[u8]>::to_vec),
    )?;
    held(
        bytes == b"still served",
        GLOBAL_RELEASED,
        "the heap does not serve again",
    )?;
    held(
        small.remove(ctx) == Status::Ok,
        GLOBAL_RELEASED,
        "the handle is not released",
    )
}

/// The static descriptor of the closures: one parameter, the entry answers
/// its argument.
fn descriptor() -> &'static AzroFnDesc {
    let param: &'static AzroParam = Box::leak(Box::new(AzroParam {
        name: b"x".as_ptr(),
        name_len: 1,
        has_default: 0,
        reserved: [0; 7],
    }));
    Box::leak(Box::new(AzroFnDesc {
        name: b"<lambda 1:2>".as_ptr(),
        name_len: 12,
        param_count: 1,
        params: param as *const AzroParam,
        entry: Some(first_argument as AzroEntry),
        env: std::ptr::null_mut(),
    }))
}

unsafe extern "C" fn first_argument(
    _ctx: *mut AzroThread,
    _argc: u64,
    argv: *const AzroValue,
    _kwargc: u64,
    _kwargv: *const AzroKwarg,
) -> AzroValue {
    // R13 prefixes the environment of the closure to its arguments.
    // SAFETY: the descriptor declares one parameter, so `argv` addresses it.
    unsafe { *argv.add(1) }
}

const CLOSURES: &str = "the loop of closures over a captured list";
const CAPTURE_KEPT: &str = "the captured list of a kept closure after a collection";

/// Closures capturing a list are built and called through R13 in a loop;
/// the capture of a kept closure reads back after a collection.
fn closures(ctx: &mut AzroThread) -> Result<(), Stop> {
    let mut kept: Option<(AzroValue, AzroValue)> = None;
    step(CLOSURES);
    for round in 0..1_000u32 {
        let elements = [int_box(1), int_box(i64::from(round))];
        let list = list_box(ctx, CLOSURES, &elements)?;
        let mut closure = zero();
        let status = unsafe { azro_closure_new(ctx, descriptor(), 1, &list, &mut closure) };
        ok(status, ctx, CLOSURES)?;
        let argument = int_box(i64::from(round) + 7);
        let mut out = zero();
        let status =
            unsafe { azro_dy_call(ctx, &closure, 1, &argument, 0, std::ptr::null(), &mut out) };
        ok(status, ctx, CLOSURES)?;
        held(
            out.meta == argument.meta && out.payload == argument.payload,
            CLOSURES,
            format!(
                "R13 does not hand the entry its argument: {:#x} {} for {:#x} {}",
                out.meta, out.payload, argument.meta, argument.payload
            ),
        )?;
        if let Some((previous_list, previous_closure)) = kept.replace((list, closure)) {
            release(ctx, CLOSURES, previous_closure.payload)?;
            release(ctx, CLOSURES, previous_list.payload)?;
        }
    }
    let (list, closure) = kept.take().expect("a closure is kept");
    step(CAPTURE_KEPT);
    served(CAPTURE_KEPT, heap::collect(ctx))?;
    let captured = captured(ctx, CAPTURE_KEPT, &closure, 0)?;
    served(CAPTURE_KEPT, heap::list_of_handle(ctx, captured.payload))?;
    let mut length = 0u64;
    let status = unsafe { azro_list_len(ctx, &captured, &mut length) };
    ok(status, ctx, CAPTURE_KEPT)?;
    held(
        length == 2,
        CAPTURE_KEPT,
        "the captured list lost its length",
    )?;
    release(ctx, CAPTURE_KEPT, captured.payload)?;
    release(ctx, CAPTURE_KEPT, closure.payload)?;
    release(ctx, CAPTURE_KEPT, list.payload)
}

const SERVICES: &str = "the loop of the string services";

/// The string services (R52 to R55, R57) over a built string, in a loop.
fn string_services(ctx: &mut AzroThread) -> Result<(), Stop> {
    step(SERVICES);
    for round in 0..2_000u32 {
        let string = built(ctx, SERVICES, b"abc", b"def")?;
        let mut out = zero();
        let status = unsafe { azro_str_len(ctx, &string, &mut out) };
        ok(status, ctx, SERVICES)?;
        held(out.payload == 6, SERVICES, "the length is not 6")?;
        let index = i64::from(round % 6);
        let mut got = zero();
        let status = unsafe { azro_str_get(ctx, &string, index, &mut got) };
        ok(status, ctx, SERVICES)?;
        let bytes = bytes_of_box(ctx, SERVICES, &got)?;
        let characters: [&[u8]; 6] = [b"a", b"b", b"c", b"d", b"e", b"f"];
        held(
            bytes == characters[(round % 6) as usize],
            SERVICES,
            format!("round {round}: the character at {index} does not read back"),
        )?;
        release(ctx, SERVICES, got.payload)?;
        let mut slice = zero();
        let status = unsafe { azro_str_slice(ctx, &string, 1, 4, 1, &mut slice) };
        ok(status, ctx, SERVICES)?;
        let bytes = bytes_of_box(ctx, SERVICES, &slice)?;
        held(bytes == b"bcd", SERVICES, "the slice does not read back")?;
        release(ctx, SERVICES, slice.payload)?;
        let count = round % 7 + 1;
        let mut repeated = zero();
        let status = unsafe { azro_str_repeat(ctx, &string, i64::from(count), &mut repeated) };
        ok(status, ctx, SERVICES)?;
        let bytes = bytes_of_box(ctx, SERVICES, &repeated)?;
        held(
            bytes.len() == 6 * count as usize,
            SERVICES,
            "the repetition has another length",
        )?;
        release(ctx, SERVICES, repeated.payload)?;
        let mut name = zero();
        let status = unsafe { azro_type_name(ctx, &string, &mut name) };
        ok(status, ctx, SERVICES)?;
        let bytes = bytes_of_box(ctx, SERVICES, &name)?;
        held(bytes == b"str", SERVICES, "the name of the type differs")?;
        release(ctx, SERVICES, name.payload)?;
        release(ctx, SERVICES, string.payload)?;
    }
    Ok(())
}

const UNBOUND: &str = "the unbinding of the state and a new state on the thread";
const MARKED: &str = "the collection over the state that was unbound";
const SHUTDOWN: &str = "the shutdown (R2)";

/// The lifecycle of a thread state of the heap's tests: the state of R1
/// allocates and is unbound, a new state binds on the same thread and
/// allocates, the collection through it ends (the entry of the unbound state
/// is marked, so no pause waits for it), and the heap shuts down.
fn lifecycle(ctx: &mut AzroThread) -> Result<(), Stop> {
    step(ALLOCATED);
    let first = served(ALLOCATED, heap::new_string(ctx, b"first life"))?;
    held(
        first.remove(ctx) == Status::Ok,
        ALLOCATED,
        "the handle is not released",
    )?;
    step(UNBOUND);
    heap::unbind(ctx);
    let mut fresh = AzroThread::new(DEFAULT_MAX_CALL_DEPTH);
    served(UNBOUND, heap::bind(&mut fresh))?;
    let second = served(UNBOUND, heap::new_string(&mut fresh, b"second life"))?;
    step(MARKED);
    served(MARKED, heap::collect(&mut fresh))?;
    let bytes = served(
        MARKED,
        heap::with_string_bytes(&mut fresh, &second, <[u8]>::to_vec),
    )?;
    held(
        bytes == b"second life",
        MARKED,
        "the string does not read back",
    )?;
    held(
        second.remove(&mut fresh) == Status::Ok,
        MARKED,
        "the handle is not released",
    )?;
    held(fresh.roots().live_slots() == 0, MARKED, "a slot stays live")?;
    step(SHUTDOWN);
    heap::unbind(&mut fresh);
    served(SHUTDOWN, heap::shutdown())
}
