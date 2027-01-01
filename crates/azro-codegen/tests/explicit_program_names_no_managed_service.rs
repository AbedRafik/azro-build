//! The property P of the card AZ-0152 (a condition of the Suite A of the
//! benchmark mandate of the owner; `llvm23-1`): a program of the explicit
//! memory domain names no service of the managed heap in its lowered text.
//! The program goes through the native entry ([`compile_source`]) and the
//! default pipeline: the text before the pipeline is the lowering itself,
//! and the text after it is what the object is emitted from.
//!
//! The property is bound for the two programs compiled here, `probe` and
//! `m1`, and for them alone: a program of the domain is any `mem explicit`
//! function, and one that holds a construct neither of the two holds is
//! outside what this test states.
//!
//! The services are the declarations of `abi.rs`. The lowering declares
//! every service in every module (`Abi::declare` in `lower.rs`), so the text
//! before the pipeline names the managed services in declarations that no
//! instruction uses: there, a managed service may appear on its `declare`
//! line alone. After the pipeline an unused declaration is gone: there, a
//! managed service may not appear at all. Every other name of the runtime in
//! a non-declaration line is one of the classified services, so that a new
//! service used by an explicit program fails the test until it is classified
//! here. The lowering reads no source position, so no name depends on the
//! lines of the file.
//!
//! The services whose work is the managed heap, in the declarations of
//! `abi.rs`, are the closed list [`MANAGED`], each with the reason it is
//! one: the concatenation, the release of a handle and the comparison of two
//! string boxes (R18, R19, R22), and the five services of the list (R23 to
//! R27). A service that reaches the heap is one of them whether or not it
//! allocates: the length of a list (R24) reads its container through the
//! handle, and the write of an element (R26) stores behind the barrier of
//! the collector. The print R3 and the annotation check R16 are in
//! [`ORDINARY`]: the print reads a managed string only when it is given one,
//! and the check reads the kind byte of a box alone and records the error 8.
//! A managed service used by an explicit program fails the test with the
//! reason of the service.
//!
//! The names of the runtime all carry `azro`, and a callee without it would
//! escape that reading: so every callee of a `call` is read, before and after
//! the pipeline, and must be a function the module defines or a service of
//! the closed list [`EXPLICIT`], [`ORDINARY`], [`LIBRARY`] and [`PIPELINE`].
//! A callee that is none of them fails the test, and a `call` whose callee
//! is not read fails it too.
//!
//! The reading of the callees has two limits. It reads the `call` lines of
//! the text alone: a function the text reaches in another way, taken as a
//! pointer or by an `invoke`, is not read as a callee here (one with `azro`
//! in its name is still met by the reading of the names; one without it is
//! met by no reading). And it reads the text, not the object: the code
//! emission may add below the text a call the text does not name (a libcall,
//! for a copy of memory or an operation the target lacks), and the undefined
//! symbols of the object are not read, so the test states nothing about
//! them.

#![cfg(feature = "llvm23-1")]

use std::sync::{Mutex, MutexGuard};

use azro_codegen::abi;
use azro_codegen::{CompileOptions, Optimization, compile_source};

/// LLVM's target initialisation is not a per-context service: the tests of
/// this binary take this lock so that they do not initialise it concurrently.
static LLVM: Mutex<()> = Mutex::new(());

fn lock() -> MutexGuard<'static, ()> {
    LLVM.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

/// The services of the managed heap, from the declarations of `abi.rs`, each
/// with why it is one: a service that allocates on the managed heap, may
/// collect, registers or releases a root, or reaches the heap through a
/// handle (a read, or a store behind the barrier of the collector) is work
/// of the collector. None is on the path of an explicit program.
const MANAGED: &[(&str, &str)] = &[
    (
        abi::R18_STR_CONCAT,
        "builds its result on the managed heap, roots it in a new handle of the thread \
         and may collect",
    ),
    (
        abi::R19_RELEASE_HANDLE,
        "releases a root: the slot of the handle leaves the root structure",
    ),
    (
        abi::R22_STR_CMP,
        "reads a managed string through its handle: the root structure of the thread \
         is on the path",
    ),
    (
        abi::R23_LIST_NEW,
        "builds its list on the managed heap, roots its container in a new handle \
         of the thread and may collect",
    ),
    (
        abi::R24_LIST_LEN,
        "reads the length of the list in the header of its container, through its handle",
    ),
    (
        abi::R25_LIST_GET,
        "reads the list through its handle, and an element that carries a handle comes \
         back under a new root of the calling frame, released through R19",
    ),
    (
        abi::R26_LIST_SET,
        "reads the list through its handle and stores the element behind the barrier of \
         the collector",
    ),
    (
        abi::R27_LIST_APPEND,
        "may allocate a new storage on the managed heap when the list grows, and may \
         collect",
    ),
];

/// The services of the explicit memory (AZ-0145), as the lowering calls
/// them: the program is expected to name both.
const EXPLICIT: &[(&str, &str)] = &[
    (abi::R20_MEM_BLOCK_ALLOC, "call i32 @azro_mem_block_alloc("),
    (
        abi::R21_MEM_BLOCK_RELEASE,
        "call void @azro_mem_block_release(",
    ),
];

/// The ordinary services: the operations of a program that are no work of
/// the collector.
const ORDINARY: &[(&str, &str)] = &[
    // The print of one value; it reads a managed string through its handle
    // only when it is given one.
    (abi::R3_PRINT_VALUE, "print"),
    // Integer floor division and remainder.
    (abi::R5_FLOOR_DIV_I64, "floor division"),
    (abi::R6_REM_I64, "remainder"),
    // Raises an error the lowering detects itself (a division by zero).
    (abi::R7_RAISE, "raise"),
    // The comparison of two static strings by their borrowed pair: no
    // managed value. The lowering compares inline and calls it no more.
    (abi::R17_STR_CMP_STATIC, "static strings"),
    // The annotation check, called before the read or the write of an
    // element of a list whose index the lowering cannot prove an `int`: it
    // reads the kind byte of a box and records the error 8, and reaches no
    // handle and no object of the heap.
    (abi::R16_ERR_TYPE_CHECK, "the annotation check"),
    // The floor and the power of two doubles: intrinsics, no runtime service.
    (abi::LLVM_FLOOR_F64, "floor"),
    (abi::LLVM_POW_F64, "power"),
];

/// The callees of the C library that the lowering may give a program: they
/// carry no name of the runtime, so the reading of the names with `azro`
/// does not see them. `memcmp` compares the bytes of two static strings
/// (ABI 3.4); the pipeline renames it `bcmp` when only the equality of the
/// bytes is read (`lowering_comparison.rs`).
const LIBRARY: &[(&str, &str)] = &[
    ("memcmp", "the bytes of two static strings"),
    (
        "bcmp",
        "`memcmp` when only the equality of the bytes is read",
    ),
];

/// The intrinsics the default pipeline adds around a frame slot of a
/// function it inlines: the marks of the lifetime of the slot. They are
/// marks for the compiler, which lowers them to no instruction, and no
/// service of the runtime is called.
const PIPELINE: &[(&str, &str)] = &[
    (
        "llvm.lifetime.start.p0",
        "opens the lifetime of a frame slot",
    ),
    (
        "llvm.lifetime.end.p0",
        "closes the lifetime of a frame slot",
    ),
];

/// The first program of the plan of AZ-0145 (its section 4.1): an owner
/// allocated, read directly and through a loan, released at its last use.
const PROBE: &str = "fn probe() mem explicit -> int:\n    own o = alloc int(21)\n    let r = &o\n    \
                     let d = *o\n    let t = *r\n    return d + t\n\n? probe()\n";

/// The fixture M1: two owner locals, one allocation under a condition and
/// its release under a drop flag.
const M1: &str = "fn m1(c: int) mem explicit -> int:\n    own a = alloc int(1)\n    let r = &a\n    \
                  own o\n    if c != 0\n        o = alloc int(7)\n        r = &o\n    \
                  let t = *r\n    return t\n\n? m1(0)\n? m1(1)\n";

/// The options of a compilation named `tag`: the default pipeline, a
/// directory of its own.
fn options(tag: &str) -> CompileOptions {
    CompileOptions {
        optimization: Optimization::Default,
        out_dir: std::env::temp_dir().join(format!("azro-az0152-{tag}-{}", std::process::id())),
        stem: "program".to_owned(),
        target_triple: None,
    }
}

/// `source` through the native entry, named `tag`.
fn compile(tag: &str, source: &str) -> azro_codegen::CompiledSlice {
    let options = options(tag);
    let compiled = compile_source(source, tag, &options)
        .unwrap_or_else(|error| panic!("{tag}: the source does not compile: {error}"));
    let _ = std::fs::remove_dir_all(&options.out_dir);
    compiled
}

/// The names that carry `azro` in `text`, sorted and listed once: the
/// services, the generated functions, the constants and the types of the
/// ABI. A name is a run of letters, digits, `_`, `.` and `$`.
fn azro_names(text: &str) -> Vec<String> {
    let mut names: Vec<String> = text
        .split(|c: char| !(c.is_ascii_alphanumeric() || matches!(c, '_' | '.' | '$')))
        .filter(|word| word.contains("azro"))
        .map(str::to_owned)
        .collect();
    names.sort();
    names.dedup();
    names
}

/// The names that carry `azro` in the lines of `text` that are not
/// declarations: what the module uses.
fn used_names(text: &str) -> Vec<String> {
    let used: Vec<&str> = text
        .lines()
        .filter(|line| !line.trim_start().starts_with("declare "))
        .collect();
    azro_names(&used.join("\n"))
}

/// Whether `name` is a name of the runtime that the lowering may give an
/// explicit program.
fn classified(name: &str) -> bool {
    name == abi::PROGRAM_ENTRY
        || name == abi::ABI_VERSION_SYMBOL
        // The private constant that holds the address of the version marker
        // (ABI 7): the reference every module carries, explicit or not.
        || name == "azro.abi.version"
        || name.starts_with("azro_fn_")
        || name.starts_with(abi::STR_CONSTANT_PREFIX)
        || matches!(name, "azro.value" | "azro.thread")
        || EXPLICIT.iter().any(|(service, _)| *service == name)
        || ORDINARY.iter().any(|(service, _)| *service == name)
}

/// Whether `callee` is a service of the closed list: one the lowering or the
/// pipeline may call from an explicit program, with or without `azro` in its
/// name.
fn classified_callee(callee: &str) -> bool {
    [EXPLICIT, ORDINARY, LIBRARY, PIPELINE]
        .iter()
        .any(|services| services.iter().any(|(service, _)| *service == callee))
}

/// Whether the line is a `call` instruction: `call` is its opcode, once the
/// value it defines and the marker `tail`, `musttail` or `notail` are taken
/// off.
fn is_call(line: &str) -> bool {
    let mut rest = line.trim_start();
    if rest.starts_with('%') {
        let Some((_, after)) = rest.split_once('=') else {
            return false;
        };
        rest = after.trim_start();
    }
    rest = rest
        .strip_prefix("tail ")
        .or_else(|| rest.strip_prefix("musttail "))
        .or_else(|| rest.strip_prefix("notail "))
        .unwrap_or(rest);
    rest.starts_with("call ")
}

/// The name, without its `@`, that precedes a group of parentheses at the
/// top level of `line`, if a name does: the function of a `define`, the
/// callee of a `call`. A group preceded by anything else is a type written
/// in full (`i32 (ptr, i64)`) or an attribute (`memory(read)`); the groups
/// inside a group are those of its arguments.
fn name_before_group(line: &str) -> Option<&str> {
    let mut depth = 0usize;
    for (at, byte) in line.bytes().enumerate() {
        match byte {
            b'(' => {
                if depth == 0 {
                    let before = line[..at].trim_end();
                    let start = before.rfind(char::is_whitespace).map_or(0, |at| at + 1);
                    if before[start..].starts_with('@') {
                        return Some(&before[start + 1..]);
                    }
                }
                depth += 1;
            }
            b')' => depth = depth.saturating_sub(1),
            _ => {}
        }
    }
    None
}

/// The names of the functions `text` defines: the name of every line that
/// opens a definition.
fn defined_names(text: &str) -> Vec<&str> {
    text.lines()
        .filter(|line| line.starts_with("define "))
        .filter_map(name_before_group)
        .collect()
}

#[test]
fn an_explicit_program_names_no_service_of_the_managed_heap() {
    let _guard = lock();
    for (tag, source, allocations, releases) in [("probe", PROBE, 1usize, 1usize), ("m1", M1, 2, 3)]
    {
        let compiled = compile(tag, source);
        for (stage, text) in [
            ("before the pipeline", compiled.ir_before.as_str()),
            ("after the pipeline", compiled.ir_after.as_str()),
        ] {
            assert!(
                text.contains("@azro_program_main("),
                "{tag}, {stage}: the text is the module of the program:\n{text}"
            );
            // No managed service is used: its name is on no line but a
            // declaration.
            for (service, why) in MANAGED {
                assert!(
                    !used_names(text).iter().any(|name| name == service),
                    "{tag}, {stage}: `{service}` is used, and it {why}:\n{text}"
                );
            }
            // The services of the explicit memory are on the path.
            for (service, call) in EXPLICIT {
                assert!(
                    text.contains(call) && used_names(text).iter().any(|name| name == service),
                    "{tag}, {stage}: no `{call}`:\n{text}"
                );
            }
            // Every name of the runtime that is used is classified.
            for name in used_names(text) {
                assert!(
                    classified(&name),
                    "{tag}, {stage}: `{name}` is a service of the runtime no test classified:\n{text}"
                );
            }
            // Every callee of a `call` is read, and is a function the module
            // defines or a service of the closed list: a callee without
            // `azro` in its name is seen here, where the names with `azro`
            // do not reach.
            let defined = defined_names(text);
            let calls: Vec<(&str, Option<&str>)> = text
                .lines()
                .filter(|line| is_call(line))
                .map(|line| (line, name_before_group(line)))
                .collect();
            for (line, callee) in &calls {
                assert!(
                    callee.is_some_and(|callee| {
                        defined.contains(&callee) || classified_callee(callee)
                    }),
                    "{tag}, {stage}: a `call` whose callee is not read, or is neither a function \
                     of the module nor a service classified here:\n{line}\n{text}"
                );
            }
            // The reading of the callees sees the calls the text holds: those
            // of the allocation and of the release.
            for (service, _) in EXPLICIT {
                assert!(
                    calls.iter().any(|(_, callee)| *callee == Some(*service)),
                    "{tag}, {stage}: `{service}` is called and its call was not read:\n{text}"
                );
            }
        }
        // Before the pipeline the calls are those of the forms of the
        // program: one allocation per `own`, as many releases as the plan
        // has entries (the counts of `explicit_native.rs`).
        for (service, call) in EXPLICIT {
            assert_eq!(
                compiled.ir_before.matches(call).count(),
                if *service == abi::R20_MEM_BLOCK_ALLOC {
                    allocations
                } else {
                    releases
                },
                "{tag}: `{call}` before the pipeline"
            );
        }
        // After the pipeline the unused declarations are gone: a managed
        // service is named nowhere, not even in a declaration.
        for (service, why) in MANAGED {
            assert!(
                !azro_names(&compiled.ir_after)
                    .iter()
                    .any(|name| name == service),
                "{tag}: `{service}` is still named after the pipeline, and it {why}:\n{}",
                compiled.ir_after
            );
        }
    }
}
