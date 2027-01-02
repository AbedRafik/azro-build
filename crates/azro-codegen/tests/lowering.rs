//! The lowering with LLVM 23.1 (`llvm23-1`): every fixture lowers, the
//! LLVM verifier accepts the module before and after the default pipeline,
//! the IR has the constructs of the mapping, and the rest of the Typed IR is
//! refused with a diagnostic that names the instruction.
//!
//! The tests read the IR as LLVM prints it. LLVM's builder folds an
//! operation whose operands are all constants, so the fixtures, whose
//! operands are constants, hold the folded values; the instructions of the
//! mapping are read on the parameters of a function built for that purpose.

#![cfg(feature = "llvm23-1")]

mod common;

use std::collections::BTreeSet;
use std::path::PathBuf;
use std::sync::Mutex;

use azro_codegen::abi;
use azro_codegen::lower::lower_module;
use azro_codegen::{CodegenError, CompileOptions, LoweringError, Optimization, compile_slice};
use azro_ir::{BinaryOp, ErrorCode, Kind, Op, SlotDecl, Type, UnaryOp, ValueId};
use common::{FnBuilder, fixtures, module};
use inkwell::context::Context;

/// LLVM's target initialisation is not a per-context service: the tests of
/// this binary take this lock so that they do not initialise it concurrently.
static LLVM: Mutex<()> = Mutex::new(());

fn lock() -> std::sync::MutexGuard<'static, ()> {
    LLVM.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

fn options(tag: &str, optimization: Optimization) -> CompileOptions {
    CompileOptions {
        optimization,
        out_dir: std::env::temp_dir().join(format!("azro-codegen-{tag}-{}", std::process::id())),
        stem: tag.to_owned(),
        target_triple: None,
    }
}

fn fixture(name: &str) -> azro_ir::Module {
    fixtures()
        .into_iter()
        .find(|(fixture, _)| *fixture == name)
        .expect("a fixture")
        .1
}

fn text_of(fixture: &azro_ir::Module) -> String {
    let context = Context::create();
    lower_module(&context, fixture)
        .unwrap_or_else(|error| panic!("{}: {error}", fixture.name))
        .print_to_string()
        .to_string()
}

fn compile(fixture: &azro_ir::Module, optimization: Optimization) -> azro_codegen::CompiledSlice {
    let options = options(&fixture.name, optimization);
    let _ = std::fs::remove_dir_all(&options.out_dir);
    let compiled = compile_slice(fixture, &options).unwrap_or_else(|error| {
        panic!(
            "fixture {} does not compile: {error} ({error:?})",
            fixture.name
        )
    });
    for path in [
        &compiled.ir_before_path,
        &compiled.ir_after_path,
        &compiled.object_path,
    ] {
        assert!(path.is_file(), "{} is missing", path.display());
    }
    let object = std::fs::read(&compiled.object_path).expect("the object file");
    assert!(
        object
            .windows(abi::PROGRAM_ENTRY.len())
            .any(|window| window == abi::PROGRAM_ENTRY.as_bytes()),
        "the object exports {}",
        abi::PROGRAM_ENTRY
    );
    compiled
}

fn cleanup(compiled: &azro_codegen::CompiledSlice) {
    let _ = std::fs::remove_dir_all(
        compiled
            .ir_before_path
            .parent()
            .unwrap_or(&PathBuf::from(".")),
    );
}

/// The int arithmetic instructions of a module text, as `(opcode, tail)`:
/// `tail` is what follows the opcode on the line, the type and the operands
/// or a flag written before them (`add nsw i64 %a, %b`). The `nuw` of a
/// struct `getelementptr` comes from LLVM's own builder and is not one of
/// them.
fn arithmetic(text: &str) -> Vec<(&str, &str)> {
    text.lines()
        .filter_map(|line| line.split_once(" = "))
        .filter_map(|(_, operation)| {
            let (opcode, tail) = operation.split_once(' ')?;
            matches!(
                opcode,
                "add" | "sub" | "mul" | "shl" | "lshr" | "ashr" | "sdiv" | "udiv" | "srem" | "urem"
            )
            .then_some((opcode, tail))
        })
        .collect()
}

#[test]
fn every_fixture_lowers_verifies_and_compiles_with_the_default_pipeline() {
    let _guard = lock();
    let (major, minor, _patch) = inkwell::support::get_llvm_version();
    assert_eq!(
        (major, minor),
        (23, 1),
        "the `llvm23-1` feature must link LLVM 23.1.x"
    );
    let mut lowered_operations: BTreeSet<String> = BTreeSet::new();
    let mut printing = 0;
    for (name, fixture) in fixtures() {
        let context = Context::create();
        let lowered = lower_module(&context, &fixture)
            .unwrap_or_else(|error| panic!("fixture {name}: {error}"));
        lowered.verify().unwrap_or_else(|message| {
            panic!(
                "fixture {name}: the LLVM verifier rejected the lowered module: {}",
                message.to_string()
            )
        });
        let text = lowered.print_to_string().to_string();
        assert!(
            text.contains("define void @azro_program_main(ptr"),
            "fixture {name}: no program entry:\n{text}"
        );
        // AR-1: the int operations wrap, so no instruction carries `nsw`
        // or `nuw`.
        for (opcode, tail) in arithmetic(&text) {
            assert!(
                !tail.starts_with("nsw ") && !tail.starts_with("nuw "),
                "fixture {name}: {opcode} carries a flag: {opcode} {tail}\n{text}"
            );
            lowered_operations.insert(opcode.to_owned());
        }
        assert!(
            !text.contains(" undef") && !text.contains(" poison"),
            "fixture {name}: undef or poison:\n{text}"
        );
        // A module that prints has the box type and declares R3; a fixture
        // such as `int_div_by_zero` boxes nothing and needs neither.
        let prints = fixture.functions.iter().any(|function| {
            function.blocks.iter().any(|block| {
                block
                    .instrs
                    .iter()
                    .any(|instr| matches!(instr.op, Op::Print { .. }))
            })
        });
        if prints {
            printing += 1;
            assert!(
                text.contains("%azro.value = type { i64, i64 }"),
                "fixture {name}: the box type:\n{text}"
            );
            assert!(
                text.contains("declare i32 @azro_io_print_value(ptr, ptr)"),
                "fixture {name}: R3:\n{text}"
            );
        }
        drop(lowered);
        let compiled = compile(&fixture, Optimization::Default);
        println!(
            "fixture {name}: LLVM {}, object {} bytes, IR {} -> {} bytes, {}",
            compiled.llvm_version,
            std::fs::metadata(&compiled.object_path).map_or(0, |meta| meta.len()),
            compiled.ir_before.len(),
            compiled.ir_after.len(),
            compiled.object_path.display()
        );
        cleanup(&compiled);
    }
    // The check above read the three wrapping operations on operands that
    // are not constants; it is not vacuous.
    for opcode in ["add", "sub", "mul"] {
        assert!(
            lowered_operations.contains(opcode),
            "no fixture lowers {opcode} on runtime operands"
        );
    }
    assert!(printing > 0, "no fixture prints");
}

/// The rows of the mapping on operands that are not constants: `fn @ops(%a:
/// int, %b: int, %c: bool) -> none` applies every int and bool operation of
/// the slice to its parameters and passes the bool to `@take`. Returns the
/// module and the LLVM instruction each operation lowers to, without its
/// result name.
fn operations() -> (azro_ir::Module, Vec<&'static str>) {
    let mut take = FnBuilder::new("take", &[("c", Type::Bool)], Type::None);
    take.ret(None);

    let mut ops = FnBuilder::new(
        "ops",
        &[("a", Type::Int), ("b", Type::Int), ("c", Type::Bool)],
        Type::None,
    );
    let a = ValueId::new("a".to_owned());
    let b = ValueId::new("b".to_owned());
    let c = ValueId::new("c".to_owned());
    // `%0` is the context and `%1` to `%3` the parameters; the lowering
    // turns the bool parameter into `%6 = icmp ne i8 %3, 0`.
    let mut expected = Vec::new();
    for (op, instruction) in [
        (BinaryOp::IAdd, "add i64 %1, %2"),
        (BinaryOp::ISub, "sub i64 %1, %2"),
        (BinaryOp::IMul, "mul i64 %1, %2"),
        (BinaryOp::BAnd, "and i64 %1, %2"),
        (BinaryOp::BOr, "or i64 %1, %2"),
        (BinaryOp::BXor, "xor i64 %1, %2"),
        (BinaryOp::IEq, "icmp eq i64 %1, %2"),
        (BinaryOp::INe, "icmp ne i64 %1, %2"),
        (BinaryOp::ILt, "icmp slt i64 %1, %2"),
        (BinaryOp::ILe, "icmp sle i64 %1, %2"),
        (BinaryOp::IGt, "icmp sgt i64 %1, %2"),
        (BinaryOp::IGe, "icmp sge i64 %1, %2"),
    ] {
        ops.binary(op, &a, &b);
        expected.push(instruction);
    }
    for (op, instruction) in [
        (BinaryOp::BEq, "icmp eq i1 %6, %6"),
        (BinaryOp::BNe, "icmp ne i1 %6, %6"),
        (BinaryOp::BAnd, "and i1 %6, %6"),
        (BinaryOp::BOr, "or i1 %6, %6"),
        (BinaryOp::BXor, "xor i1 %6, %6"),
    ] {
        ops.binary(op, &c, &c);
        expected.push(instruction);
    }
    ops.ineg(&a);
    expected.push("sub i64 0, %1");
    ops.unary(UnaryOp::BNot, &a);
    expected.push("xor i64 %1, -1");
    ops.truthy(&a);
    expected.push("icmp ne i64 %1, 0");
    // A bool argument leaves as one byte (ABI 4.1).
    ops.call("take", &[&c], Type::None);
    expected.push("zext i1 %6 to i8");
    ops.ret(None);
    (module("ops", vec![take.finish(), ops.finish()]), expected)
}

#[test]
fn the_ir_has_the_constructs_of_the_mapping() {
    let _guard = lock();

    // AR-1: on constants the operation folds to the wrapped value; the
    // smallest int (`-9223372036854775807 - 1`) folds inside two of them.
    let wrap = text_of(&fixture("int_wrap_add"));
    for (operation, wrapped) in [
        ("the largest int plus one", "-9223372036854775808"),
        ("the largest int plus itself", "-2"),
        ("the smallest int plus itself", "0"),
        ("the smallest int plus -1", "9223372036854775807"),
    ] {
        assert!(
            wrap.contains(&format!("store %azro.value {{ i64 1, i64 {wrapped} }}")),
            "{operation} does not wrap to {wrapped}:\n{wrap}"
        );
    }

    // The instructions of the mapping on operands that are not constants,
    // and a bool at a function boundary.
    let (operations, expected) = operations();
    let text = text_of(&operations);
    let take = abi::mangle_function("ops", "take");
    assert!(
        text.contains(" = icmp ne i8 %3, 0\n"),
        "a bool parameter arrives as one byte (ABI 4.1):\n{text}"
    );
    for instruction in &expected {
        assert!(
            text.contains(&format!(" = {instruction}\n")),
            "{instruction} is not lowered:\n{text}"
        );
    }
    assert!(
        text.contains(&format!("call void @{take}(ptr %0, i8 %7)")),
        "a bool argument leaves as one byte:\n{text}"
    );
    assert!(
        text.contains(&format!("define internal void @{take}(ptr %0, i8 %1) {{")),
        "the callee takes the byte:\n{text}"
    );

    // R5 and R6: the service is called with the context and the out slot,
    // and its status is tested and branched on before the result is read.
    let division = text_of(&fixture("int_floor_division"));
    let call = division
        .find("call i32 @azro_num_floor_div_i64(ptr %0, i64 10, i64 3, ptr %out.1)")
        .expect("the first division calls R5");
    let read = call
        + division[call..]
            .find("load i64, ptr %out.1")
            .expect("the result is read from the out slot");
    let between = &division[call..read];
    assert!(
        between.contains("icmp ne i32 %1, 0")
            && between.contains("br i1 %2, label %b_err, label %ok2"),
        "the status is tested and the error edge taken before the result is read:\n{between}"
    );
    assert!(
        !division.contains(" sdiv "),
        "R5 is the reference implementation: {division}"
    );
    let remainder = text_of(&fixture("int_modulo"));
    assert!(
        remainder.contains("call i32 @azro_num_rem_i64(ptr %0, i64 10, i64 3, ptr %out.1)"),
        "R6:\n{remainder}"
    );
    assert!(
        !remainder.contains(" srem "),
        "R6 is the reference implementation: {remainder}"
    );

    // 4.1, ABI 4.1 and the depth bracket of a function other than the module.
    let recursion = text_of(&fixture("fn_recursion_factorial"));
    let factorial = abi::mangle_function("fn_recursion_factorial", "factorial");
    assert!(
        recursion.contains(&format!(
            "define internal i64 @{factorial}(ptr %0, i64 %1) {{"
        )),
        "the static form of 4.1:\n{recursion}"
    );
    assert!(
        recursion.contains("phi i64 [ 1, %b_then ], [ %v6, %ok1 ]"),
        "the block parameter lowers to a phi:\n{recursion}"
    );
    assert!(
        recursion.contains(&format!("call i64 @{factorial}(ptr %0, i64 %v4)")),
        "the recursive call:\n{recursion}"
    );
    assert!(
        recursion.contains("call i32 @azro_err_raise(ptr %0, i32 5)"),
        "the depth bracket raises code 5:\n{recursion}"
    );
    assert!(
        recursion.contains("icmp ugt i64 %new_depth, %max_depth"),
        "the depth of the call is compared with the maximum:\n{recursion}"
    );
    for (field, index) in [
        ("pending_error", "0"),
        ("call_depth", "2"),
        ("max_call_depth", "3"),
    ] {
        assert!(
            recursion.contains(&format!("%azro.thread, ptr %0, i32 0, i32 {index}\n")),
            "the thread field {field}:\n{recursion}"
        );
    }
    assert!(
        recursion.contains("ret i64 0"),
        "the error return is the zero value:\n{recursion}"
    );
    assert!(
        recursion.contains("define void @azro_program_main(ptr %0) {"),
        "the program entry is external and returns nothing:\n{recursion}"
    );

    // ABI 4.1: a bool at a function boundary is one byte.
    let booleans = text_of(&fixture("fn_recursion_depth_200"));
    let even = abi::mangle_function("fn_recursion_depth_200", "is_even");
    assert!(
        booleans.contains(&format!("define internal i8 @{even}(ptr %0, i64 %1) {{")),
        "a bool result is one byte:\n{booleans}"
    );
    assert!(
        booleans.contains("ret i8 1") && booleans.contains("ret i8 0"),
        "true and the error return are bytes:\n{booleans}"
    );
    assert!(
        booleans.contains("icmp ne i8 %v6, 0")
            && booleans.contains("zext i1 %10 to i8")
            && booleans.contains("ret i8 %11"),
        "a bool call result arrives as a byte and a bool return leaves as one:\n{booleans}"
    );

    // A box passed as a block parameter, and the box built from the zero box.
    let joins = text_of(&fixture("logic_short_circuit"));
    assert!(
        joins.contains("phi %azro.value [ { i64 3, i64 0 }, %b_short_5f_and ], [ %9, %ok2 ]"),
        "the short-circuit edge of `and` passes false as a box:\n{joins}"
    );
    assert!(
        joins.contains("phi %azro.value [ { i64 3, i64 1 }, %b_short_5f_or ], [ %10, %ok6 ]"),
        "the short-circuit edge of `or` passes true as a box:\n{joins}"
    );
    assert!(
        joins.contains("insertvalue %azro.value { i64 1, i64 0 }, i64 %v6, 1"),
        "the box is built from the zero box:\n{joins}"
    );

    // 4.6: a comparison of constants folds to its bool box, the kind 3 and
    // the value: `1 == 1`, `1 == 2`, ..., `2 >= 2`, `1 >= 2`, `-1 < 0`.
    let comparisons = text_of(&fixture("int_comparisons"));
    let truths = comparisons
        .lines()
        .filter_map(|line| line.strip_prefix("  store %azro.value { i64 3, i64 "))
        .map(|rest| &rest[..1])
        .collect::<String>();
    assert_eq!(
        truths, "1010101010101",
        "the thirteen comparisons in order:\n{comparisons}"
    );

    // R3: the print slots are allocated in the entry block, the box is
    // stored and the service is called with the context.
    let printed = text_of(&fixture("int_literals"));
    let slot = printed
        .find(" = alloca %azro.value, align 8")
        .expect("a print slot");
    let body = printed.find("br label %body").expect("the prologue");
    assert!(
        slot < body,
        "the print slot is allocated before the body:\n{printed}"
    );
    assert!(
        printed.contains("store %azro.value { i64 1, i64 42 }, ptr %print.slot.7, align 4")
            && printed.contains("call i32 @azro_io_print_value(ptr %0, ptr %print.slot.7)"),
        "the box of 42 is stored and printed:\n{printed}"
    );

    // A block parameter of a loop head: one phi with an incoming value per
    // edge, and the increment on it.
    let looped = text_of(&fixture("while_break_continue"));
    assert!(
        looped.contains("phi i64 [ 0, %body ], [ %v3, %b_head ], [ %v3, %ok2 ]"),
        "the loop head's parameter:\n{looped}"
    );
    assert!(
        looped.contains(" = add i64 %vhead_5f_i, 1\n"),
        "the increment on the parameter:\n{looped}"
    );

    let body_only = text_of(&fixture("int_literals"));
    assert!(
        body_only.contains("br label %body"),
        "the module body has a prologue without a bracket: {body_only}"
    );
    assert!(
        !body_only.contains("old_depth"),
        "no depth bracket in the module body: {body_only}"
    );
}

/// The module body which prints each literal of `texts`, every one inside
/// one expression: `const.str`, `box` to `dynamic`, `print`.
fn printed_strings(texts: &[&str]) -> azro_ir::Module {
    let mut f = FnBuilder::new("module", &[], Type::None);
    for text in texts {
        let value = f.cstr(text);
        f.print_str(&value);
    }
    f.ret(None);
    module("strings", vec![f.finish()])
}

/// The store of the box of a static string as LLVM prints it before the
/// passes (3.3): the kind byte and the byte length above it in `meta`, the
/// address of the first byte of the constant `@azro.str.<n>` in the payload;
/// without the name of the slot, which LLVM numbers.
fn str_box(text: &str, constant: usize) -> String {
    let meta = abi::kind_code(Kind::StrStatic) | ((text.len() as u64) << abi::STR_STATIC_LEN_SHIFT);
    format!(
        "store %azro.value {{ i64 {meta}, i64 ptrtoint (ptr @{}{constant} to i64) }}, ptr %print.slot.",
        abi::STR_CONSTANT_PREFIX
    )
}

/// The lines of a module text which define a string constant.
fn string_constants(text: &str) -> Vec<&str> {
    let prefix = format!("@{}", abi::STR_CONSTANT_PREFIX);
    text.lines()
        .filter(|line| line.starts_with(&prefix))
        .collect()
}

#[test]
fn a_string_constant_is_a_private_constant_boxed_and_printed() {
    let _guard = lock();
    let text = text_of(&printed_strings(&["héllo"]));

    // ABI 3.2: the bytes in UTF-8, six for five characters, without a
    // terminator, in a private constant of the module.
    assert!(
        text.contains(&format!(
            "@{}1 = private constant [6 x i8] c\"h\\C3\\A9llo\", align 1\n",
            abi::STR_CONSTANT_PREFIX
        )),
        "the bytes of the literal:\n{text}"
    );
    assert_eq!(
        string_constants(&text).len(),
        1,
        "one literal, one constant:\n{text}"
    );

    // ABI 3.3: the box `AZVK_STR_STATIC`, stored in the slot of the print.
    assert!(
        text.contains(&str_box("héllo", 1)),
        "the box of the literal:\n{text}"
    );

    // R3 writes the bytes and the line: the call with the context and the
    // slot, then the test of its status and the edge to the error block.
    assert!(
        text.contains("declare i32 @azro_io_print_value(ptr, ptr)"),
        "R3 is declared:\n{text}"
    );
    let call = text
        .find("call i32 @azro_io_print_value(ptr %0, ptr %print.slot.")
        .expect("the call of R3");
    let mut following = text[call..].lines().skip(1);
    let test = following.next().expect("the status of R3 is tested");
    // The comparison has a result name, which LLVM numbers: `%2 = icmp ne`.
    assert!(
        test.trim_start().contains(" = icmp ne i32 "),
        "the status of R3 is tested first:\n{text}"
    );
    let branch = following.next().expect("the error edge of the print");
    assert!(
        branch.contains("br i1 ") && branch.contains(", label %b_err, label %ok"),
        "a failing print takes the error edge:\n{text}"
    );
    assert_eq!(
        text.matches("call i32 @azro_io_print_value(").count(),
        1,
        "one print, one call:\n{text}"
    );
    assert!(
        !text.contains("azro_io_write"),
        "the lowered module names the retired write service nowhere, neither \
         in a declaration nor in a call: the bytes and the line go through R3 \
         alone:\n{text}"
    );
}

#[test]
fn the_same_literal_is_one_constant_and_the_empty_literal_has_no_byte() {
    let _guard = lock();
    let text = text_of(&printed_strings(&["héllo", "", "héllo"]));

    // The literal is the key: three prints, two constants.
    let constants = string_constants(&text);
    assert_eq!(constants.len(), 2, "two distinct literals:\n{text}");
    assert!(
        constants[0].starts_with(&format!(
            "@{}1 = private constant [6 x i8] c\"h\\C3\\A9llo\"",
            abi::STR_CONSTANT_PREFIX
        )),
        "{}",
        constants[0]
    );
    assert!(
        constants[1].starts_with(&format!(
            "@{}2 = private constant [0 x i8] ",
            abi::STR_CONSTANT_PREFIX
        )),
        "the empty literal is a constant without a byte:\n{}",
        constants[1]
    );
    // The same address for the two prints of `héllo`; the empty box has
    // the kind alone: its length is zero and its address is not null.
    assert_eq!(
        text.matches(&str_box("héllo", 1)).count(),
        2,
        "the two prints share the constant:\n{text}"
    );
    assert!(
        text.contains(&str_box("", 2)),
        "the box of the empty literal:\n{text}"
    );
}

/// The module body which prints each float of `numbers`, every one inside one
/// expression: `const.float`, `box` to `dynamic`, `print`.
fn printed_floats(numbers: &[f64]) -> azro_ir::Module {
    let mut f = FnBuilder::new("module", &[], Type::None);
    for number in numbers {
        let value = f.cfloat(*number);
        f.print_float(&value);
    }
    f.ret(None);
    module("floats", vec![f.finish()])
}

/// Whether `text` holds the `double` constant of `value`: LLVM writes the
/// decimal that reads back as the same value (`2.500000e+00`, `decimal`) or,
/// failing that, the 64 bits of the value in hex.
fn has_double(text: &str, decimal: &str, value: f64) -> bool {
    let lower = text.to_ascii_lowercase();
    lower.contains(&decimal.to_ascii_lowercase())
        || lower.contains(&format!("0x{:016x}", value.to_bits()))
}

#[test]
fn a_float_constant_is_a_double_boxed_with_its_bit_pattern_and_printed() {
    let _guard = lock();
    let text = text_of(&printed_floats(&[2.5, 4.0]));

    // ABI 3.3: the box `AZVK_FLOAT`, stored in the slot of the print: the
    // kind byte alone in `meta`, and the bit pattern of the double in the
    // payload. The lowering bitcasts the `double` to `i64`; on a constant
    // LLVM folds that cast into the integer of the bits (4612811918334230528
    // is the pattern of 2.5), never into the integer value of the number.
    let box_of = |number: f64| {
        format!(
            "store %azro.value {{ i64 2, i64 {} }}, ptr %print.slot.",
            number.to_bits()
        )
    };
    assert!(text.contains(&box_of(2.5)), "the box of 2.5:\n{text}");
    assert!(text.contains(&box_of(4.0)), "the box of 4.0:\n{text}");
    assert_eq!(
        text.matches("store %azro.value { i64 2, i64 ").count(),
        2,
        "one float box per print:\n{text}"
    );

    // R3 prints each box: the call with the context and the slot, then the
    // test of its status. No conversion and no second service: the runtime
    // builds the text from the bits.
    assert!(
        text.contains("declare i32 @azro_io_print_value(ptr, ptr)"),
        "R3 is declared:\n{text}"
    );
    assert_eq!(
        text.matches("call i32 @azro_io_print_value(ptr %0, ptr %print.slot.")
            .count(),
        2,
        "one call of R3 per float:\n{text}"
    );
    assert_eq!(
        text.matches(" = icmp ne i32 ").count(),
        2,
        "the status of each call is tested:\n{text}"
    );
    assert!(
        !text.contains("azro_io_write")
            && !text.contains("fpext")
            && !text.contains("fptrunc")
            && !text.contains("fptoui")
            && !text.contains("sitofp"),
        "the double is neither converted nor written by another service:\n{text}"
    );
}

/// `fn @echo(x: float) -> float` passes its parameter to a block, prints it
/// and returns it; the module body calls it with a constant and prints the
/// result. A function that prints raises, so `@echo` has its error return.
fn float_boundaries() -> azro_ir::Module {
    let mut echo = FnBuilder::new("echo", &[("x", Type::Float)], Type::Float);
    let x = ValueId::new("x".to_owned());
    echo.jump("next", &[&x]);
    let next = echo.block("next", &[("y", Type::Float)]);
    echo.print_float(&next[0]);
    echo.ret(Some(&next[0]));
    let echo = echo.finish();
    let mut f = FnBuilder::new("module", &[], Type::None);
    let value = f.cfloat(2.5);
    let echoed = f.call("echo", &[&value], Type::Float);
    f.print_float(&echoed);
    f.ret(None);
    module("m", vec![echo, f.finish()])
}

/// A float is the scalar `double` of ABI 4.1 wherever its type says `float`:
/// a parameter, a block argument, an argument and the result of a call, and
/// the value returned; the error return returns `0.0`.
#[test]
fn a_float_crosses_the_boundaries_as_a_double() {
    let _guard = lock();
    let text = text_of(&float_boundaries());
    let echo = abi::mangle_function("m", "echo");

    // The signature: the parameter and the result are `double`s.
    assert!(
        text.contains(&format!("define internal double @{echo}(ptr %0, double %")),
        "the function takes and returns a double:\n{text}"
    );
    // The edge to the block: one `phi` of `double` for its parameter.
    assert!(
        text.contains("phi double [ "),
        "the block parameter is a phi of double:\n{text}"
    );
    // The call: the constant is the argument and the result is a `double`.
    assert!(
        text.contains(&format!("call double @{echo}(ptr %0, double ")),
        "the call passes a double:\n{text}"
    );
    // The returns: the block parameter on the normal path, `0.0` on the
    // error return (ABI 4.1), never `undef` or `poison`.
    assert!(
        text.lines()
            .any(|line| line.trim_start().starts_with("ret double %")),
        "the normal return:\n{text}"
    );
    let error_return = text
        .lines()
        .find(|line| line.trim_start().starts_with("ret double 0"))
        .unwrap_or_else(|| panic!("the error return of @{echo}:\n{text}"));
    assert!(
        has_double(error_return, "0.000000e+00", 0.0),
        "the error return returns 0.0:\n{text}"
    );
    assert!(
        !text.contains(" undef") && !text.contains(" poison"),
        "no undefined value:\n{text}"
    );
    // The two prints box a `double` that is not a constant (the block
    // parameter and the result of the call): the `bitcast` is an instruction
    // on the named value, where the constant of the module body folded.
    assert_eq!(
        text.matches("bitcast double %").count(),
        2,
        "the box of a float value bitcasts it:\n{text}"
    );
    assert_eq!(
        text.matches("call i32 @azro_io_print_value(").count(),
        2,
        "one print in @echo and one in the module body:\n{text}"
    );
}

#[test]
fn the_default_pipeline_runs_and_keeps_the_module_verified() {
    let _guard = lock();
    let compiled = compile(&fixture("while_loop"), Optimization::Default);
    assert_ne!(
        compiled.ir_before, compiled.ir_after,
        "the pipeline transforms the module"
    );
    assert_eq!(
        std::fs::read_to_string(&compiled.ir_before_path).expect("the IR file"),
        compiled.ir_before
    );
    assert_eq!(
        std::fs::read_to_string(&compiled.ir_after_path).expect("the IR file"),
        compiled.ir_after
    );
    let unoptimised = compile(&fixture("while_loop"), Optimization::None);
    assert_eq!(unoptimised.ir_before, unoptimised.ir_after, "no pass runs");
    cleanup(&compiled);
    cleanup(&unoptimised);
}

/// What a refusal must say: the variant, the position and the instruction.
fn assert_refused(error: CodegenError, instruction: &str, position: &str) {
    let CodegenError::Lowering(LoweringError::Unsupported {
        position: found,
        instruction: found_instruction,
        reason,
    }) = error
    else {
        panic!("the lowering must refuse {instruction}, got {error:?}");
    };
    assert_eq!(
        found, position,
        "the refusal names the position of {instruction}"
    );
    assert!(
        found_instruction.contains(instruction),
        "{found_instruction}"
    );
    assert!(!reason.is_empty());
}

/// Compiles `module` and expects the compiler to refuse it: the error is
/// returned and nothing is written.
fn refused(module: &azro_ir::Module, options: &CompileOptions) -> CodegenError {
    let _ = std::fs::remove_dir_all(&options.out_dir);
    let error = compile_slice(module, options).expect_err("the compiler must refuse the module");
    assert!(!options.out_dir.exists(), "a refused module writes nothing");
    error
}

#[test]
fn an_instruction_outside_the_slice_is_refused_with_its_position() {
    let _guard = lock();
    let options = options("refused", Optimization::None);

    // A shift whose count is not a constant in `0..=63`: its error edge
    // goes through R12, which the runtime does not implement (a constant
    // count lowers: see `the_shifts_the_null_value_and_a_str_result_lower`).
    let mut f = FnBuilder::new("module", &[], Type::None);
    let one = f.cint(1);
    let count = f.cint(64);
    f.binary(BinaryOp::IShl, &one, &count);
    f.ret(None);
    let CodegenError::Lowering(LoweringError::Unsupported {
        position,
        instruction,
        reason,
    }) = refused(&module("m", vec![f.finish()]), &options)
    else {
        panic!("a shift of 64 must be refused by the lowering");
    };
    assert_eq!(
        position, "@module/entry/2",
        "the shift is the third instruction"
    );
    assert_eq!(instruction, "ishl on int and int");
    assert!(reason.contains("0..=63"), "{reason}");

    // A negative count reads as a large unsigned value: refused as well.
    let mut f = FnBuilder::new("module", &[], Type::None);
    let one = f.cint(1);
    let count = f.cint(-1);
    f.binary(BinaryOp::IShr, &one, &count);
    f.ret(None);
    assert_refused(
        refused(&module("m", vec![f.finish()]), &options),
        "ishr on int and int",
        "@module/entry/2",
    );

    // A float is lowered as a constant, boxed and printed; its truthiness
    // (`fcmp une`) stays outside the slice.
    let mut f = FnBuilder::new("module", &[], Type::None);
    let value = f.cfloat(2.5);
    f.truthy(&value);
    f.ret(None);
    assert_refused(
        refused(&module("m", vec![f.finish()]), &options),
        "truthy",
        "@module/entry/1",
    );

    // `ipow` with the result `union(int, float)` passes the verifier (R1: a
    // row of `ipow`) and is refused by the lowering: its result is a box,
    // outside the slice (the result `int` lowers: see
    // `the_power_of_an_int_by_a_constant_exponent_is_a_wrapping_loop`).
    let mut f = FnBuilder::new("module", &[], Type::None);
    let base = f.cint(1);
    let exponent = f.cint(2);
    f.binary_typed(
        BinaryOp::IPow,
        &base,
        &exponent,
        Some(Type::Union(vec![Type::Int, Type::Float])),
    );
    f.ret(None);
    assert_refused(
        refused(&module("m", vec![f.finish()]), &options),
        "ipow on int and int",
        "@module/entry/2",
    );

    // `print` of a value that is not a box never reaches the lowering: the
    // verifier refuses it first (R5).
    let mut f = FnBuilder::new("module", &[], Type::None);
    let one = f.cint(1);
    f.print(&one);
    f.ret(None);
    let error = refused(&module("m", vec![f.finish()]), &options);
    let CodegenError::Lowering(LoweringError::TypedIr(report)) = &error else {
        panic!("print of an int fails R5, got {error:?}");
    };
    assert!(
        report.contains("R5")
            && report.contains("@module/entry/1:")
            && report
                .contains("print takes a box, union(...) or dynamic for operand 1 and got int"),
        "{report}"
    );

    // A parameter of type `function` is in the slice since AZ-0066 (slice
    // 1): it crosses the boundary as the box of a function value, and the
    // native run of `syntax_first_class_functions` covers it.

    // A module-level slot is lowered since AZ-0149, by the module body
    // alone: the shape refused now is a `store.box` into one from another
    // function. The position is the instruction.
    let slot = azro_ir::SlotId::new("x".to_owned());
    let mut body = FnBuilder::new("module", &[], Type::None);
    body.ret(None);
    let body = body.finish();
    let mut f = FnBuilder::new("f", &[], Type::None);
    let one = f.cint(1);
    let boxed = f.boxed(&one, Type::Dynamic);
    f.ret(None);
    let mut function = f.finish();
    function.blocks[0].instrs.push(azro_ir::Instruction {
        result: None,
        ty: None,
        op: Op::StoreBox {
            slot: slot.clone(),
            operand: boxed,
        },
        loc: azro_ir::SourceLoc::new(1, 1),
    });
    let slotted = azro_ir::Module {
        classes: Vec::new(),
        name: "m".to_owned(),
        slots: vec![SlotDecl {
            name: slot,
            comment: None,
        }],
        functions: vec![body, function],
    };
    assert_refused(refused(&slotted, &options), "store.box $x", "@f/entry/2");
}

/// The truthiness of a `str` is `len != 0` (AZ-0213): the `truthy` of a
/// `str` constant held in the function, the borrowed pair, lowers as the
/// comparison of its length with zero, which the builder folds: a function
/// returning the condition returns its byte, `1` for `"x"` alone, and no
/// service is called (the declaration of R54 is in every module; its call is
/// what counts). A `str` that crossed a boundary is its box: the
/// translation reads its length through `str.len`, a raising row (see
/// `the_shifts_the_null_value_and_a_str_result_lower`).
#[test]
fn the_truthiness_of_a_str_constant_is_its_length_against_zero() {
    let _guard = lock();
    for (text, truthy) in [("x", true), ("", false)] {
        // The truthiness of a str: a function returns it, so it is built.
        let mut f = FnBuilder::new("f", &[], Type::Bool);
        let constant = f.cstr(text);
        let condition = f.truthy(&constant);
        f.ret(Some(&condition));
        let lowered = text_of(&module("m", vec![f.finish()]));
        assert_eq!(lowered.contains("ret i8 1"), truthy, "{text:?}: {lowered}");
        assert!(
            !lowered.contains("call i64 @azro_str_len("),
            "{text:?}: {lowered}"
        );
    }
}

/// A `str` that crossed a boundary is its box, and `truthy` raises nothing: a
/// box at `truthy` stays refused by the lowering, where the translation reads
/// it through the raising row of `str.len` (AZ-0213).
#[test]
fn the_truthiness_of_a_str_box_stays_refused_by_the_lowering() {
    let _guard = lock();
    let options = options("refused-str-box", Optimization::None);
    let mut f = FnBuilder::new("f", &[("s", Type::Str)], Type::None);
    let s = ValueId::new("s".to_owned());
    f.truthy(&s);
    f.ret(None);
    let mut m = FnBuilder::new("module", &[], Type::None);
    m.ret(None);
    assert_refused(
        refused(&module("m", vec![f.finish(), m.finish()]), &options),
        "truthy",
        "@f/entry/0",
    );
}

/// The structural verifier runs first: an invalid module never reaches LLVM.
#[test]
fn a_module_the_typed_ir_verifier_refuses_never_reaches_llvm() {
    let options = options("unverified", Optimization::Default);
    let _ = std::fs::remove_dir_all(&options.out_dir);
    let mut f = FnBuilder::new("module", &[], Type::None);
    let one = f.cint(1);
    f.ret(Some(&one));
    let error = compile_slice(&module("m", vec![f.finish()]), &options)
        .expect_err("a value returned from a none function fails V7");
    let CodegenError::Lowering(LoweringError::TypedIr(report)) = &error else {
        panic!("{error:?}")
    };
    assert!(
        report.contains("V7") && report.contains("@module/entry/1:"),
        "the `ret` is the second instruction of the block, so its position is index 1 (section 7):\n{report}"
    );
    assert!(!options.out_dir.exists(), "a refused module writes nothing");

    let context = Context::create();
    let mut g = FnBuilder::new("g", &[], Type::Int);
    let one = g.cint(1);
    g.jump("nowhere", &[&one]);
    let error = lower_module(&context, &module("m", vec![g.finish()]))
        .expect_err("a jump to a missing block fails V5");
    let LoweringError::TypedIr(report) = error else {
        panic!("{error}")
    };
    assert!(
        report.contains("V5")
            && report.contains("at @g/entry/1:")
            && report.contains("jump targets nowhere, which is not a block of @g"),
        "{report}"
    );
}

/// The codes and the version the backend emits are the ABI's.
#[test]
fn the_backend_emits_the_abi_numbers() {
    for code in [
        ErrorCode::DivByZero,
        ErrorCode::IntDivOverflow,
        ErrorCode::ModByZero,
        ErrorCode::IntModOverflow,
        ErrorCode::StackOverflow,
        ErrorCode::Output,
        ErrorCode::Internal,
    ] {
        let expected = match code {
            ErrorCode::DivByZero => 1,
            ErrorCode::IntDivOverflow => 2,
            ErrorCode::ModByZero => 3,
            ErrorCode::IntModOverflow => 4,
            ErrorCode::StackOverflow => 5,
            ErrorCode::Output => 6,
            ErrorCode::Internal => 7,
            _ => unreachable!(),
        };
        assert_eq!(abi::error_code(code), expected, "{code}");
    }
    // The marker of ABI 1: the minor version 1 since the class (AZ-0158),
    // 2 since R56 to R59 (AZ-0165), 3 since the services of a string (AZ-0164),
    // 4 since the methods of a string (AZ-0171), 5 since the code point of a
    // string R63 (AZ-0325), 6 since the string of a code point and the
    // hexadecimal of an int R64 and R65 (AZ-0342) and 7 since the type error of
    // two operand boxes R10 (AZ-0343), 8 since the dynamic binary
    // operation R12 (AZ-0354), 9 since the dynamic unary operation R11
    // and the truthiness of a box R15 (AZ-0360), 10 since the number of
    // collections R66 (AZ-0372) and 11 since the retirement of the write of
    // bytes R4 and of the exit with a status R9.
    assert_eq!(abi::ABI_VERSION_1, 65_547);
    assert_eq!(abi::kind_code(azro_ir::Kind::Int), 1);
    assert_eq!(abi::kind_code(azro_ir::Kind::Bool), 3);
    assert_eq!(abi::AZ_OK, 0);
}

/// The rows of slice R1b: a shift of a constant count folds like the other
/// integer operations (`shl` to the left, `ashr` to the right); the null
/// value is the box `AZVK_NONE`; a `str` result crosses the function
/// boundary as the box `AZVK_STR_STATIC` (ABI 3.3).
#[test]
fn the_shifts_the_null_value_and_a_str_result_lower() {
    let _guard = lock();
    let mut g = FnBuilder::new("f", &[], Type::Str);
    let text = g.cstr("x");
    g.ret(Some(&text));
    let mut f = FnBuilder::new("module", &[], Type::None);
    let one = f.cint(1);
    let four = f.cint(4);
    let shifted = f.binary(BinaryOp::IShl, &one, &four);
    f.print_int(&shifted);
    let negative = f.cint(-16);
    let two = f.cint(2);
    let shifted = f.binary(BinaryOp::IShr, &negative, &two);
    f.print_int(&shifted);
    let none = f.cnone();
    let boxed = f.boxed(&none, Type::Dynamic);
    f.print(&boxed);
    let text = f.call("f", &[], Type::Str);
    f.print_str(&text);
    f.ret(None);
    let text = text_of(&module("m", vec![g.finish(), f.finish()]));
    let f_name = abi::mangle_function("m", "f");
    for (what, expected) in [
        ("1 << 4 folds to 16", "store %azro.value { i64 1, i64 16 }"),
        (
            "-16 >> 2 folds to -4",
            "store %azro.value { i64 1, i64 -4 }",
        ),
        (
            "the null value is the box of kind 5",
            "store %azro.value { i64 5, i64 0 }",
        ),
        (
            "a str result is a box",
            &format!("call %azro.value @{f_name}(ptr %0)"),
        ),
        (
            "a str function returns a box",
            &format!("define internal %azro.value @{f_name}(ptr %0) {{"),
        ),
    ] {
        assert!(text.contains(expected), "{what}:\n{text}");
    }
    assert!(
        !text.contains(" undef") && !text.contains(" poison"),
        "no undefined value:\n{text}"
    );
}

/// Slice R1c: a function `@f(a, b) -> float` returning `a <row> b` after a
/// block edge. The operands are block parameters, so the builder folds
/// neither the conversion, nor the test of the divisor, nor the division:
/// the text shows the instructions the lowering emits.
fn division_function(row: BinaryOp, operand: Type) -> azro_ir::Module {
    let mut f = FnBuilder::new(
        "f",
        &[("a", operand.clone()), ("b", operand.clone())],
        Type::Float,
    );
    let a = ValueId::new("a".to_owned());
    let b = ValueId::new("b".to_owned());
    f.jump("next", &[&a, &b]);
    let next = f.block("next", &[("x", operand.clone()), ("y", operand.clone())]);
    let result = f.binary(row, &next[0], &next[1]);
    f.ret(Some(&result));
    let mut m = FnBuilder::new("module", &[], Type::None);
    m.ret(None);
    module("m", vec![f.finish(), m.finish()])
}

fn rows_of(text: &str, rows: &[(&str, usize)]) {
    for (row, count) in rows {
        assert_eq!(text.matches(row).count(), *count, "`{row}` in:\n{text}");
    }
}

/// Slice R1c: `itrue_div` tests the divisor (`icmp eq` with 0) and raises
/// `division by zero` through R7 (code 1) before the division; both ints are
/// converted (`sitofp`, the `as f64` of the interpreter) and the doubles are
/// divided, never `sdiv`.
#[test]
fn the_true_division_of_two_ints_converts_both_operands_and_divides_doubles() {
    let _guard = lock();
    let text = text_of(&division_function(BinaryOp::ITrueDiv, Type::Int));
    rows_of(
        &text,
        &[
            ("sitofp i64 ", 2),
            ("icmp eq i64 ", 1),
            (" = fdiv double ", 1),
            ("call i32 @azro_err_raise(ptr %0, i32 1)", 1),
        ],
    );
    assert!(!text.contains("sdiv"), "{text}");
    // The conversions come before the division they feed.
    let last_conversion = text.rfind("sitofp i64 ").expect("a conversion");
    let division = text.find("fdiv double").expect("the division");
    assert!(last_conversion < division, "{text}");
    // The test of the divisor comes before the division too.
    let test = text.find("icmp eq i64 ").expect("the test of the divisor");
    assert!(test < division, "{text}");
}

/// Slice R1c: a divisor of zero takes the error edge: the module of the case
/// `int_true_div_by_zero` raises `division by zero` (code 1) once, through
/// R7, and returns; the true division calls neither R5 nor R6.
#[test]
fn the_true_division_by_zero_raises_division_by_zero_through_r7() {
    let _guard = lock();
    let text = text_of(&fixture("int_true_div_by_zero"));
    rows_of(
        &text,
        &[
            ("call i32 @azro_err_raise(ptr %0, i32 1)", 1),
            // The call form: the module declares R5 and R6 whatever the
            // program uses, so a bare symbol would also count a declaration.
            ("call i32 @azro_num_floor_div_i64(ptr", 0),
            ("call i32 @azro_num_rem_i64(ptr", 0),
        ],
    );
    // The raise is followed by the error return of the function.
    let raise = text
        .find("call i32 @azro_err_raise(ptr %0, i32 1)")
        .expect("the raise");
    let after = &text[raise..];
    assert!(
        after
            .lines()
            .skip(1)
            .any(|line| line.trim_start().starts_with("ret ")),
        "the return after the raise:\n{text}"
    );
}

/// Slice R1c: the smallest int is converted before the division, so
/// `-2^63 / -1` is the double `2^63` (the case
/// `int_min_true_div_by_minus_one`), never an int overflow.
#[test]
fn the_smallest_int_divided_by_minus_one_is_converted_before_the_division() {
    let _guard = lock();
    let text = text_of(&fixture("int_min_true_div_by_minus_one"));
    // The builder folds the constants: the box printed holds the bits of
    // the double 2^63 (kind 2 above the bit pattern).
    let bits = f64::to_bits(9_223_372_036_854_775_808.0) as i64;
    assert!(
        text.contains(&format!("{{ i64 2, i64 {bits} }}")),
        "the box of 2^63 as a double:\n{text}"
    );
    assert!(
        !text.contains("sdiv") && !text.contains("azro_num_floor_div_i64(ptr %0, i64"),
        "{text}"
    );
}

/// Slice R1c: `i2f` is the signed conversion of the int (`sitofp` to a
/// `double`), the `as f64` of the interpreter.
#[test]
fn the_conversion_of_an_int_to_a_float_is_a_signed_conversion() {
    let _guard = lock();
    let mut f = FnBuilder::new("f", &[("a", Type::Int)], Type::Float);
    let a = ValueId::new("a".to_owned());
    f.jump("next", &[&a]);
    let next = f.block("next", &[("x", Type::Int)]);
    let converted = f.unary(UnaryOp::I2F, &next[0]);
    f.ret(Some(&converted));
    let mut m = FnBuilder::new("module", &[], Type::None);
    m.ret(None);
    let text = text_of(&module("m", vec![f.finish(), m.finish()]));
    rows_of(&text, &[("sitofp i64 ", 1), (" to double", 1)]);
}

/// Slice R1c: `fdiv` tests its divisor (`fcmp oeq` with 0.0) and raises
/// `division by zero` (code 1); `fmod` raises `modulo by zero` (code 3) and
/// computes `a - b * floor(a / b)` with `llvm.floor.f64`, the modulo of the
/// interpreter.
#[test]
fn the_float_modulo_floors_its_quotient_and_the_float_division_tests_the_divisor() {
    let _guard = lock();
    let text = text_of(&division_function(BinaryOp::FMod, Type::Float));
    rows_of(
        &text,
        &[
            ("declare double @llvm.floor.f64(double)", 1),
            ("fcmp oeq double ", 1),
            ("call i32 @azro_err_raise(ptr %0, i32 3)", 1),
            (" = fdiv double ", 1),
            ("call double @llvm.floor.f64(double ", 1),
            (" = fmul double ", 1),
            (" = fsub double ", 1),
        ],
    );
    // The order of the modulo: divide, floor, multiply, subtract.
    let positions = [
        text.find(" = fdiv double "),
        text.find("call double @llvm.floor.f64(double "),
        text.find(" = fmul double "),
        text.find(" = fsub double "),
    ];
    let positions = positions.map(|found| found.expect("an instruction of the modulo"));
    assert!(positions.windows(2).all(|pair| pair[0] < pair[1]), "{text}");

    let text = text_of(&division_function(BinaryOp::FDiv, Type::Float));
    rows_of(
        &text,
        &[
            ("fcmp oeq double ", 1),
            (" = fdiv double ", 1),
            ("call i32 @azro_err_raise(ptr %0, i32 1)", 1),
            ("call double @llvm.floor.f64(double ", 0),
        ],
    );
}

/// Slice R1d: a function `@f(a: float) -> float` that negates its parameter
/// and combines it with itself: the operands are block parameters, so the
/// builder folds nothing. `fneg`, `fadd`, `fsub` and `fmul` on `double`s,
/// no fast-math flag, no integer operation and no service.
#[test]
fn the_float_arithmetic_and_the_unary_minus_lower_without_a_flag() {
    let _guard = lock();
    let mut f = FnBuilder::new("f", &[("a", Type::Float)], Type::Float);
    let a = ValueId::new("a".to_owned());
    f.jump("next", &[&a]);
    let next = f.block("next", &[("x", Type::Float)]);
    let negated = f.unary(UnaryOp::FNeg, &next[0]);
    let sum = f.binary(BinaryOp::FAdd, &negated, &next[0]);
    let difference = f.binary(BinaryOp::FSub, &sum, &next[0]);
    let product = f.binary(BinaryOp::FMul, &difference, &next[0]);
    f.ret(Some(&product));
    let mut m = FnBuilder::new("module", &[], Type::None);
    m.ret(None);
    let text = text_of(&module("m", vec![f.finish(), m.finish()]));
    rows_of(
        &text,
        &[
            (" = fneg double ", 1),
            (" = fadd double ", 1),
            (" = fsub double ", 1),
            (" = fmul double ", 1),
            // The one call is the raise of the depth bracket of `@f`.
            ("call i32 @azro_err_raise(ptr %0, i32 5)", 1),
            ("call ", 1),
        ],
    );
    for opcode in ["fneg", "fadd", "fsub", "fmul"] {
        let operation = text
            .lines()
            .find(|line| line.contains(&format!(" = {opcode} double ")))
            .unwrap_or_else(|| panic!("no {opcode}:\n{text}"));
        // The operands follow the type at once: no `nnan`, `ninf`, `nsz`,
        // `arcp`, `contract`, `afn`, `reassoc` or `fast` between them.
        assert!(
            operation.contains(" double %"),
            "{opcode} carries a flag: {operation}\n{text}"
        );
    }
}

/// Slice R1d: `fpow` is the intrinsic `llvm.pow.f64`: declared with two
/// `double`s and a `double`, called once, never a service of the runtime.
#[test]
fn the_power_of_two_floats_calls_the_pow_intrinsic() {
    let _guard = lock();
    let text = text_of(&division_function(BinaryOp::FPow, Type::Float));
    rows_of(
        &text,
        &[
            ("declare double @llvm.pow.f64(double, double)", 1),
            ("call double @llvm.pow.f64(double ", 1),
            ("call i32 @", 1),
        ],
    );
    // The one call of a runtime service is R7 in the depth bracket of the
    // function: `fpow` raises nothing itself. R3, R5 and R6 are declared
    // whatever the program uses (the call form is counted, never the bare
    // symbol a declaration matches).
    rows_of(
        &text,
        &[("call i32 @azro_num_", 0), ("call i32 @azro_io_", 0)],
    );
}

/// AZ-0121: `fsqrt`, the `math.sqrt` of the language, is the intrinsic
/// `llvm.sqrt.f64`: declared with one `double` and a `double`, called once,
/// never a service of the runtime.
#[test]
fn the_square_root_of_a_float_calls_the_sqrt_intrinsic() {
    let _guard = lock();
    let mut f = FnBuilder::new("f", &[("a", Type::Float)], Type::Float);
    let a = ValueId::new("a".to_owned());
    f.jump("next", &[&a]);
    let next = f.block("next", &[("x", Type::Float)]);
    let root = f.unary(UnaryOp::FSqrt, &next[0]);
    f.ret(Some(&root));
    let mut m = FnBuilder::new("module", &[], Type::None);
    m.ret(None);
    let text = text_of(&module("m", vec![f.finish(), m.finish()]));
    rows_of(
        &text,
        &[
            ("declare double @llvm.sqrt.f64(double)", 1),
            ("call double @llvm.sqrt.f64(double ", 1),
        ],
    );
    rows_of(
        &text,
        &[("call i32 @azro_num_", 0), ("call i32 @azro_io_", 0)],
    );
}

/// Slice R1d: `ffloor_div` tests its divisor (`fcmp oeq` with 0.0) and raises
/// `division by zero` (code 1), then divides and floors the quotient with
/// `llvm.floor.f64`: `floor(a / b)`.
#[test]
fn the_floor_division_of_two_floats_floors_the_quotient_and_tests_the_divisor() {
    let _guard = lock();
    let text = text_of(&division_function(BinaryOp::FFloorDiv, Type::Float));
    rows_of(
        &text,
        &[
            ("declare double @llvm.floor.f64(double)", 1),
            ("fcmp oeq double ", 1),
            ("call i32 @azro_err_raise(ptr %0, i32 1)", 1),
            (" = fdiv double ", 1),
            ("call double @llvm.floor.f64(double ", 1),
        ],
    );
    let positions = [
        text.find("fcmp oeq double ").expect("the test"),
        text.find(" = fdiv double ").expect("the division"),
        text.find("call double @llvm.floor.f64(double ")
            .expect("the floor"),
    ];
    assert!(positions.windows(2).all(|pair| pair[0] < pair[1]), "{text}");
    assert!(!text.contains(" = fsub double "), "not the modulo:\n{text}");
}

/// Slice R1d: the comparisons of two floats are the ordered predicates, false
/// on a NaN; `fne` is `une`, true on a NaN, never `one`, which a NaN would
/// make false.
#[test]
fn the_float_comparisons_use_the_ordered_predicates() {
    let _guard = lock();
    for (row, predicate) in [
        (BinaryOp::FEq, "oeq"),
        (BinaryOp::FNe, "une"),
        (BinaryOp::FLt, "olt"),
        (BinaryOp::FLe, "ole"),
        (BinaryOp::FGt, "ogt"),
        (BinaryOp::FGe, "oge"),
    ] {
        let mut f = FnBuilder::new("f", &[("a", Type::Float), ("b", Type::Float)], Type::Bool);
        let a = ValueId::new("a".to_owned());
        let b = ValueId::new("b".to_owned());
        f.jump("next", &[&a, &b]);
        let next = f.block("next", &[("x", Type::Float), ("y", Type::Float)]);
        let compared = f.binary(row, &next[0], &next[1]);
        f.ret(Some(&compared));
        let mut m = FnBuilder::new("module", &[], Type::None);
        m.ret(None);
        let text = text_of(&module("m", vec![f.finish(), m.finish()]));
        rows_of(
            &text,
            &[
                (&format!(" = fcmp {predicate} double "), 1),
                (" = fcmp ", 1),
                ("call ", 1),
            ],
        );
    }
}

/// Slice R1d: `ipow -> int` with a constant exponent is the wrapping power
/// of the interpreter by squaring: a loop whose header holds the result, the
/// factor and the exponent that remains as `phi` nodes, a body of `and`,
/// `icmp`, `mul` and `select`, and an exit; no `sdiv`, no service, no flag.
#[test]
fn the_power_of_an_int_by_a_constant_exponent_is_a_wrapping_loop() {
    let _guard = lock();
    let text = text_of(&power_function(3));
    rows_of(
        &text,
        &[
            // The parameter of `next` and the three values of the header.
            ("phi i64 ", 4),
            ("phi i64 [ 1, ", 1),
            ("phi i64 [ 3, ", 1),
            (" = and i64 ", 1),
            (" = icmp ne i64 ", 2),
            (" = mul i64 ", 2),
            (" = select i1 ", 1),
            (" = lshr i64 ", 1),
            // The one call is the raise of the depth bracket of `@f`.
            ("call i32 @azro_err_raise(ptr %0, i32 5)", 1),
            ("call ", 1),
            ("ret i64 0", 1),
        ],
    );
    // No `sdiv`; the products carry no `nsw` or `nuw` (the `nuw` of a struct
    // `getelementptr` is LLVM's own and is not one of them).
    assert!(!text.contains("sdiv"), "{text}");
    for operation in text.lines().filter(|line| line.contains(" = mul i64 ")) {
        assert!(
            operation.contains(" = mul i64 %"),
            "a product carries a flag: {operation}\n{text}"
        );
    }
    // The loop returns to its header: the back edge of the body.
    assert!(
        text.contains("br label %pow.head."),
        "the back edge of the loop:\n{text}"
    );
    // The LLVM verifier accepts the loop: one incoming value per predecessor
    // of the header, a `phi` first in it.
    let context = Context::create();
    let lowered = lower_module(&context, &power_function(3)).expect("lowers");
    lowered.verify().unwrap_or_else(|message| {
        panic!(
            "the LLVM verifier rejected the loop: {}",
            message.to_string()
        )
    });
}

/// `fn @f(a: int) -> int` returning `a ** <exponent> -> int` after a block
/// edge: the base is a block parameter, so nothing folds.
fn power_function(exponent: i64) -> azro_ir::Module {
    let mut f = FnBuilder::new("f", &[("a", Type::Int)], Type::Int);
    let a = ValueId::new("a".to_owned());
    f.jump("next", &[&a]);
    let next = f.block("next", &[("x", Type::Int)]);
    let n = f.cint(exponent);
    let power = f.binary_typed(BinaryOp::IPow, &next[0], &n, Some(Type::Int));
    f.ret(Some(&power));
    let mut m = FnBuilder::new("module", &[], Type::None);
    m.ret(None);
    module("m", vec![f.finish(), m.finish()])
}

/// AZ-0140, slice (c): the six comparison rows on two `str` parameters of a
/// function go through R22, across a block edge as well: a parameter
/// annotated `str` may carry a built string its caller concatenated, whose
/// payload is a handle and not an address (M7), so the lowering reads no
/// byte and no length of it itself; R22 compares the two boxes and each row
/// applies its predicate to the returned order with one `icmp` with 0. No
/// call of `memcmp` and no call of R17; the comparison raises nothing: no
/// error edge and no service but the raise of the depth bracket. Before the
/// slice these rows compared inline; two literals still do (the next test).
#[test]
fn the_str_comparisons_of_two_str_parameters_compare_through_r22() {
    let _guard = lock();
    let service = format!("call i64 @{}", abi::R22_STR_CMP);
    for (row, predicate) in [
        (BinaryOp::SEq, "eq"),
        (BinaryOp::SNe, "ne"),
        (BinaryOp::SLt, "slt"),
        (BinaryOp::SLe, "sle"),
        (BinaryOp::SGt, "sgt"),
        (BinaryOp::SGe, "sge"),
    ] {
        let mut f = FnBuilder::new("f", &[("a", Type::Str), ("b", Type::Str)], Type::Bool);
        let a = ValueId::new("a".to_owned());
        let b = ValueId::new("b".to_owned());
        f.jump("next", &[&a, &b]);
        let next = f.block("next", &[("x", Type::Str), ("y", Type::Str)]);
        let compared = f.binary(row, &next[0], &next[1]);
        f.ret(Some(&compared));
        let mut m = FnBuilder::new("module", &[], Type::None);
        m.ret(None);
        let text = text_of(&module("m", vec![f.finish(), m.finish()]));
        rows_of(
            &text,
            &[
                (service.as_str(), 1),
                ("call i32 @memcmp(ptr ", 0),
                ("call i64 @azro_str_cmp_static(", 0),
                ("call i32 @azro_err_raise(ptr %0, i32 5)", 1),
            ],
        );
        assert!(
            text.contains(&format!(" = icmp {predicate} i64 ")),
            "the row {predicate} applies its predicate to the order:\n{text}"
        );
        assert!(
            !text.contains("b_err"),
            "the comparison raises nothing:\n{text}"
        );
    }
}
/// Slice R1e, AZ-0140: two literals compared in the module body compare
/// inline: `memcmp` receives the two constants of the module and the
/// shorter of their lengths (`@azro.str.1`, `@azro.str.2` and 2 for `ab` and
/// `abc`), the order is built from its sign and the lengths, and the row
/// applies its predicate to it. The comparisons of the lengths fold on the
/// constants; the comparison itself is not folded here, and no service of
/// the runtime takes part in it.
#[test]
fn two_literals_compare_inline_through_memcmp_on_the_shorter_length() {
    let _guard = lock();
    let mut f = FnBuilder::new("module", &[], Type::None);
    let left = f.cstr("ab");
    let right = f.cstr("abc");
    let compared = f.binary(BinaryOp::SLt, &left, &right);
    f.print_bool(&compared);
    f.ret(None);
    let text = text_of(&module("m", vec![f.finish()]));
    rows_of(
        &text,
        &[
            (
                "call i32 @memcmp(ptr @azro.str.1, ptr @azro.str.2, i64 2)",
                1,
            ),
            (" = icmp slt i32 ", 1),
            (" = icmp sgt i32 ", 1),
            (" = icmp slt i64 ", 1),
        ],
    );
    assert!(!text.contains("azro_str_cmp_static"), "{text}");
}

/// AZ-0140, slice (c): a `str` parameter of a function may carry a built
/// string its caller concatenated, whose payload is a handle and not an
/// address (M7): its comparison with a literal goes through R22, which reads
/// a managed operand through its handle and a static one by its address, and
/// the predicate applies to the returned order with one `icmp` with 0. No
/// byte of the parameter is read inline. The comparison does not raise, so a
/// function whose only service call is the raise of its depth bracket has no
/// error block. Before the slice the parameter compared inline, with
/// `memcmp`; two literals still do (the test that follows the next one).
#[test]
fn a_str_parameter_may_be_a_built_string_and_compares_through_r22() {
    let _guard = lock();
    let mut f = FnBuilder::new("f", &[("s", Type::Str)], Type::Bool);
    let s = ValueId::new("s".to_owned());
    let lit = f.cstr("ab");
    let compared = f.binary(BinaryOp::SEq, &s, &lit);
    f.ret(Some(&compared));
    let mut m = FnBuilder::new("module", &[], Type::None);
    m.ret(None);
    let text = text_of(&module("m", vec![f.finish(), m.finish()]));
    let service = format!("call i64 @{}", abi::R22_STR_CMP);
    rows_of(
        &text,
        &[
            (service.as_str(), 1),
            ("call i32 @memcmp(ptr ", 0),
            ("call i64 @azro_str_cmp_static(", 0),
        ],
    );
    assert!(text.contains(" = icmp eq i64 "), "{text}");
    assert!(!text.contains("azro_str_cmp_static"), "{text}");
    assert!(!text.contains("b_err"), "{text}");
}
