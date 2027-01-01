//! The lowering of the release points of the explicit domain with LLVM
//! 23.1 (decision D-AZ-0142-1; `src/lower/block.rs`): the release sites,
//! the assignments and the cleanup of the exits of fixtures of the decision,
//! lowered from the tables the ownership analysis publishes and executed as
//! native programs.
//!
//! The builder of the explicit domain does not exist (NOGC section 1.1), so
//! the test holds a small one: it lowers the statements of a fixture body
//! over frame slots (one `alloca` of `ptr` per local, one `alloca` of `i8`
//! per drop flag) and gives every release point to [`lower_releases`]. The
//! services the programs call are written in LLVM IR in the module: an
//! allocation, a use and a release that print one event each and count.
//! `main` runs a fixture on several inputs and prints the trace of each.
//!
//! Each fixture runs twice: with owners of pure memory, released at their
//! last use, and with owners of a handle, released on each exit as before
//! the decision. The two programs must print the same visible events (the
//! uses and the exit taken), and the first must free every allocation
//! exactly once on every input: no second release, no use after the
//! release, nothing left allocated at the exit.
//!
//! The codegen crate depends on `azro-ownership` since AZ-0145 (slice 1),
//! and `src/lower/block.rs` is its module `lower::block`: the tests use both
//! directly, and the release they call is the five-argument service of the
//! ABI, R21 `azro_mem_block_release(ctx, address, size, align, allocator)`,
//! here `azro_test_release`, written in the module like the other services.

#![cfg(feature = "llvm23-1")]

use std::path::PathBuf;
use std::process::{Command, Stdio};
use std::sync::Mutex;
use std::thread;
use std::time::Duration;

use azro_codegen::lower::block::{Leaf, ReleaseContext, ReleaseMode, lower_releases};
use azro_ownership::cfg::Cfg;
use azro_ownership::{
    Analysis, Argument, BlockId, Body, BodyBuilder, ExitKind, LocalId, LocalKind, Operand, Place,
    Point, Position, StatementKind, TerminatorKind,
};
use inkwell::basic_block::BasicBlock;
use inkwell::builder::Builder;
use inkwell::context::Context;
use inkwell::module::{Linkage, Module};
use inkwell::targets::{
    CodeModel, FileType, InitializationConfig, RelocMode, Target, TargetMachine,
};
use inkwell::types::{IntType, PointerType};
use inkwell::values::{BasicMetadataValueEnum, BasicValueEnum, FunctionValue, IntValue};
use inkwell::{AddressSpace, IntPredicate, OptimizationLevel};

/// LLVM's target initialisation is not a per-context service: the tests of
/// this binary take this lock so that they do not initialise it concurrently.
static LLVM: Mutex<()> = Mutex::new(());

fn lock() -> std::sync::MutexGuard<'static, ()> {
    LLVM.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

fn position(line: usize) -> Position {
    Position::new(line, 5)
}

/// The layout of a block of the fixtures: one word, as an `int` of the ABI
/// (8 bytes, aligned 8).
fn layout() -> (i64, i64) {
    (8, 8)
}

/// One released leaf as the lowering takes it: the slot of its owner, the
/// index of its drop flag, which the release clears, when it has one, and
/// the layout of its block.
fn leaf<'ctx>(analysis: &Analysis, frame: &Frame<'ctx>, local: LocalId, place: &str) -> Leaf<'ctx> {
    let (size, align) = layout();
    Leaf {
        owner: frame.slots[local.0],
        flag: analysis
            .drop_flags
            .iter()
            .find(|flag| flag.place == place)
            .map(|flag| flag.id),
        clears: Vec::new(),
        size,
        align,
    }
}

/// The owner `local` released as a whole by the statement that moves its
/// value out or releases it: the builder clears the flags of the owner
/// itself afterwards (`set_flags`).
fn whole<'ctx>(frame: &Frame<'ctx>, local: LocalId) -> Leaf<'ctx> {
    let (size, align) = layout();
    Leaf {
        owner: frame.slots[local.0],
        flag: None,
        clears: Vec::new(),
        size,
        align,
    }
}

// ----- the fixture programs -----

/// Whether an owner of the fixture is released at its last use (`true`) or
/// on each exit (`false`), as before the decision.
type Pure = bool;

fn condition(b: &mut BodyBuilder, name: &str, line: usize) -> LocalId {
    let id = b.local(name, LocalKind::Copy, position(line));
    b.init(Place::local(id), position(line));
    id
}

fn declare_owner(b: &mut BodyBuilder, name: &str, line: usize, pure: Pure) -> LocalId {
    if pure {
        b.local(name, LocalKind::Owner, position(line))
    } else {
        b.handle_owner(name, position(line))
    }
}

fn owner(b: &mut BodyBuilder, name: &str, line: usize, pure: Pure) -> LocalId {
    let id = declare_owner(b, name, line, pure);
    b.init(Place::local(id), position(line));
    id
}

/// F1: `own v = alloc (2); let r = &v.x (3); use(r) (4); return (99)`.
fn f1(pure: Pure) -> Body {
    let mut b = BodyBuilder::new("f1", "test.az");
    let v = owner(&mut b, "v", 2, pure);
    let r = b.local("r", LocalKind::SharedRef, position(3));
    b.shared_borrow(r, Place::local(v).field(0, "x"), position(3));
    b.read(Place::local(r), position(4));
    b.finish(position(99))
}

/// F2: `own a = alloc (2); own b = alloc (3); use(a) (4); use(b) (5)`.
fn f2(pure: Pure) -> Body {
    let mut b = BodyBuilder::new("f2", "test.az");
    let a = owner(&mut b, "a", 2, pure);
    let second = owner(&mut b, "b", 3, pure);
    b.read(Place::local(a), position(4));
    b.read(Place::local(second), position(5));
    b.finish(position(99))
}

/// F5: `let c (2); let a (3); if c { a = alloc (5); use(a) (6) }`.
fn f5(pure: Pure) -> Body {
    let mut b = BodyBuilder::new("f5", "test.az");
    let c = condition(&mut b, "c", 2);
    let a = declare_owner(&mut b, "a", 3, pure);
    b.if_only(c, position(4), |b| {
        b.init(Place::local(a), position(5));
        b.read(Place::local(a), position(6));
    });
    b.finish(position(99))
}

/// M1: `r` a reference parameter (1); `let o` (2); `let c` (3);
/// `if c { o = alloc (4); r = &o.x (5) }`; `use(r)` (7); `return` (99)`.
fn m1(pure: Pure) -> Body {
    let mut b = BodyBuilder::new("m1", "test.az");
    let r = b.parameter("r", LocalKind::SharedRef, position(1));
    let o = declare_owner(&mut b, "o", 2, pure);
    let c = condition(&mut b, "c", 3);
    b.if_only(c, position(4), |b| {
        b.init(Place::local(o), position(4));
        b.shared_borrow(r, Place::local(o).field(0, "x"), position(5));
    });
    b.read(Place::local(r), position(7));
    b.finish(position(99))
}

/// F6b: `let c (2); loop { own a = alloc (4); use(a) (5); if c { break (7) } }`.
fn f6b(pure: Pure) -> Body {
    let mut b = BodyBuilder::new("f6b", "test.az");
    let c = condition(&mut b, "c", 2);
    b.loop_(position(3), |b| {
        let a = declare_owner(b, "a", 4, pure);
        b.init(Place::local(a), position(4));
        b.read(Place::local(a), position(5));
        b.if_only(c, position(6), |b| {
            b.break_(position(7));
        });
    });
    b.finish(position(99))
}

/// M6: `own a = alloc (2); let c (3); let d (4); if c { use(a) (6); return (7) };
/// use(a) (9); if d { fail (11) }; use(a) (13); return (99)`.
fn m6(pure: Pure) -> Body {
    let mut b = BodyBuilder::new("m6", "test.az");
    let a = owner(&mut b, "a", 2, pure);
    let c = condition(&mut b, "c", 3);
    let d = condition(&mut b, "d", 4);
    b.if_only(c, position(5), |b| {
        b.read(Place::local(a), position(6));
        b.return_(Operand::None, position(7));
    });
    b.read(Place::local(a), position(9));
    b.if_only(d, position(10), |b| {
        b.fail(position(11));
    });
    b.read(Place::local(a), position(13));
    b.finish(position(99))
}

/// M8: (a) `own a = alloc (2); use(a) (3); g() that may fail (4)` and
/// (b) `own a = alloc (2); g() that may fail (3); use(a) (4)`.
fn m8(pure: Pure, use_first: bool) -> Body {
    let mut b = BodyBuilder::new("m8", "test.az");
    let a = owner(&mut b, "a", 2, pure);
    if use_first {
        b.read(Place::local(a), position(3));
        b.call("g", Vec::new(), true, position(4));
    } else {
        b.call("g", Vec::new(), true, position(3));
        b.read(Place::local(a), position(4));
    }
    b.finish(position(99))
}

/// A program that releases nothing implicitly: copied values alone.
fn no_owner() -> Body {
    let mut b = BodyBuilder::new("no_owner", "test.az");
    let x = condition(&mut b, "x", 2);
    let y = b.local("y", LocalKind::Copy, position(3));
    b.copy(Place::local(y), Place::local(x), position(3));
    b.read(Place::local(y), position(4));
    b.finish(position(99))
}

/// A program with an owner of a handle alone: released on the exit, as
/// before the decision, with no site.
fn handle_only() -> Body {
    let mut b = BodyBuilder::new("handle_only", "test.az");
    let h = b.handle_owner("h", position(2));
    b.init(Place::local(h), position(2));
    let x = condition(&mut b, "x", 3);
    b.read(Place::local(x), position(4));
    b.finish(position(99))
}

// ----- the counterexamples of the review VERIFY-19 -----

/// X2: `own o = alloc (2); o.f = g() (3); return (99)`. The write into a
/// part of the owner is a use of its block, and the owner is released after
/// it.
fn x2(pure: Pure) -> Body {
    let mut b = BodyBuilder::new("x2", "test.az");
    let o = owner(&mut b, "o", 2, pure);
    b.init(Place::local(o).field(0, "f"), position(3));
    b.finish(position(99))
}

/// X3: `own a = alloc (2); let c (3); if c { use(a) (6) }; return (99)`.
/// The site after the use is unconditional and the leaf has a flag, read at
/// the return: the site clears it.
fn x3(pure: Pure) -> Body {
    let mut b = BodyBuilder::new("x3", "test.az");
    let a = owner(&mut b, "a", 2, pure);
    let c = condition(&mut b, "c", 3);
    b.if_only(c, position(4), |b| {
        b.read(Place::local(a), position(6));
    });
    b.finish(position(99))
}

/// X4, an owner with two leaves at one site: `own rec = alloc (2);
/// rec.a = g() (3); rec.b = h() (4); use(rec.a) (5); return (99)`.
fn x4(pure: Pure) -> Body {
    let mut b = BodyBuilder::new("x4", "test.az");
    let rec = owner(&mut b, "rec", 2, pure);
    b.init(Place::local(rec).field(0, "a"), position(3));
    b.init(Place::local(rec).field(1, "b"), position(4));
    b.read(Place::local(rec).field(0, "a"), position(5));
    b.finish(position(99))
}

/// M1b: M1 followed by `o = alloc (9)`: the site under the flag, then an
/// unconditional site of the same leaf, which clears the flag.
fn m1b(pure: Pure) -> Body {
    let mut b = BodyBuilder::new("m1b", "test.az");
    let r = b.parameter("r", LocalKind::SharedRef, position(1));
    let o = declare_owner(&mut b, "o", 2, pure);
    let c = condition(&mut b, "c", 3);
    b.if_only(c, position(4), |b| {
        b.init(Place::local(o), position(4));
        b.shared_borrow(r, Place::local(o).field(0, "x"), position(5));
    });
    b.read(Place::local(r), position(7));
    b.init(Place::local(o), position(9));
    b.finish(position(99))
}

/// M1c, the loop form of M1, with its condition read again at each
/// iteration: `r` a reference parameter (1); `let o` (2); `let d` (3);
/// `loop { d = next (6); if d { use(r) (8) }; o = alloc (10); r = &o.x (11);
/// if d { break (13) } }; return (99)`. The previous allocation is released
/// after the use of `r` when the arm runs, and by the assignment at 10
/// otherwise, under one flag.
fn m1c(pure: Pure) -> Body {
    let mut b = BodyBuilder::new("m1c", "test.az");
    let r = b.parameter("r", LocalKind::SharedRef, position(1));
    let o = declare_owner(&mut b, "o", 2, pure);
    let d = b.local("d", LocalKind::Copy, position(3));
    b.loop_(position(5), |b| {
        b.init(Place::local(d), position(6));
        b.if_only(d, position(7), |b| {
            b.read(Place::local(r), position(8));
        });
        b.init(Place::local(o), position(10));
        b.shared_borrow(r, Place::local(o).field(0, "x"), position(11));
        b.if_only(d, position(12), |b| {
            b.break_(position(13));
        });
    });
    b.finish(position(99))
}

// ----- the lowering -----

/// The services of the test, written in LLVM IR, and the types of a module.
struct Services<'ctx> {
    i8: IntType<'ctx>,
    i32: IntType<'ctx>,
    i64: IntType<'ctx>,
    ptr: PointerType<'ctx>,
    putchar: FunctionValue<'ctx>,
    alloc: FunctionValue<'ctx>,
    use_: FunctionValue<'ctx>,
    release: FunctionValue<'ctx>,
    fails: FunctionValue<'ctx>,
    next_bit: FunctionValue<'ctx>,
    reset: FunctionValue<'ctx>,
    live: FunctionValue<'ctx>,
}

/// One module under construction: the services, a fixture and `main`.
struct Lowering<'ctx> {
    context: &'ctx Context,
    module: Module<'ctx>,
    builder: Builder<'ctx>,
    services: Services<'ctx>,
    live: inkwell::values::GlobalValue<'ctx>,
    freed: inkwell::values::GlobalValue<'ctx>,
}

/// What the lowering of one fixture holds: the frame slots and the flags.
struct Frame<'ctx> {
    function: FunctionValue<'ctx>,
    slots: Vec<inkwell::values::PointerValue<'ctx>>,
    flags: Vec<inkwell::values::PointerValue<'ctx>>,
}

impl<'ctx> Lowering<'ctx> {
    fn new(context: &'ctx Context) -> Self {
        let module = context.create_module("last_use_release");
        let builder = context.create_builder();
        let i1 = context.bool_type();
        let i8 = context.i8_type();
        let i32 = context.i32_type();
        let i64 = context.i64_type();
        let ptr = context.ptr_type(AddressSpace::default());
        let putchar = module.add_function("putchar", i32.fn_type(&[i32.into()], false), None);
        let alloc = module.add_function("azro_test_alloc", ptr.fn_type(&[i64.into()], false), None);
        let use_ = module.add_function(
            "azro_test_use",
            context.void_type().fn_type(&[ptr.into()], false),
            None,
        );
        // The signature of R21: the thread state, the address, the size,
        // the alignment and the allocator. The service reads the address
        // alone.
        let release = module.add_function(
            "azro_test_release",
            context.void_type().fn_type(
                &[ptr.into(), ptr.into(), i64.into(), i64.into(), i32.into()],
                false,
            ),
            None,
        );
        let fails = module.add_function("azro_test_fails", i1.fn_type(&[], false), None);
        let next_bit = module.add_function("azro_test_next_bit", i64.fn_type(&[], false), None);
        let reset = module.add_function(
            "azro_test_reset",
            context.void_type().fn_type(&[i64.into()], false),
            None,
        );
        let live_fn = module.add_function("azro_test_live", i64.fn_type(&[], false), None);
        let live = module.add_global(i64, None, "azro_test_live");
        live.set_initializer(&i64.const_int(0, false));
        let freed = module.add_global(i64, None, "azro_test_freed");
        freed.set_initializer(&i64.const_int(0, false));
        let cursor = module.add_global(i64, None, "azro_test_cursor");
        cursor.set_initializer(&i64.const_int(0, false));
        let mut lowering = Self {
            context,
            module,
            builder,
            services: Services {
                i8,
                i32,
                i64,
                ptr,
                putchar,
                alloc,
                use_,
                release,
                fails,
                next_bit,
                reset,
                live: live_fn,
            },
            live,
            freed,
        };
        lowering.define_services();
        lowering
    }

    fn i64(&self, value: i64) -> IntValue<'ctx> {
        self.services.i64.const_int(value as u64, true)
    }

    fn block(&self, function: FunctionValue<'ctx>, name: &str) -> BasicBlock<'ctx> {
        self.context.append_basic_block(function, name)
    }

    fn call(
        &self,
        function: FunctionValue<'ctx>,
        arguments: &[BasicMetadataValueEnum<'ctx>],
    ) -> Option<BasicValueEnum<'ctx>> {
        let call = self
            .builder
            .build_call(function, arguments, "")
            .expect("the builder is positioned");
        match call.try_as_basic_value() {
            inkwell::values::ValueKind::Basic(value) => Some(value),
            _ => None,
        }
    }

    /// Calls a service that returns a value.
    fn call_value(
        &self,
        function: FunctionValue<'ctx>,
        arguments: &[BasicMetadataValueEnum<'ctx>],
    ) -> BasicValueEnum<'ctx> {
        self.call(function, arguments)
            .expect("the service returns a value")
    }

    fn store_int(&self, slot: inkwell::values::PointerValue<'ctx>, value: IntValue<'ctx>) {
        self.builder.build_store(slot, value).expect("store");
    }

    fn load_int(&self, slot: inkwell::values::PointerValue<'ctx>) -> IntValue<'ctx> {
        self.builder
            .build_load(self.services.i64, slot, "")
            .expect("load")
            .into_int_value()
    }

    fn load_ptr(
        &self,
        slot: inkwell::values::PointerValue<'ctx>,
    ) -> inkwell::values::PointerValue<'ctx> {
        self.builder
            .build_load(self.services.ptr, slot, "")
            .expect("load")
            .into_pointer_value()
    }

    fn store_ptr(
        &self,
        slot: inkwell::values::PointerValue<'ctx>,
        value: inkwell::values::PointerValue<'ctx>,
    ) {
        self.builder.build_store(slot, value).expect("store");
    }

    fn putchar(&self, character: u8) {
        let byte = self.services.i32.const_int(character as u64, false);
        self.call(self.services.putchar, &[byte.into()]);
    }

    /// The digit of a small non-negative number.
    fn digit(&self, value: IntValue<'ctx>) {
        let sum = self
            .builder
            .build_int_add(value, self.i64(b'0' as i64), "")
            .expect("add");
        let byte = self
            .builder
            .build_int_truncate(sum, self.services.i32, "")
            .expect("truncate");
        self.call(self.services.putchar, &[byte.into()]);
    }

    fn add(&self, lhs: IntValue<'ctx>, rhs: IntValue<'ctx>) -> IntValue<'ctx> {
        self.builder.build_int_add(lhs, rhs, "").expect("add")
    }

    fn sub(&self, lhs: IntValue<'ctx>, rhs: IntValue<'ctx>) -> IntValue<'ctx> {
        self.builder.build_int_sub(lhs, rhs, "").expect("sub")
    }

    fn and(&self, lhs: IntValue<'ctx>, rhs: IntValue<'ctx>) -> IntValue<'ctx> {
        self.builder.build_and(lhs, rhs, "").expect("and")
    }

    fn or(&self, lhs: IntValue<'ctx>, rhs: IntValue<'ctx>) -> IntValue<'ctx> {
        self.builder.build_or(lhs, rhs, "").expect("or")
    }

    fn not(&self, value: IntValue<'ctx>) -> IntValue<'ctx> {
        self.builder.build_not(value, "").expect("not")
    }

    fn shift_left(&self, lhs: IntValue<'ctx>, rhs: IntValue<'ctx>) -> IntValue<'ctx> {
        self.builder.build_left_shift(lhs, rhs, "").expect("shl")
    }

    fn shift_right(&self, value: IntValue<'ctx>) -> IntValue<'ctx> {
        self.builder
            .build_right_shift(value, self.i64(1), false, "")
            .expect("lshr")
    }

    fn compare(
        &self,
        predicate: IntPredicate,
        lhs: IntValue<'ctx>,
        rhs: IntValue<'ctx>,
    ) -> IntValue<'ctx> {
        self.builder
            .build_int_compare(predicate, lhs, rhs, "")
            .expect("icmp")
    }

    fn branch(&self, condition: IntValue<'ctx>, then: BasicBlock<'ctx>, else_: BasicBlock<'ctx>) {
        self.builder
            .build_conditional_branch(condition, then, else_)
            .expect("br");
    }

    fn jump(&self, target: BasicBlock<'ctx>) {
        self.builder.build_unconditional_branch(target).expect("br");
    }

    fn ret_void(&self) {
        self.builder.build_return(None).expect("ret");
    }

    fn ret_int(&self, value: IntValue<'ctx>) {
        let returned: &dyn inkwell::values::BasicValue<'ctx> = &value;
        self.builder.build_return(Some(returned)).expect("ret");
    }

    fn ret_ptr(&self, value: inkwell::values::PointerValue<'ctx>) {
        let returned: &dyn inkwell::values::BasicValue<'ctx> = &value;
        self.builder.build_return(Some(returned)).expect("ret");
    }

    // The services: every event prints its kind and the owner (`a2`
    // allocates owner 2, `r2` releases it, `u2` uses it); `X` marks a use
    // after the release and `!` a second release.
    fn define_services(&mut self) {
        let next_bit = self.services.next_bit;
        let entry = self.block(next_bit, "entry");
        self.builder.position_at_end(entry);
        let cursor = self
            .module
            .get_global("azro_test_cursor")
            .expect("the cursor")
            .as_pointer_value();
        let current = self.load_int(cursor);
        let bit = self.and(current, self.i64(1));
        self.store_int(cursor, self.shift_right(current));
        self.ret_int(bit);

        let fails = self.services.fails;
        let entry = self.block(fails, "entry");
        self.builder.position_at_end(entry);
        let bit = self.call_value(next_bit, &[]).into_int_value();
        let fails_value = self.compare(IntPredicate::NE, bit, self.i64(0));
        self.ret_int(fails_value);

        let reset = self.services.reset;
        let entry = self.block(reset, "entry");
        self.builder.position_at_end(entry);
        let bits = reset.get_nth_param(0).expect("bits").into_int_value();
        self.store_int(self.live.as_pointer_value(), self.i64(0));
        self.store_int(self.freed.as_pointer_value(), self.i64(0));
        self.store_int(cursor, bits);
        self.ret_void();

        let alloc = self.services.alloc;
        let entry = self.block(alloc, "entry");
        self.builder.position_at_end(entry);
        let owner = alloc.get_nth_param(0).expect("the owner").into_int_value();
        let bit = self.shift_left(self.i64(1), owner);
        let freed = self.freed.as_pointer_value();
        self.store_int(freed, self.and(self.load_int(freed), self.not(bit)));
        let live = self.live.as_pointer_value();
        self.store_int(live, self.add(self.load_int(live), self.i64(1)));
        self.putchar(b'a');
        self.digit(owner);
        let token = self.add(owner, self.i64(2));
        let pointer = self
            .builder
            .build_int_to_ptr(token, self.services.ptr, "")
            .expect("inttoptr");
        self.ret_ptr(pointer);

        self.define_use();
        self.define_release();

        let live_fn = self.services.live;
        let entry = self.block(live_fn, "entry");
        self.builder.position_at_end(entry);
        let value = self.load_int(live);
        self.ret_int(value);
    }

    /// `azro_test_use(ptr)`: the token of a reference is 1 for a reference
    /// of the caller, 0 for none, and the owner plus 2 otherwise.
    fn define_use(&mut self) {
        let function = self.services.use_;
        let entry = self.block(function, "entry");
        self.builder.position_at_end(entry);
        let pointer = function.get_nth_param(0).expect("p").into_pointer_value();
        let token = self.token_of(pointer);
        let caller = self.compare(IntPredicate::EQ, token, self.i64(1));
        let caller_block = self.block(function, "caller");
        let other = self.block(function, "other");
        self.branch(caller, caller_block, other);
        self.builder.position_at_end(caller_block);
        self.putchar(b'u');
        self.putchar(b'?');
        let done = self.block(function, "done");
        self.jump(done);
        self.builder.position_at_end(other);
        let none = self.compare(IntPredicate::EQ, token, self.i64(0));
        let none_block = self.block(function, "none");
        let owned = self.block(function, "owned");
        self.branch(none, none_block, owned);
        self.builder.position_at_end(none_block);
        self.putchar(b'u');
        self.putchar(b'!');
        self.jump(done);
        self.builder.position_at_end(owned);
        let owner = self.sub(token, self.i64(2));
        let freed = self.freed.as_pointer_value();
        let hit = self.and(self.load_int(freed), self.shift_left(self.i64(1), owner));
        let released = self.compare(IntPredicate::NE, hit, self.i64(0));
        let after = self.block(function, "after");
        let used = self.block(function, "used");
        self.branch(released, after, used);
        self.builder.position_at_end(after);
        self.putchar(b'X');
        self.jump(done);
        self.builder.position_at_end(used);
        self.putchar(b'u');
        self.digit(owner);
        self.jump(done);
        self.builder.position_at_end(done);
        self.ret_void();
    }

    fn define_release(&mut self) {
        let function = self.services.release;
        let entry = self.block(function, "entry");
        self.builder.position_at_end(entry);
        let pointer = function
            .get_nth_param(1)
            .expect("the address")
            .into_pointer_value();
        let owner = self.sub(self.token_of(pointer), self.i64(2));
        let freed = self.freed.as_pointer_value();
        let bit = self.shift_left(self.i64(1), owner);
        let twice = self.compare(
            IntPredicate::NE,
            self.and(self.load_int(freed), bit),
            self.i64(0),
        );
        let double = self.block(function, "double");
        let first = self.block(function, "first");
        self.branch(twice, double, first);
        self.builder.position_at_end(double);
        self.putchar(b'!');
        let done = self.block(function, "done");
        self.jump(done);
        self.builder.position_at_end(first);
        self.store_int(freed, self.or(self.load_int(freed), bit));
        let live = self.live.as_pointer_value();
        self.store_int(live, self.sub(self.load_int(live), self.i64(1)));
        self.putchar(b'r');
        self.digit(owner);
        self.jump(done);
        self.builder.position_at_end(done);
        self.ret_void();
    }

    /// The integer a pointer carries as a token.
    fn token_of(&self, pointer: inkwell::values::PointerValue<'ctx>) -> IntValue<'ctx> {
        self.builder
            .build_ptr_to_int(pointer, self.services.i64, "")
            .expect("ptrtoint")
    }

    /// Lowers one body with the tables of its analysis into the function
    /// `fixture`, and `main`, which runs it on each input and prints the
    /// number of owners still allocated after each run.
    fn lower_fixture(
        &mut self,
        body: &Body,
        analysis: &Analysis,
        inputs: &[i64],
    ) -> Result<(), String> {
        let function = self.module.add_function(
            "fixture",
            self.services.i64.fn_type(&[], false),
            Some(Linkage::External),
        );
        let entry = self.block(function, "entry");
        self.builder.position_at_end(entry);
        let mut frame = Frame {
            function,
            slots: Vec::with_capacity(body.locals.len()),
            flags: Vec::with_capacity(analysis.drop_flags.len()),
        };
        for local in &body.locals {
            let slot = self
                .builder
                .build_alloca(self.services.ptr, &format!("slot_{}", local.name))
                .map_err(|error| error.to_string())?;
            let initial = if local.is_parameter && local.kind.is_reference() {
                self.builder
                    .build_int_to_ptr(self.i64(1), self.services.ptr, "caller")
                    .map_err(|error| error.to_string())?
            } else {
                self.services.ptr.const_null()
            };
            self.store_ptr(slot, initial);
            frame.slots.push(slot);
        }
        for flag in &analysis.drop_flags {
            let slot = self
                .builder
                .build_alloca(self.services.i8, &format!("flag_{}", flag.id))
                .map_err(|error| error.to_string())?;
            self.builder
                .build_store(slot, self.services.i8.const_zero())
                .map_err(|error| error.to_string())?;
            frame.flags.push(slot);
        }
        // The services of the fixtures read no thread state: the first
        // argument of R21 is the null pointer. The allocator is the host
        // allocator, `0`.
        let release_context = ReleaseContext {
            release: self.services.release,
            ctx: self.services.ptr.const_null(),
            allocator: 0,
            pointer_type: self.services.ptr,
            flag_type: self.services.i8,
            flags: frame.flags.clone(),
        };
        let cfg = Cfg::new(body);
        let mut blocks: Vec<Option<BasicBlock<'ctx>>> = vec![None; body.blocks.len()];
        for (index, reachable) in cfg.reachable.iter().enumerate() {
            if *reachable {
                blocks[index] = Some(self.block(function, &format!("b{index}")));
            }
        }
        self.jump(blocks[body.entry.0].expect("the entry is reachable"));
        for (index, block) in body.blocks.iter().enumerate() {
            if !cfg.reachable[index] {
                continue;
            }
            self.builder
                .position_at_end(blocks[index].expect("a reachable block"));
            for statement in 0..=block.statements.len() {
                let point = Point::new(BlockId(index), statement);
                // The leaves the analysis names at this point; those of one
                // owner form one release of its block.
                let sites: Vec<(Leaf<'ctx>, ReleaseMode)> = analysis
                    .last_use_releases
                    .iter()
                    .filter(|site| site.point == point)
                    .map(|site| (leaf(analysis, &frame, site.local, &site.place), site.mode))
                    .collect();
                lower_releases(
                    self.context,
                    &self.builder,
                    function,
                    &release_context,
                    &sites,
                    "site",
                )
                .map_err(|error| error.to_string())?;
                if statement == block.statements.len() {
                    self.lower_terminator(
                        body,
                        analysis,
                        &cfg,
                        index,
                        &frame,
                        &release_context,
                        &blocks,
                    )?;
                } else {
                    self.lower_statement(
                        body,
                        analysis,
                        &block.statements[statement].kind,
                        point,
                        &frame,
                        &release_context,
                    )?;
                }
            }
        }
        self.define_main(function, inputs);
        Ok(())
    }

    /// The cleanup of an exit edge of kind `exit` leaving `point`, as the
    /// analysis published it.
    fn cleanup_of(
        &self,
        analysis: &Analysis,
        exit: ExitKind,
        point: Point,
        at: Position,
        frame: &Frame<'ctx>,
    ) -> Vec<(Leaf<'ctx>, ReleaseMode)> {
        analysis
            .cleanup
            .iter()
            .filter(|cleanup| {
                cleanup.exit == exit && cleanup.point == point && cleanup.position == at
            })
            .flat_map(|cleanup| cleanup.actions.iter())
            .map(|action| {
                (
                    leaf(analysis, frame, action.local, &action.place),
                    action.mode,
                )
            })
            .collect()
    }

    /// The cleanup of the block of error handling, which serves every call
    /// that may fail.
    fn ladder(&self, analysis: &Analysis, frame: &Frame<'ctx>) -> Vec<(Leaf<'ctx>, ReleaseMode)> {
        analysis
            .cleanup
            .iter()
            .filter(|cleanup| cleanup.exit == ExitKind::ErrorBlock)
            .flat_map(|cleanup| cleanup.actions.iter())
            .map(|action| {
                (
                    leaf(analysis, frame, action.local, &action.place),
                    action.mode,
                )
            })
            .collect()
    }

    /// Sets or clears every drop flag of `local`.
    fn set_flags(&mut self, analysis: &Analysis, local: LocalId, set: bool, frame: &Frame<'ctx>) {
        for flag in &analysis.drop_flags {
            if flag.local != local {
                continue;
            }
            let byte = if set {
                self.services.i8.const_int(1, false)
            } else {
                self.services.i8.const_zero()
            };
            self.builder
                .build_store(frame.flags[flag.id], byte)
                .expect("the flag is stored");
        }
    }

    #[allow(clippy::too_many_lines)]
    fn lower_statement(
        &mut self,
        body: &Body,
        analysis: &Analysis,
        kind: &StatementKind,
        point: Point,
        frame: &Frame<'ctx>,
        release_context: &ReleaseContext<'ctx>,
    ) -> Result<(), String> {
        let function = frame.function;
        let slots = &frame.slots;
        match kind {
            StatementKind::Init { target, .. } => {
                // The assignment releases the old value under its mode, then
                // stores the new value and sets the flags of the owner.
                let releases: Vec<(Leaf<'ctx>, ReleaseMode)> = analysis
                    .implicit_releases
                    .iter()
                    .filter(|release| release.point == point)
                    .map(|release| {
                        (
                            leaf(analysis, frame, release.local, &release.place),
                            release.mode,
                        )
                    })
                    .collect();
                lower_releases(
                    self.context,
                    &self.builder,
                    function,
                    release_context,
                    &releases,
                    "assignment",
                )
                .map_err(|error| error.to_string())?;
                let base = target.base;
                if body.locals[base.0].kind.needs_release() {
                    if target.is_plain_local() {
                        let pointer = self
                            .call_value(self.services.alloc, &[self.i64(base.0 as i64).into()])
                            .into_pointer_value();
                        self.store_ptr(slots[base.0], pointer);
                        self.set_flags(analysis, base, true, frame);
                    } else {
                        // A write into a part of an owner is a use of its
                        // block (rule D2), never an allocation: the value
                        // goes into the block.
                        let pointer = self.load_ptr(slots[base.0]);
                        self.call(self.services.use_, &[pointer.into()]);
                    }
                } else {
                    let bit = self
                        .call_value(self.services.next_bit, &[])
                        .into_int_value();
                    let pointer = self
                        .builder
                        .build_int_to_ptr(bit, self.services.ptr, "")
                        .map_err(|error| error.to_string())?;
                    self.store_ptr(slots[base.0], pointer);
                }
            }
            StatementKind::Read { place } | StatementKind::Write { target: place } => {
                let pointer = self.load_ptr(slots[place.base.0]);
                self.call(self.services.use_, &[pointer.into()]);
            }
            StatementKind::SharedBorrow { result, place }
            | StatementKind::ExclusiveBorrow { result, place } => {
                let pointer = self.load_ptr(slots[place.base.0]);
                self.store_ptr(slots[result.0], pointer);
            }
            StatementKind::Copy { target, source } | StatementKind::Move { target, source } => {
                let pointer = self.load_ptr(slots[source.base.0]);
                if body.locals[target.base.0].kind.needs_release() && !target.is_plain_local() {
                    // The value goes into a part of the block of the target:
                    // a use of that block.
                    let block = self.load_ptr(slots[target.base.0]);
                    self.call(self.services.use_, &[block.into()]);
                } else {
                    self.store_ptr(slots[target.base.0], pointer);
                }
                if matches!(kind, StatementKind::Move { .. }) {
                    self.set_flags(analysis, source.base, false, frame);
                    if body.locals[target.base.0].kind.needs_release() {
                        // The target holds the value now: its drop flags are
                        // set, so that an exit releases it (VERIFY-20).
                        self.set_flags(analysis, target.base, true, frame);
                    }
                }
            }
            StatementKind::Release { place } => {
                let releases = vec![(whole(frame, place.base), ReleaseMode::Always)];
                lower_releases(
                    self.context,
                    &self.builder,
                    function,
                    release_context,
                    &releases,
                    "explicit",
                )
                .map_err(|error| error.to_string())?;
                self.set_flags(analysis, place.base, false, frame);
            }
            StatementKind::Call {
                arguments,
                can_fail,
                ..
            } => {
                for argument in arguments {
                    match argument {
                        Argument::Move(place) => {
                            let pointer = self.load_ptr(slots[place.base.0]);
                            self.call(self.services.use_, &[pointer.into()]);
                            if body.locals[place.base.0].kind.needs_release() {
                                let releases =
                                    vec![(whole(frame, place.base), ReleaseMode::Always)];
                                lower_releases(
                                    self.context,
                                    &self.builder,
                                    function,
                                    release_context,
                                    &releases,
                                    "argument",
                                )
                                .map_err(|error| error.to_string())?;
                                self.set_flags(analysis, place.base, false, frame);
                            }
                        }
                        Argument::Read(place) | Argument::Borrow { place, .. } => {
                            let pointer = self.load_ptr(slots[place.base.0]);
                            self.call(self.services.use_, &[pointer.into()]);
                        }
                        Argument::Ref(local) => {
                            let pointer = self.load_ptr(slots[local.0]);
                            self.call(self.services.use_, &[pointer.into()]);
                        }
                    }
                }
                if *can_fail {
                    // The error edge leaves before the statement of the
                    // call: the ladder of the error block runs there.
                    let fails = self.call_value(self.services.fails, &[]).into_int_value();
                    let error = self.block(function, "error");
                    let ok = self.block(function, "ok");
                    self.branch(fails, error, ok);
                    self.builder.position_at_end(error);
                    let ladder = self.ladder(analysis, frame);
                    lower_releases(
                        self.context,
                        &self.builder,
                        function,
                        release_context,
                        &ladder,
                        "ladder",
                    )
                    .map_err(|error| error.to_string())?;
                    // The builder stands where the ladder continues: the
                    // block `error` itself when every release is
                    // unconditional, the continuation of the last release
                    // under a flag otherwise.
                    self.putchar(b'E');
                    self.return_live();
                    self.builder.position_at_end(ok);
                }
            }
        }
        Ok(())
    }

    /// The end of a path: the number of owners still allocated is returned.
    fn return_live(&mut self) {
        let live = self.call_value(self.services.live, &[]).into_int_value();
        self.ret_int(live);
    }

    // The tables of the analysis and the blocks of the body travel together
    // through one lowering; the test builder passes them as they are.
    #[allow(clippy::too_many_arguments)]
    fn lower_terminator(
        &mut self,
        body: &Body,
        analysis: &Analysis,
        cfg: &Cfg,
        index: usize,
        frame: &Frame<'ctx>,
        release_context: &ReleaseContext<'ctx>,
        blocks: &[Option<BasicBlock<'ctx>>],
    ) -> Result<(), String> {
        let function = frame.function;
        let block = &body.blocks[index];
        let point = Point::new(BlockId(index), block.statements.len());
        let at = block.terminator.position;
        let target = |id: BlockId| -> Result<BasicBlock<'ctx>, String> {
            blocks[id.0].ok_or_else(|| format!("the target bb{} is not reachable", id.0))
        };
        match &block.terminator.kind {
            TerminatorKind::Jump(to) => {
                // A jump that leaves a scope releases the owners of the
                // scopes it leaves, as the analysis published for this edge.
                if let Some(exit) = cfg
                    .edges
                    .iter()
                    .find(|edge| edge.from == point && edge.to.block == *to && edge.exit.is_some())
                    .map(|edge| edge.exit.expect("an exit"))
                {
                    let releases = self.cleanup_of(analysis, exit, point, at, frame);
                    lower_releases(
                        self.context,
                        &self.builder,
                        function,
                        release_context,
                        &releases,
                        "scope_exit",
                    )
                    .map_err(|error| error.to_string())?;
                }
                self.jump(target(*to)?);
            }
            TerminatorKind::Branch {
                condition,
                then_block,
                else_block,
            } => {
                let then_cleanup = self.scope_exit(cfg, analysis, point, at, *then_block, frame);
                let else_cleanup = self.scope_exit(cfg, analysis, point, at, *else_block, frame);
                let then_target = target(*then_block)?;
                let else_target = target(*else_block)?;
                // A cleanup of an arm runs in a block of its own, which
                // jumps to the arm; the branch ends the current block.
                let then_entry = if then_cleanup.is_empty() {
                    then_target
                } else {
                    self.block(function, "then_exit")
                };
                let else_entry = if else_cleanup.is_empty() {
                    else_target
                } else {
                    self.block(function, "else_exit")
                };
                let value = self.token_of(self.load_ptr(frame.slots[condition.0]));
                let taken = self.compare(IntPredicate::NE, value, self.i64(0));
                self.branch(taken, then_entry, else_entry);
                for (entry, releases, destination) in [
                    (then_entry, then_cleanup, then_target),
                    (else_entry, else_cleanup, else_target),
                ] {
                    if releases.is_empty() {
                        continue;
                    }
                    self.builder.position_at_end(entry);
                    lower_releases(
                        self.context,
                        &self.builder,
                        function,
                        release_context,
                        &releases,
                        "arm_exit",
                    )
                    .map_err(|error| error.to_string())?;
                    self.jump(destination);
                }
            }
            TerminatorKind::Return(operand) => {
                if let Operand::Place(place) = operand {
                    // The value leaves with the return: the caller owns it.
                    let pointer = self.load_ptr(frame.slots[place.base.0]);
                    self.call(self.services.use_, &[pointer.into()]);
                    self.set_flags(analysis, place.base, false, frame);
                }
                let releases = self.cleanup_of(analysis, ExitKind::Return, point, at, frame);
                lower_releases(
                    self.context,
                    &self.builder,
                    function,
                    release_context,
                    &releases,
                    "return",
                )
                .map_err(|error| error.to_string())?;
                self.return_live();
            }
            TerminatorKind::ReturnError => {
                let releases = self.cleanup_of(analysis, ExitKind::ReturnError, point, at, frame);
                lower_releases(
                    self.context,
                    &self.builder,
                    function,
                    release_context,
                    &releases,
                    "fail",
                )
                .map_err(|error| error.to_string())?;
                self.putchar(b'F');
                self.return_live();
            }
        }
        Ok(())
    }

    /// The cleanup published for the edge from `point` to `to`, when it
    /// leaves a scope.
    fn scope_exit(
        &self,
        cfg: &Cfg,
        analysis: &Analysis,
        point: Point,
        at: Position,
        to: BlockId,
        frame: &Frame<'ctx>,
    ) -> Vec<(Leaf<'ctx>, ReleaseMode)> {
        let Some(exit) = cfg
            .edges
            .iter()
            .find(|edge| edge.from == point && edge.to.block == to && edge.exit.is_some())
            .map(|edge| edge.exit.expect("an exit"))
        else {
            return Vec::new();
        };
        self.cleanup_of(analysis, exit, point, at, frame)
    }

    /// `main`: the fixture on each input, then the number of owners still
    /// allocated, as a digit; a semicolon ends a run.
    fn define_main(&mut self, fixture: FunctionValue<'ctx>, inputs: &[i64]) {
        let main = self.module.add_function(
            "main",
            self.services.i32.fn_type(&[], false),
            Some(Linkage::External),
        );
        let entry = self.block(main, "entry");
        self.builder.position_at_end(entry);
        for &bits in inputs {
            self.call(self.services.reset, &[self.i64(bits).into()]);
            let live = self.call_value(fixture, &[]).into_int_value();
            self.putchar(b'L');
            self.digit(live);
            self.putchar(b';');
        }
        self.ret_int(self.services.i32.const_int(0, false));
    }
}

// ----- the native programs -----

/// Where the objects and the programs of a test go.
fn scratch(tag: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "azro-last-use-release-{tag}-{}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("the scratch directory");
    dir
}

/// Lowers `body` with its analysis into a module, verifies it and returns
/// its text.
fn lowered(body: &Body, analysis: &Analysis, inputs: &[i64]) -> String {
    let context = Context::create();
    let mut lowering = Lowering::new(&context);
    lowering
        .lower_fixture(body, analysis, inputs)
        .expect("the body lowers");
    lowering
        .module
        .verify()
        .unwrap_or_else(|message| panic!("the LLVM verifier rejected the module: {message}"));
    lowering.module.print_to_string().to_string()
}

/// The text of one function of a module: from its `define` to the next one.
fn function_text<'a>(text: &'a str, name: &str) -> &'a str {
    let at = text
        .find(&format!("@{name}("))
        .unwrap_or_else(|| panic!("no function {name}"));
    let start = text[..at].rfind("define ").expect("the definition");
    let end = text[start..]
        .find("\ndefine ")
        .map_or(text.len(), |end| start + end);
    text[start..end].trim()
}

/// Compiles the module of `body` to an object, links it with the C compiler
/// of the host and runs the program once per input of `inputs`.
fn run(body: &Body, analysis: &Analysis, inputs: &[i64], tag: &str) -> String {
    let context = Context::create();
    let mut lowering = Lowering::new(&context);
    lowering
        .lower_fixture(body, analysis, inputs)
        .unwrap_or_else(|error| panic!("{tag}: {error}"));
    lowering.module.verify().unwrap_or_else(|message| {
        panic!("{tag}: the LLVM verifier rejected the module: {message}")
    });
    let dir = scratch(tag);
    let object = dir.join("program.o");
    let program = dir.join("program");
    // The test that calls this holds the lock: the mutex is not re-entrant,
    // so nothing below takes it a second time.
    Target::initialize_native(&InitializationConfig::default()).expect("the native target");
    let triple = TargetMachine::get_default_triple();
    let target = Target::from_triple(&triple).expect("the triple");
    let machine = target
        .create_target_machine(
            &triple,
            "generic",
            "",
            OptimizationLevel::None,
            RelocMode::PIC,
            CodeModel::Default,
        )
        .expect("the target machine");
    machine
        .write_to_file(&lowering.module, FileType::Object, &object)
        .unwrap_or_else(|message| panic!("{tag}: cannot write the object: {message}"));
    let compiler = azro_codegen::link::c_compiler();
    let linked = Command::new(&compiler)
        .arg(&object)
        .arg("-o")
        .arg(&program)
        .output()
        .unwrap_or_else(|error| panic!("{tag}: {compiler:?}: {error}"));
    assert!(
        linked.status.success(),
        "{tag}: the link failed: {}",
        String::from_utf8_lossy(&linked.stderr)
    );
    let child = Command::new(&program)
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap_or_else(|error| panic!("{tag}: {error}"));
    // A program that loops forever is stopped after a while.
    let pid = child.id();
    let watchdog = thread::spawn(move || {
        thread::sleep(Duration::from_secs(20));
        let _ = Command::new("kill").arg(pid.to_string()).status();
    });
    let output = child
        .wait_with_output()
        .unwrap_or_else(|error| panic!("{tag}: {error}"));
    drop(watchdog);
    assert!(
        output.status.success(),
        "{tag}: the program exited with {:?}: {}",
        output.status.code(),
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).expect("the trace is UTF-8")
}

/// The visible part of a trace: the allocations and the releases removed.
fn visible(trace: &str) -> String {
    let characters: Vec<char> = trace.chars().collect();
    let mut kept = String::new();
    let mut index = 0;
    while index < characters.len() {
        let kind = characters[index];
        if (kind == 'a' || kind == 'r')
            && index + 1 < characters.len()
            && characters[index + 1].is_ascii_digit()
        {
            index += 2;
            continue;
        }
        kept.push(kind);
        index += 1;
    }
    kept
}

/// Runs a fixture with owners of pure memory and with owners of a handle:
/// the visible events must be the same, and the first must free every
/// allocation exactly once on every input. Returns the trace of the first.
fn both_ways(build: fn(Pure) -> Body, inputs: &[i64], tag: &str) -> String {
    let pure_body = build(true);
    let pure_analysis = azro_ownership::analyze(&pure_body);
    assert!(
        pure_analysis.is_accepted(),
        "{tag}: {}",
        pure_analysis.render("test.az")
    );
    let handle_body = build(false);
    let handle_analysis = azro_ownership::analyze(&handle_body);
    assert!(handle_analysis.is_accepted(), "{tag}: the handle variant");
    assert!(
        handle_analysis.last_use_releases.is_empty(),
        "{tag}: an owner of a handle has no site"
    );
    let pure_trace = run(&pure_body, &pure_analysis, inputs, &format!("{tag}_pure"));
    let handle_trace = run(
        &handle_body,
        &handle_analysis,
        inputs,
        &format!("{tag}_handle"),
    );
    assert_eq!(
        visible(&pure_trace),
        visible(&handle_trace),
        "{tag}: the visible events differ:\n  pure:   {pure_trace}\n  handle: {handle_trace}"
    );
    assert!(
        !pure_trace.contains('!'),
        "{tag}: a second release: {pure_trace}"
    );
    assert!(
        !pure_trace.contains('X'),
        "{tag}: a use after the release: {pure_trace}"
    );
    for run in pure_trace.split(';').filter(|run| !run.is_empty()) {
        assert!(
            run.ends_with("L0"),
            "{tag}: an owner still allocated at the exit: {run} in {pure_trace}"
        );
    }
    assert_eq!(
        pure_trace.matches('a').count(),
        pure_trace.matches('r').count(),
        "{tag}: an allocation without a release: {pure_trace}"
    );
    pure_trace
}

// ----- the tests -----

/// F1: the owner is released after the last use of its reference, never
/// between the borrow and the use.
#[test]
fn f1_the_owner_is_released_after_the_last_use_of_its_reference() {
    let _lock = lock();
    let trace = both_ways(f1, &[0], "f1");
    assert_eq!(trace, "a0u0r0L0;");
}

/// F2: two owners are released in the order of their last uses.
#[test]
fn f2_two_owners_are_released_in_the_order_of_their_last_uses() {
    let _lock = lock();
    let trace = both_ways(f2, &[0], "f2");
    assert_eq!(trace, "a0a1u0r0u1r1L0;");
}

/// M1: released exactly once on each path where the owner was allocated and
/// never where it was not: the site reads one drop flag.
#[test]
fn m1_the_site_releases_under_the_flag_exactly_once_per_allocation() {
    let _lock = lock();
    // The bit selects the arm: without the allocation nothing is released.
    let trace = both_ways(m1, &[0, 1], "m1");
    assert_eq!(trace, "u?L0;a1u1r1L0;");
    let body = m1(true);
    let analysis = azro_ownership::analyze(&body);
    let text = lowered(&body, &analysis, &[0, 1]);
    let fixture = function_text(&text, "fixture");
    assert_eq!(fixture.matches("call void @azro_test_release").count(), 1);
    assert_eq!(
        fixture.matches("icmp ne i8").count(),
        1,
        "one read of the flag"
    );
    assert_eq!(fixture.matches("alloca i8").count(), 1, "one flag");
}

/// F5: the owner is released on the path of its allocation, with no flag.
#[test]
fn f5_the_flag_of_the_conditional_initialization_disappears() {
    let _lock = lock();
    let trace = both_ways(f5, &[0, 1], "f5");
    assert_eq!(trace, "L0;a1u1r1L0;");
    let body = f5(true);
    let analysis = azro_ownership::analyze(&body);
    let text = lowered(&body, &analysis, &[0, 1]);
    let fixture = function_text(&text, "fixture");
    assert_eq!(fixture.matches("call void @azro_test_release").count(), 1);
    assert!(!fixture.contains("alloca i8"), "no drop flag: {fixture}");
    // The one conditional branch is the `if` of the program.
    assert_eq!(fixture.matches("br i1").count(), 1, "{fixture}");
}

/// F6b: the owner of the body of a loop is released after its last use on
/// every iteration.
#[test]
fn f6b_the_owner_of_a_loop_body_is_released_on_every_iteration() {
    let _lock = lock();
    let trace = both_ways(f6b, &[1], "f6b");
    assert_eq!(trace, "a1u1r1L0;");
}

/// M6: a return and a fail between two uses: each path releases once.
#[test]
fn m6_each_path_releases_once() {
    let _lock = lock();
    let trace = both_ways(m6, &[0, 1, 2, 3], "m6");
    assert_eq!(trace, "a0u0u0r0L0;a0u0r0L0;a0u0r0FL0;a0u0r0L0;");
}

/// M8: a call that may fail after the last use releases nothing on the
/// error path, and keeps the owner in the ladder when it is live there.
#[test]
fn m8_the_ladder_follows_the_liveness_at_the_call() {
    let _lock = lock();
    let a = both_ways(|pure| m8(pure, true), &[0, 1], "m8_a");
    assert_eq!(a, "a0u0r0L0;a0u0r0EL0;");
    let b = both_ways(|pure| m8(pure, false), &[0, 1], "m8_b");
    assert_eq!(b, "a0u0r0L0;a0r0EL0;");
}

/// The IR of a site on each path: an unconditional site is one load and one
/// call; a site under a flag is a read of the flag, a branch around the
/// release, and the flag cleared after it.
#[test]
fn the_ir_of_a_site() {
    let _lock = lock();
    let body = f1(true);
    let analysis = azro_ownership::analyze(&body);
    let text = lowered(&body, &analysis, &[0]);
    let fixture = function_text(&text, "fixture");
    let site = fixture
        .find("call void @azro_test_release")
        .expect("the site emits one call of the release service");
    let before = &fixture[..site];
    assert!(
        before
            .rfind("load ptr")
            .is_some_and(|load| load > before.rfind("br label").unwrap_or(0)),
        "the block is loaded at the site: {fixture}"
    );
    assert!(
        !fixture.contains("icmp"),
        "an unconditional site tests nothing: {fixture}"
    );
    assert_eq!(fixture.matches("call void @azro_test_release").count(), 1);

    let body = m1(true);
    let analysis = azro_ownership::analyze(&body);
    let text = lowered(&body, &analysis, &[0]);
    let fixture = function_text(&text, "fixture");
    let release = fixture
        .find("call void @azro_test_release")
        .expect("the site");
    let after = &fixture[release..];
    assert!(
        after.contains("store i8 0"),
        "the flag is cleared after the release: {fixture}"
    );
    let before = &fixture[..release];
    let last_use = before
        .rfind("call void @azro_test_use")
        .expect("the last use");
    assert!(
        before
            .rfind("icmp ne i8")
            .is_some_and(|read| read > last_use)
            && before.rfind("br i1").is_some_and(|br| br > last_use),
        "the flag is read and branches around the release, after the last use: {fixture}"
    );
}

/// A program that releases nothing implicitly gets the code of today: no
/// call to the release service and no drop flag beyond what the exits of
/// today already emitted, and the compiler of the native subset, which
/// lowers no release point, is untouched.
#[test]
fn a_program_that_releases_nothing_implicitly_gets_the_code_of_today() {
    let _lock = lock();
    for (tag, body, releases) in [
        ("no_owner", no_owner(), 0),
        ("handle_only", handle_only(), 1),
    ] {
        let analysis = azro_ownership::analyze(&body);
        assert!(analysis.is_accepted(), "{tag}");
        assert!(analysis.last_use_releases.is_empty(), "{tag}: no site");
        assert!(
            analysis.implicit_releases.is_empty(),
            "{tag}: no assignment release"
        );
        let text = lowered(&body, &analysis, &[0, 1]);
        let fixture = function_text(&text, "fixture");
        assert_eq!(
            fixture.matches("call void @azro_test_release").count(),
            releases,
            "{tag}: {fixture}"
        );
        assert!(
            !fixture.contains("alloca i8"),
            "{tag}: no drop flag: {fixture}"
        );
    }
    // The compiler of the slice lowers no release point at all: a program
    // of the native subset carries none of this code, before and after the
    // decision.
    let common = common::fixtures();
    let (name, ir) = common
        .iter()
        .find(|(name, _)| *name == "while_break_continue")
        .or_else(|| common.first())
        .expect("a fixture of the slice");
    let options = azro_codegen::CompileOptions {
        optimization: azro_codegen::Optimization::Default,
        out_dir: scratch("slice"),
        stem: "slice".to_string(),
        target_triple: None,
    };
    let compiled = azro_codegen::compile_slice(ir, &options).expect("the slice compiles");
    assert!(
        !compiled.ir_after.contains("azro_mem_") && !compiled.ir_after.contains("drop_flag"),
        "{name}: the slice carries no release point"
    );
    let instructions = compiled
        .ir_after
        .lines()
        .filter(|line| {
            let trimmed = line.trim_start();
            !trimmed.is_empty()
                && !trimmed.starts_with(';')
                && !trimmed.starts_with("define")
                && !trimmed.starts_with("declare")
                // A global of the module (the reference to the version
                // marker of the ABI is in every module) is no instruction.
                && !trimmed.starts_with('@')
                && !trimmed.starts_with("target")
                && !trimmed.starts_with("attributes")
                && !trimmed.starts_with('!')
                && trimmed != "}"
        })
        .count();
    // The count of the pipeline on this program, with no release point and
    // no drop flag: the compiler of the native subset lowers no release
    // point (the module of the decision is declared nowhere), so the count
    // is that of the pipeline alone. 37 is the count the LLVM job printed
    // for this program before and after the decision (the runs of TYPES-07
    // and TYPES-08), on a lowering identical to this one.
    assert_eq!(
        instructions, 37,
        "{name}: instructions of LLVM IR after the pipeline"
    );
    println!(
        "{name}: {instructions} instructions of LLVM IR after the pipeline; no release point, no drop flag"
    );
}

// ----- the counterexamples of the review VERIFY-19 -----

/// The function `fixture` of the lowered module.
fn fixture_text(body: &Body, analysis: &Analysis, inputs: &[i64]) -> String {
    function_text(&lowered(body, analysis, inputs), "fixture").to_string()
}

/// X2: a write into a part of an owner is a use of its block. The owner is
/// released after the write, once: never between its allocation and the
/// write (a use after the release), never again at the return.
#[test]
fn x2_a_write_into_a_part_of_an_owner_is_a_use_of_its_block() {
    let _lock = lock();
    let body = x2(true);
    let analysis = azro_ownership::analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert!(
        analysis.implicit_releases.is_empty() && analysis.cleanup.is_empty(),
        "the write releases nothing and the return releases nothing"
    );
    let trace = run(&body, &analysis, &[0], "x2");
    assert_eq!(trace, "a0u0r0L0;");
    let fixture = fixture_text(&body, &analysis, &[0]);
    let use_at = fixture
        .find("call void @azro_test_use")
        .expect("the write uses the block");
    let release = fixture
        .find("call void @azro_test_release")
        .expect("the site");
    assert!(use_at < release, "the release follows the write: {fixture}");
    assert_eq!(fixture.matches("call void @azro_test_release").count(), 1);
    assert_eq!(
        fixture.matches("call ptr @azro_test_alloc").count(),
        1,
        "the write allocates nothing: {fixture}"
    );
}

/// X3: an unconditional site of a leaf that has a drop flag clears it, or
/// the exit that reads the flag releases the owner a second time on the
/// path through the arm.
#[test]
fn x3_an_unconditional_site_clears_the_flag_of_its_leaf() {
    let _lock = lock();
    // The bit selects the arm: on both paths the owner is released once.
    let trace = both_ways(x3, &[0, 1], "x3");
    assert_eq!(trace, "a0r0L0;a0u0r0L0;");
    let body = x3(true);
    let analysis = azro_ownership::analyze(&body);
    let fixture = fixture_text(&body, &analysis, &[0, 1]);
    assert_eq!(fixture.matches("alloca i8").count(), 1, "one flag");
    assert_eq!(
        fixture.matches("icmp ne i8").count(),
        1,
        "the flag is read at the exit alone: {fixture}"
    );
    assert_eq!(
        fixture.matches("call void @azro_test_release").count(),
        2,
        "the site and the exit: {fixture}"
    );
    // The site is unconditional: its release is followed by the store that
    // clears the flag, before any branch.
    let release = fixture
        .find("call void @azro_test_release")
        .expect("the site");
    let after = &fixture[release..];
    let store = after.find("store i8 0").expect("the site clears the flag");
    assert!(
        !after[..store].contains("br "),
        "nothing branches between the release and the store: {after}"
    );
    // The entry zeroes the flag, then the site and the exit clear it.
    assert_eq!(
        fixture.matches("store i8 0").count(),
        3,
        "the entry, the site and the exit store zero to the flag: {fixture}"
    );
}

/// X4: two leaves of one owner at one site form one release of its block.
#[test]
fn x4_two_leaves_of_one_owner_form_one_release() {
    let _lock = lock();
    let body = x4(true);
    let analysis = azro_ownership::analyze(&body);
    assert!(analysis.is_accepted(), "{}", analysis.render("test.az"));
    assert_eq!(
        analysis.last_use_releases.len(),
        2,
        "the site names the two leaves of the owner"
    );
    assert!(analysis.implicit_releases.is_empty() && analysis.cleanup.is_empty());
    let trace = run(&body, &analysis, &[0], "x4");
    assert_eq!(trace, "a0u0u0u0r0L0;");
    let fixture = fixture_text(&body, &analysis, &[0]);
    assert_eq!(
        fixture.matches("call void @azro_test_release").count(),
        1,
        "one release of the block: {fixture}"
    );
}

/// M1b: a site under the flag, then an unconditional site of the same leaf
/// that has a flag: the second allocation is released once, and the flag
/// is clear at the exit.
#[test]
fn m1b_the_second_allocation_is_released_once() {
    let _lock = lock();
    let trace = both_ways(m1b, &[0, 1], "m1b");
    assert_eq!(trace, "u?a1r1L0;a1u1r1a1r1L0;");
    let body = m1b(true);
    let analysis = azro_ownership::analyze(&body);
    let fixture = fixture_text(&body, &analysis, &[0, 1]);
    assert_eq!(fixture.matches("alloca i8").count(), 1, "one flag");
    assert_eq!(
        fixture.matches("icmp ne i8").count(),
        1,
        "the site under the flag alone reads it: {fixture}"
    );
    // The entry zeroes the flag, then both sites clear it.
    assert_eq!(
        fixture.matches("store i8 0").count(),
        3,
        "the entry and both sites store zero to the flag: {fixture}"
    );
    assert_eq!(
        fixture.matches("call void @azro_test_release").count(),
        2,
        "one call per site: {fixture}"
    );
}

/// M1c, the loop form: the allocation of the previous iteration is released
/// after the use of `r` when the arm runs, and by the assignment under the
/// flag otherwise; never twice.
#[test]
fn m1c_the_previous_allocation_is_released_once_per_iteration() {
    let _lock = lock();
    // One bit per iteration, the condition of the arm and of the `break`:
    // the arm runs at the first iteration; at the second; at the third,
    // after an assignment that released the first allocation.
    let trace = both_ways(m1c, &[1, 2, 4], "m1c");
    assert_eq!(trace, "u?a1r1L0;a1u1r1a1r1L0;a1r1a1u1r1a1r1L0;");
    let body = m1c(true);
    let analysis = azro_ownership::analyze(&body);
    let fixture = fixture_text(&body, &analysis, &[1, 2, 4]);
    assert_eq!(fixture.matches("alloca i8").count(), 1, "one flag");
    assert_eq!(
        fixture.matches("icmp ne i8").count(),
        2,
        "the site and the assignment read the flag: {fixture}"
    );
}

/// TYPES-12, F6: a release clears the drop flag of its leaf and every other
/// flag of its owner the entry names, after the call and inside the guard of
/// the release; the other flags guard nothing.
#[test]
fn a_release_clears_every_flag_of_its_owner_the_entry_names() {
    let _lock = lock();
    for guarded in [true, false] {
        let context = Context::create();
        let module = context.create_module("clears");
        let builder = context.create_builder();
        let i8 = context.i8_type();
        let i64 = context.i64_type();
        let i32 = context.i32_type();
        let ptr = context.ptr_type(AddressSpace::default());
        let release = module.add_function(
            "azro_test_release",
            context.void_type().fn_type(
                &[ptr.into(), ptr.into(), i64.into(), i64.into(), i32.into()],
                false,
            ),
            None,
        );
        let function = module.add_function("f", context.void_type().fn_type(&[], false), None);
        let entry = context.append_basic_block(function, "entry");
        builder.position_at_end(entry);
        let owner = builder.build_alloca(ptr, "owner").expect("the slot");
        let flag0 = builder.build_alloca(i8, "flag0").expect("a flag");
        let flag1 = builder.build_alloca(i8, "flag1").expect("a flag");
        let release_context = ReleaseContext {
            release,
            ctx: ptr.const_null(),
            allocator: 0,
            pointer_type: ptr,
            flag_type: i8,
            flags: vec![flag0, flag1],
        };
        let (size, align) = layout();
        let leaf = Leaf {
            owner,
            flag: Some(0),
            clears: vec![1],
            size,
            align,
        };
        let mode = if guarded {
            ReleaseMode::IfFlag(0)
        } else {
            ReleaseMode::Always
        };
        lower_releases(
            &context,
            &builder,
            function,
            &release_context,
            &[(leaf, mode)],
            "site",
        )
        .expect("the release lowers");
        builder.build_return(None).expect("the return");
        let text = module.print_to_string().to_string();
        // One call, then the clear of the flag of the leaf and of the other
        // flag of the owner, in the block that holds the call.
        assert_eq!(
            text.matches("call void @azro_test_release").count(),
            1,
            "{text}"
        );
        let call = text.find("call void @azro_test_release").expect("the call");
        let after = &text[call..];
        assert!(
            after.contains("store i8 0, ptr %flag0") && after.contains("store i8 0, ptr %flag1"),
            "the two flags are cleared after the release: {text}"
        );
        assert_eq!(text.matches("store i8 0").count(), 2, "{text}");
        // The other flag guards nothing: the flag of the leaf alone is read,
        // and only under the mode that guards.
        assert_eq!(
            text.matches("icmp ne i8").count(),
            usize::from(guarded),
            "{text}"
        );
    }
}

mod common;
