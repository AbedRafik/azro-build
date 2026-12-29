//! The lowering of the release points of the explicit domain (decision
//! D-AZ-0142-1; `docs/architecture/EXPLICIT_RELEASE_AND_LOANS_REVISION.md`,
//! rules R2, R5 and R8): an owner of pure memory is released after its last
//! use on each path, at a last-use site, and an exit or an assignment
//! releases it only when it still holds a value there.
//!
//! A release point is lowered as the release of today, one call to the
//! service that releases the block (it runs `drop_in_place` on the value,
//! nothing for an owner of pure memory, then one `deallocate`), under the
//! mode the ownership analysis published for the leaf:
//!
//! | Mode | LLVM IR |
//! |---|---|
//! | `Always` | `%p = load ptr, ptr %owner` then `call void @release(ptr %p)` |
//! | `IfFlag(f)` | `%flag = load i8, ptr %flag_f`; `%set = icmp ne i8 %flag, 0`; `br %set, %release, %after`; in `%release`: the two instructions of `Always`, then `store i8 0, ptr %flag_f` and `br %after` |
//!
//! On a path that reaches an `IfFlag` point without an allocation the flag
//! is clear and the branch emits nothing. No instruction kind, no guard and
//! no bookkeeping are added: the drop flag of an exit is read at one more
//! kind of place. A program that releases nothing implicitly has no release
//! point, so the lowering emits nothing for it.
//!
//! The module depends on Inkwell and on the standard library alone, so that
//! it can be included where the builder of the explicit domain lowers a
//! function: it names no type of `azro-ownership`. The builder does not
//! exist yet (NOGC section 1.1); until it declares the module, the tests of
//! `tests/last_use_release.rs` include this file by its path.

use inkwell::IntPredicate;
use inkwell::basic_block::BasicBlock;
use inkwell::builder::{Builder, BuilderError};
use inkwell::context::Context;
use inkwell::types::IntType;
use inkwell::values::{FunctionValue, PointerValue};

/// How a release point is released, as the ownership analysis publishes it
/// (`ReleaseMode` of `azro-ownership`, mirrored here).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReleaseMode {
    /// The owner holds a value on every path that reaches the point.
    Always,
    /// The owner holds a value on some paths only: the release runs when the
    /// drop flag with this index is set.
    IfFlag(usize),
}

/// What the lowering of a release point needs for one function.
pub struct ReleaseContext<'ctx> {
    /// The service that releases a block: `void (ptr)`. It runs
    /// `drop_in_place` on the value, nothing for an owner of pure memory,
    /// and one `deallocate`: the release of today, as one call.
    pub release: FunctionValue<'ctx>,
    /// The type of a pointer in the module, the type of the block of an
    /// owner.
    pub pointer_type: inkwell::types::PointerType<'ctx>,
    /// The type of a drop flag: one byte of the frame.
    pub flag_type: IntType<'ctx>,
    /// The frame slot of every drop flag of the function, by the index the
    /// analysis gave it: an `alloca` of the flag type, zero on entry.
    pub flags: Vec<PointerValue<'ctx>>,
}

/// A failure of the lowering.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReleaseError(pub String);

impl std::fmt::Display for ReleaseError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&self.0)
    }
}

impl std::error::Error for ReleaseError {}

impl From<BuilderError> for ReleaseError {
    fn from(error: BuilderError) -> Self {
        Self(error.to_string())
    }
}

/// Emits one release of the owner whose block is in the frame slot `owner`
/// (an `alloca` of `ptr`), at the position of the builder, in `mode`.
///
/// In the mode [`ReleaseMode::IfFlag`] the current block ends in a branch
/// around the release: two blocks are appended to `function`, named with
/// `prefix`, and the builder continues at the entry of the second, so the
/// caller lowers what follows the release point there. In the mode
/// [`ReleaseMode::Always`] nothing moves.
pub fn lower_release<'ctx>(
    context: &'ctx Context,
    builder: &Builder<'ctx>,
    function: FunctionValue<'ctx>,
    release_context: &ReleaseContext<'ctx>,
    owner: PointerValue<'ctx>,
    mode: ReleaseMode,
    prefix: &str,
) -> Result<(), ReleaseError> {
    match mode {
        ReleaseMode::Always => emit_release(builder, release_context, owner),
        ReleaseMode::IfFlag(index) => {
            let flag = *release_context.flags.get(index).ok_or_else(|| {
                ReleaseError(format!(
                    "no drop flag with the index {index} in this function"
                ))
            })?;
            let loaded = builder
                .build_load(release_context.flag_type, flag, &format!("{prefix}flag"))?
                .into_int_value();
            let set = builder.build_int_compare(
                IntPredicate::NE,
                loaded,
                release_context.flag_type.const_zero(),
                &format!("{prefix}set"),
            )?;
            let release_block: BasicBlock<'ctx> =
                context.append_basic_block(function, &format!("{prefix}release"));
            let after: BasicBlock<'ctx> =
                context.append_basic_block(function, &format!("{prefix}after"));
            builder.build_conditional_branch(set, release_block, after)?;
            builder.position_at_end(release_block);
            emit_release(builder, release_context, owner)?;
            builder.build_store(flag, release_context.flag_type.const_zero())?;
            builder.build_unconditional_branch(after)?;
            builder.position_at_end(after);
            Ok(())
        }
    }
}

/// Emits the releases of one release point, in the order the analysis lists
/// them: the leaves of one owner form one release of that owner, then the
/// next owner. A release under a flag ends the current block; the builder
/// continues in the last continuation.
pub fn lower_releases<'ctx>(
    context: &'ctx Context,
    builder: &Builder<'ctx>,
    function: FunctionValue<'ctx>,
    release_context: &ReleaseContext<'ctx>,
    releases: &[(PointerValue<'ctx>, ReleaseMode)],
    prefix: &str,
) -> Result<(), ReleaseError> {
    for (index, (owner, mode)) in releases.iter().enumerate() {
        lower_release(
            context,
            builder,
            function,
            release_context,
            *owner,
            *mode,
            &format!("{prefix}{index}."),
        )?;
    }
    Ok(())
}

/// The release of today: the block of the owner, then one call to the
/// service that releases it.
fn emit_release<'ctx>(
    builder: &Builder<'ctx>,
    release_context: &ReleaseContext<'ctx>,
    owner: PointerValue<'ctx>,
) -> Result<(), ReleaseError> {
    let block = builder.build_load(release_context.pointer_type, owner, "block")?;
    builder.build_call(release_context.release, &[block.into()], "")?;
    Ok(())
}
