//! The lowering of the release points of the explicit domain (decision
//! D-AZ-0142-1; `docs/architecture/EXPLICIT_RELEASE_AND_LOANS_REVISION.md`,
//! rules R2, R5 and R8): an owner of pure memory is released after its last
//! use on each path, at a last-use site, and an exit or an assignment
//! releases it only when it still holds a value there.
//!
//! A release point is lowered as one call to the release service of the ABI,
//! R21 `azro_mem_block_release(ctx, address, size, align, allocator)` (AZ-0145,
//! slice 1), which frees the memory of the block and nothing else: for an
//! owner of pure memory there is nothing to release but the memory. The
//! layout is recomputed from the element type of the owner, the one the
//! translation fixed for its local (A5: one layout per owner local), under
//! the mode the ownership analysis published for the leaf:
//!
//! | Mode | LLVM IR |
//! |---|---|
//! | `Always` | `%p = load ptr, ptr %owner` and `call void @azro_mem_block_release(ptr %ctx, ptr %p, i64 size, i64 align, i32 0)`; then `store i8 0, ptr %flag_f` when the leaf has a drop flag |
//! | `IfFlag` | `%flag = load i8, ptr %flag_f`; `%set = icmp ne i8 %flag, 0`; `br %set, %release, %after`; in `%release`: the two instructions of `Always`, then `store i8 0, ptr %flag_f` and `br %after` |
//!
//! On a path that reaches an `IfFlag` point without an allocation the flag
//! is clear and the branch emits nothing. The release clears the flag of its
//! leaf in both modes (rule R5: the flag is cleared by every release): the
//! tables of the analysis say so for every site, and an unconditional site
//! whose leaf has a flag is followed, on some paths, by an exit or an
//! assignment that reads that flag (the counterexample X3 of the review
//! VERIFY-19: left set, it released the owner a second time).
//!
//! One release per owner per release point. A release clears the drop flag
//! of each of its leaves and every other flag of the owner the tables list
//! with it (TYPES-12, F6), inside its guard. The analysis names leaves, and
//! several leaves of one owner may hold a value at one point; they form one
//! release of the block of that owner, since one call frees it. The entries
//! of [`lower_releases`] that share the slot of an owner are grouped:
//! unconditional when one of them is `Always`, otherwise guarded by the
//! flags of its leaves, the first that is set, and the release clears every
//! one of them (the counterexample X4 of the review VERIFY-19: one call per
//! entry freed the block twice).
//!
//! No instruction kind, no guard and no bookkeeping are added: the drop flag
//! of an exit is read at one more kind of place, and cleared at one more. A
//! program that releases nothing implicitly has no release point, so the
//! lowering emits nothing for it.
//!
//! The module imports the `ReleaseMode` of `azro-ownership` (AZ-0145, D-W8):
//! one definition of the modes serves the analysis and the lowering. It
//! depends on Inkwell and is declared by `lower.rs` behind the `llvm23-1`
//! feature.

use inkwell::IntPredicate;
use inkwell::basic_block::BasicBlock;
use inkwell::builder::{Builder, BuilderError};
use inkwell::context::Context;
use inkwell::types::IntType;
use inkwell::values::{FunctionValue, PointerValue};

pub use azro_ownership::ReleaseMode;

/// One leaf released at a release point: the frame slot of its owner, the
/// drop flag of the leaf when it has one, the other flags of the owner the
/// release clears, and the layout of the block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Leaf<'ctx> {
    /// The frame slot of the owner local (an `alloca` of `ptr`): the address
    /// of its block, which every allocation into the local stored here (A2:
    /// one slot per owner local).
    pub owner: PointerValue<'ctx>,
    /// The index of the drop flag of the leaf in [`ReleaseContext::flags`],
    /// when the leaf has one. Every release of the leaf clears it, and it
    /// guards the release when the mode is [`ReleaseMode::IfFlag`].
    pub flag: Option<usize>,
    /// The other drop flags of the owner, in [`ReleaseContext::flags`], that
    /// the tables clear with this release (TYPES-12, F6: a site names a
    /// leaf, but the flag of the owner itself is cleared too). They guard
    /// nothing; they are cleared after the release, inside its guard.
    pub clears: Vec<usize>,
    /// The size in bytes of the block of the owner: one element of its type.
    pub size: i64,
    /// The alignment of the block.
    pub align: i64,
}

/// What the lowering of a release point needs for one function.
pub struct ReleaseContext<'ctx> {
    /// The service that releases a block: `void (ptr, ptr, i64, i64, i32)`,
    /// R21. It frees the memory of the block and nothing else.
    pub release: FunctionValue<'ctx>,
    /// The thread state, the first argument of every service.
    pub ctx: PointerValue<'ctx>,
    /// The allocator the block was allocated through: the host allocator,
    /// `0`, the only one of the first slice.
    pub allocator: i32,
    /// The type of a pointer in the module, the type of the block of an
    /// owner.
    pub pointer_type: inkwell::types::PointerType<'ctx>,
    /// The type of a drop flag: one byte of the frame.
    pub flag_type: IntType<'ctx>,
    /// The frame slot of every drop flag of the function: an `alloca` of the
    /// flag type, zero on entry. A flag id names its slot through the map of
    /// the function and not through its position here (AZ-0147, BACKEND-60):
    /// the plan lists each flag once, and a duplicated id is refused.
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

/// Emits one release of the owner of `leaf`, at the position of the
/// builder, in `mode`: the one entry of [`lower_releases`].
pub fn lower_release<'ctx>(
    context: &'ctx Context,
    builder: &Builder<'ctx>,
    function: FunctionValue<'ctx>,
    release_context: &ReleaseContext<'ctx>,
    leaf: Leaf<'ctx>,
    mode: ReleaseMode,
    prefix: &str,
) -> Result<(), ReleaseError> {
    lower_releases(
        context,
        builder,
        function,
        release_context,
        &[(leaf, mode)],
        prefix,
    )
}

/// Emits the releases of one release point, one per owner.
///
/// The entries are the leaves the analysis names at the point, in its
/// order; those that share the slot of an owner form one release of its
/// block, unconditional when one of them is [`ReleaseMode::Always`] and
/// guarded by the flags of its leaves otherwise. An unconditional release
/// emits the two instructions of today and clears the flags of the leaves
/// that have one. A release under a flag ends the current block with a
/// branch around the release: two blocks are appended to `function` per
/// flag, named with `prefix`, and the builder continues at the entry of the
/// last continuation, so the caller lowers what follows the release point
/// there.
pub fn lower_releases<'ctx>(
    context: &'ctx Context,
    builder: &Builder<'ctx>,
    function: FunctionValue<'ctx>,
    release_context: &ReleaseContext<'ctx>,
    releases: &[(Leaf<'ctx>, ReleaseMode)],
    prefix: &str,
) -> Result<(), ReleaseError> {
    let mut groups: Vec<Group<'ctx>> = Vec::new();
    for (leaf, mode) in releases {
        if matches!(mode, ReleaseMode::IfFlag(_)) && leaf.flag.is_none() {
            return Err(ReleaseError(
                "a release under a flag for a leaf that has none".to_string(),
            ));
        }
        let group = match groups.iter_mut().find(|group| group.owner == leaf.owner) {
            Some(group) => group,
            None => {
                groups.push(Group {
                    owner: leaf.owner,
                    always: false,
                    flags: Vec::new(),
                    clears: Vec::new(),
                    size: leaf.size,
                    align: leaf.align,
                });
                groups
                    .last_mut()
                    .expect("the group of an owner, just pushed")
            }
        };
        group.always |= *mode == ReleaseMode::Always;
        if let Some(flag) = leaf.flag
            && !group.flags.contains(&flag)
        {
            group.flags.push(flag);
        }
        for clear in &leaf.clears {
            if !group.flags.contains(clear) && !group.clears.contains(clear) {
                group.clears.push(*clear);
            }
        }
    }
    for (index, group) in groups.iter().enumerate() {
        let prefix = format!("{prefix}{index}.");
        if group.always {
            emit_release(builder, release_context, group)?;
            clear_flags(builder, release_context, &group.flags)?;
            clear_flags(builder, release_context, &group.clears)?;
            continue;
        }
        // Under the flags of the leaves, one after the other: the first that
        // is set releases the block and clears them all, so no later guard
        // releases it again. Every entry of a guarded group is under a flag
        // and has one (checked above), so the list is not empty.
        let after: BasicBlock<'ctx> =
            context.append_basic_block(function, &format!("{prefix}after"));
        let release: BasicBlock<'ctx> =
            context.append_basic_block(function, &format!("{prefix}release"));
        let last = group.flags.len() - 1;
        for (position, flag) in group.flags.iter().enumerate() {
            let slot = flag_slot(release_context, *flag)?;
            let loaded = builder
                .build_load(
                    release_context.flag_type,
                    slot,
                    &format!("{prefix}flag{position}"),
                )?
                .into_int_value();
            let set = builder.build_int_compare(
                IntPredicate::NE,
                loaded,
                release_context.flag_type.const_zero(),
                &format!("{prefix}set{position}"),
            )?;
            let clear = if position == last {
                after
            } else {
                context.append_basic_block(function, &format!("{prefix}guard{position}"))
            };
            builder.build_conditional_branch(set, release, clear)?;
            if position != last {
                builder.position_at_end(clear);
            }
        }
        builder.position_at_end(release);
        emit_release(builder, release_context, group)?;
        clear_flags(builder, release_context, &group.flags)?;
        clear_flags(builder, release_context, &group.clears)?;
        builder.build_unconditional_branch(after)?;
        builder.position_at_end(after);
    }
    Ok(())
}

/// One release of an owner at a release point: what its entries say together.
struct Group<'ctx> {
    /// The slot of the owner: the entries of one owner share it.
    owner: PointerValue<'ctx>,
    /// One entry is unconditional: the block holds a value on every path.
    always: bool,
    /// The drop flags of the leaves, each once, in the order of the entries.
    flags: Vec<usize>,
    /// The other flags of the owner the releases clear (TYPES-12, F6).
    clears: Vec<usize>,
    /// The layout of the block of the owner, the same for its entries (A5).
    size: i64,
    align: i64,
}

fn flag_slot<'ctx>(
    release_context: &ReleaseContext<'ctx>,
    flag: usize,
) -> Result<PointerValue<'ctx>, ReleaseError> {
    release_context.flags.get(flag).copied().ok_or_else(|| {
        ReleaseError(format!(
            "no drop flag with the index {flag} in this function"
        ))
    })
}

/// The release of a block: the address in the slot of the owner, then one
/// call to R21 with the layout of the owner and the allocator.
fn emit_release<'ctx>(
    builder: &Builder<'ctx>,
    release_context: &ReleaseContext<'ctx>,
    group: &Group<'ctx>,
) -> Result<(), ReleaseError> {
    let pointer = builder.build_load(release_context.pointer_type, group.owner, "block")?;
    let context = release_context.flag_type.get_context();
    let i64 = context.i64_type();
    let i32 = context.i32_type();
    builder.build_call(
        release_context.release,
        &[
            release_context.ctx.into(),
            pointer.into(),
            i64.const_int(group.size as u64, false).into(),
            i64.const_int(group.align as u64, false).into(),
            i32.const_int(release_context.allocator as u64, true).into(),
        ],
        "",
    )?;
    Ok(())
}

/// Clears the drop flags of the leaves of an owner after its release,
/// whatever the mode of the release (rule R5).
fn clear_flags<'ctx>(
    builder: &Builder<'ctx>,
    release_context: &ReleaseContext<'ctx>,
    flags: &[usize],
) -> Result<(), ReleaseError> {
    for &flag in flags {
        builder.build_store(
            flag_slot(release_context, flag)?,
            release_context.flag_type.const_zero(),
        )?;
    }
    Ok(())
}
