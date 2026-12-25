//! The target of the tests of the crate: one fixture of the triple and of
//! the data layout that goes with it, shared by every test that builds the
//! `Context` of the contract.
//!
//! A fixture of the tests only: by it no target, and no pair of a target
//! with a platform, is declared supported.

/// A target triple with the data layout of the target it names.
pub(crate) struct Target {
    pub(crate) triple: &'static str,
    pub(crate) data_layout: &'static str,
}

/// The one fixture of the tests of the crate: the only place of the sources
/// of the crate where the triple and its data layout are written.
/// `test_support::the_target_is_one_fixture` binds it.
pub(crate) const TARGET: Target = Target {
    triple: "x86_64-unknown-linux-gnu",
    data_layout: "e-m:e-p270:32:32-p271:32:32-p272:64:64-i64:64-i128:128-f80:128-n8:16:32:64-S128",
};
