//! The parts the two binaries of the package `azroc` share: the semantic
//! styles of the terminal and the decision of color ([`term`]) and the
//! reports of the failures and of the answers of clap ([`report`]). `azroc`
//! and `azro` take them from here, so both speak with one wording and one
//! decision of color per stream.

pub mod native;
pub mod report;
pub mod term;
