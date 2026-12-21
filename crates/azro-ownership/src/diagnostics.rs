//! The diagnostics of the ownership analysis.
//!
//! A diagnostic has the form that the proposal gives in its section 7:
//! `error <identifier> at <file>:<line>:<column>: <message>`, followed by one
//! line per label that points at a second position, as the position of the
//! move that explains a use of a moved value.

use crate::facts::{BorrowKind, Position};
use std::fmt;

/// The identifiers of the subset (proposal, section 7.2).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum DiagnosticKind {
    /// Use of a value that was moved or released.
    Moved,
    /// A second move of a value.
    MoveTwice,
    /// Use of a value that is not initialized on every path.
    Uninitialized,
    /// A borrow that conflicts with a loan in scope.
    Conflict,
    /// An access that conflicts with a loan in scope.
    Access,
    /// A move out of a borrowed value.
    MovedWhileLoaned,
    /// A borrow that outlives the owner of its value.
    Escape,
}

impl DiagnosticKind {
    pub fn identifier(self) -> &'static str {
        match self {
            DiagnosticKind::Moved => "E-MEM-MOVED",
            DiagnosticKind::MoveTwice => "E-MEM-MOVE-TWICE",
            DiagnosticKind::Uninitialized => "E-MEM-UNINIT",
            DiagnosticKind::Conflict => "E-MEM-CONFLICT",
            DiagnosticKind::Access => "E-MEM-ACCESS",
            DiagnosticKind::MovedWhileLoaned => "E-MEM-MOVED-LOAN",
            DiagnosticKind::Escape => "E-MEM-ESCAPE",
        }
    }
}

impl fmt::Display for DiagnosticKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.identifier())
    }
}

/// A second position of a diagnostic: the move, the loan or the path that
/// explains the error.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Label {
    pub position: Position,
    pub text: String,
}

impl Label {
    pub fn new(position: Position, text: impl Into<String>) -> Self {
        Self {
            position,
            text: text.into(),
        }
    }
}

/// A diagnostic of the ownership analysis.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnostic {
    pub kind: DiagnosticKind,
    /// The position of the conflicting access or of the use.
    pub position: Position,
    /// The place the diagnostic is about, as the messages name it.
    pub place: String,
    /// The explanation in plain words.
    pub message: String,
    pub labels: Vec<Label>,
}

impl Diagnostic {
    pub fn new(
        kind: DiagnosticKind,
        position: Position,
        place: impl Into<String>,
        message: impl Into<String>,
    ) -> Self {
        Self {
            kind,
            position,
            place: place.into(),
            message: message.into(),
            labels: Vec::new(),
        }
    }

    pub fn with_label(mut self, position: Position, text: impl Into<String>) -> Self {
        self.labels.push(Label::new(position, text));
        self
    }

    /// The first line, in the form of the proposal.
    pub fn headline(&self, file: &str) -> String {
        format!(
            "error {} at {}:{}: {}",
            self.kind.identifier(),
            file,
            self.position,
            self.message
        )
    }

    /// The whole diagnostic: the headline and its labels.
    pub fn render(&self, file: &str) -> String {
        let mut lines = vec![self.headline(file)];
        for label in &self.labels {
            lines.push(format!("  --> {}:{}: {}", file, label.position, label.text));
        }
        lines.join("\n")
    }
}

impl fmt::Display for Diagnostic {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.headline("<file>"))
    }
}

/// The name of a borrow in the messages.
pub fn borrow_name(kind: BorrowKind) -> &'static str {
    match kind {
        BorrowKind::Shared => "shared borrow",
        BorrowKind::Exclusive => "exclusive borrow",
    }
}
