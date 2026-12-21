//! The vocabulary of every analysis of the crate (item 1 of the brief): the
//! properties and the outcome with its four constructors.
//!
//! A boolean is never the result of an analysis. [`Outcome::Proven`] carries
//! its evidence (an analysis, or the digest of a certificate that the kernel
//! checked), [`Outcome::Violation`] carries a diagnostic, [`Outcome::Unknown`]
//! carries the limit that stopped the work and [`Outcome::NotApplicable`]
//! carries its reason. Nothing converts an UNKNOWN into a PASS.

use azro_ir::SourceLoc;
use azro_verify_kernel::KERNEL_VERSION;

/// A property that an analysis establishes for a function.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Property {
    /// The rules of explicit memory: moves, borrows, aliasing and cleanup.
    Memory,
    /// Definite initialization before every use.
    Init,
    /// Indexes within the bounds of their sequence.
    Bounds,
    /// Integer arithmetic: no division by zero, no wrap of a sum, of a
    /// difference or of a product.
    Int,
    /// The obligations of the contracts of a verified file.
    Contracts,
    /// The audit of unsafe blocks.
    Unsafe,
}

impl Property {
    /// Every property, in the order of the profiles of the brief.
    pub const ALL: [Property; 6] = [
        Property::Memory,
        Property::Init,
        Property::Bounds,
        Property::Int,
        Property::Contracts,
        Property::Unsafe,
    ];

    /// The name of the profile.
    pub const fn name(self) -> &'static str {
        match self {
            Property::Memory => "memory",
            Property::Init => "init",
            Property::Bounds => "bounds",
            Property::Int => "int",
            Property::Contracts => "contracts",
            Property::Unsafe => "unsafe",
        }
    }
}

/// Why a property does not hold: a diagnostic, rendered by the front end.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Diagnostic {
    /// The identifier of the diagnostic, for example `AZ-V-DIV-ZERO`.
    pub code: String,
    /// The message, with the names of the values it speaks of.
    pub message: String,
}

impl Diagnostic {
    /// A diagnostic with its code and its message.
    pub fn new(code: &str, message: impl Into<String>) -> Self {
        Diagnostic {
            code: code.to_owned(),
            message: message.into(),
        }
    }
}

/// The evidence of a PROVEN outcome.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Evidence {
    /// PROVEN by an automatic analysis of this crate, outside the kernel:
    /// the analysis is sound by its own construction, which its documentation
    /// states.
    Analysis {
        /// The name of the analysis.
        analysis: &'static str,
        /// What the analysis established, in plain words.
        detail: String,
    },
    /// PROVEN by a certificate that the kernel checked: the digests tie the
    /// PASS of the kernel to the exact goal, the exact context and the exact
    /// certificate.
    Certificate {
        /// The version of the kernel that checked the certificate.
        kernel: String,
        /// The SHA-256 digest of the encoded certificate.
        digest: String,
        /// The digest of the goal.
        goal: String,
        /// The digest of the context.
        context: String,
        /// The key of the check: kernel, format, registry, context and goal.
        key: String,
        /// What produced the certificate: a strategy of the synthesis or the
        /// name of a theorem of a corpus.
        via: String,
    },
    /// PROVEN by several certificates, one per path or per step.
    Set(Vec<Evidence>),
    /// PROVEN because there is nothing to prove.
    Vacuous {
        /// Why there is nothing to prove.
        detail: String,
    },
}

impl Evidence {
    /// A short description of the evidence.
    pub fn describe(&self) -> String {
        match self {
            Evidence::Analysis { analysis, detail } => format!("analysis {analysis}: {detail}"),
            Evidence::Certificate {
                digest, via, key, ..
            } => format!("certificate {via}, digest {digest}, key {key}"),
            Evidence::Set(parts) => {
                let inner: Vec<String> = parts.iter().map(Evidence::describe).collect();
                format!("{} certificates: {}", inner.len(), inner.join("; "))
            }
            Evidence::Vacuous { detail } => format!("nothing to prove: {detail}"),
        }
    }
}

/// The limit that stopped the work. An UNKNOWN always names one of them.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Limit {
    /// The budget of steps, of paths or of rounds was reached.
    Budget(String),
    /// A construct outside the fragment that the analysis decides.
    Unsupported(String),
    /// A loop without an invariant, or another absent invariant.
    AbsentInvariant(String),
    /// The obligation is not linear in the variables of the kernel.
    Nonlinear,
    /// No strategy of the synthesis found a certificate that the kernel
    /// accepts.
    NoCertificate,
    /// The negation of the obligation is certified, but no concrete input
    /// shows that the path is reachable.
    Reachability,
    /// The contract or the function is ill-formed for this analysis.
    IllFormed(String),
    /// The kernel could not decide.
    Kernel(String),
}

impl Limit {
    /// The limit in plain words.
    pub fn describe(&self) -> String {
        match self {
            Limit::Budget(what) => format!("the budget of {what} is exhausted"),
            Limit::Unsupported(construct) => {
                format!("unsupported construct: {construct}")
            }
            Limit::AbsentInvariant(construct) => {
                format!("absent invariant: {construct}")
            }
            Limit::Nonlinear => "the obligation is not linear".to_owned(),
            Limit::NoCertificate => {
                "no certificate accepted by the kernel within the strategies".to_owned()
            }
            Limit::Reachability => {
                "the negation is certified but the reachability of the path is not established"
                    .to_owned()
            }
            Limit::IllFormed(message) => format!("ill-formed: {message}"),
            Limit::Kernel(reason) => format!("the kernel could not decide: {reason}"),
        }
    }
}

/// The outcome of an analysis for one property.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Outcome {
    /// The property holds, with the evidence that establishes it.
    Proven {
        /// The analysis or the certificate.
        evidence: Evidence,
    },
    /// The property does not hold.
    Violation {
        /// The diagnostic.
        diagnostic: Diagnostic,
    },
    /// The analysis could not decide; `limit` says why.
    Unknown {
        /// The limit that stopped the work.
        limit: Limit,
    },
    /// The property is not an obligation here; `reason` says why.
    NotApplicable {
        /// Why the property does not apply.
        reason: String,
    },
}

impl Outcome {
    /// The outcome in plain words, with its evidence, diagnostic, limit or
    /// reason.
    pub fn describe(&self) -> String {
        match self {
            Outcome::Proven { evidence } => format!("PROVEN by {}", evidence.describe()),
            Outcome::Violation { diagnostic } => {
                format!("VIOLATION {}: {}", diagnostic.code, diagnostic.message)
            }
            Outcome::Unknown { limit } => format!("UNKNOWN: {}", limit.describe()),
            Outcome::NotApplicable { reason } => format!("NOT APPLICABLE: {reason}"),
        }
    }
}

/// The result of an analysis for one property of one function, at one
/// position or for the whole function.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Finding {
    /// The name of the function.
    pub function: String,
    /// The property.
    pub property: Property,
    /// The position of the instruction or of the clause, or `None` for a
    /// property of the whole function.
    pub position: Option<SourceLoc>,
    /// The outcome.
    pub outcome: Outcome,
}

impl Finding {
    /// A finding.
    pub fn new(
        function: &str,
        property: Property,
        position: Option<SourceLoc>,
        outcome: Outcome,
    ) -> Self {
        Finding {
            function: function.to_owned(),
            property,
            position,
            outcome,
        }
    }

    /// A finding PROVEN by an analysis.
    pub fn by_analysis(
        function: &str,
        property: Property,
        position: Option<SourceLoc>,
        analysis: &'static str,
        detail: String,
    ) -> Self {
        Finding::new(
            function,
            property,
            position,
            Outcome::Proven {
                evidence: Evidence::Analysis { analysis, detail },
            },
        )
    }

    /// A finding in VIOLATION.
    pub fn violation(
        function: &str,
        property: Property,
        position: Option<SourceLoc>,
        code: &str,
        message: String,
    ) -> Self {
        Finding::new(
            function,
            property,
            position,
            Outcome::Violation {
                diagnostic: Diagnostic::new(code, message),
            },
        )
    }

    /// A finding in UNKNOWN.
    pub fn unknown(
        function: &str,
        property: Property,
        position: Option<SourceLoc>,
        limit: Limit,
    ) -> Self {
        Finding::new(function, property, position, Outcome::Unknown { limit })
    }

    /// A finding NOT APPLICABLE.
    pub fn not_applicable(
        function: &str,
        property: Property,
        position: Option<SourceLoc>,
        reason: String,
    ) -> Self {
        Finding::new(
            function,
            property,
            position,
            Outcome::NotApplicable { reason },
        )
    }

    /// The finding in one line: the function, the property, the position and
    /// the outcome.
    pub fn describe(&self) -> String {
        let position = match self.position {
            Some(loc) => loc.to_string(),
            None => "-".to_owned(),
        };
        format!(
            "{} {}: {} {}",
            self.function,
            self.property.name(),
            position,
            self.outcome.describe()
        )
    }

    /// The digest of the kernel version that this crate uses for its
    /// certificates; a convenience for the readers of the evidence.
    pub fn kernel_version(&self) -> &'static str {
        KERNEL_VERSION
    }
}
