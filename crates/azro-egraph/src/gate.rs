//! The gate of the pass: a candidate is installed only behind a validation
//! record that says PASS for exactly that candidate.
//!
//! The crate holds no checker. The independent authority (`azro-verify-kernel`
//! through the Verified Optimization Layer) checks the candidate against the
//! input and returns a [`ValidationRecord`]; [`apply`] installs the candidate
//! only when that record says PASS, comes from the authority, names the
//! version of this pass and of its rule table, and binds the exact input the
//! pass ran on and the exact candidate it returned. Anything else keeps the
//! last verified region: the gate fails closed (RB-04, RB-05, RB-06, SN-10).
//!
//! The pass has no way to build a record that says PASS: [`Verdict`] is read
//! from the name the authority writes ([`Verdict::parse`]), and nothing in
//! [`crate::pass`] constructs one (G-03, CK-03).

use crate::pass::Outcome;
use crate::rules::RULE_TABLE_VERSION;
use crate::term::Region;

/// The name of the crate, as the record names the pass.
pub const PASS_NAME: &str = "azro-egraph";

/// The version of the crate, as the record names the pass.
pub const PASS_VERSION: &str = env!("CARGO_PKG_VERSION");

/// The only authority whose record the gate accepts. The kernel
/// `crates/azro-verify-kernel` is the only crate that returns PASS for a
/// proof; the Verified Optimization Layer hands its verdict over.
pub const AUTHORITY: &str = "azro-verify-kernel";

/// The verdict of the authority on a candidate. No other value exists.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Verdict {
    /// The candidate is proved equal to the input on its accepted inputs.
    Pass,
    /// The candidate is proved different from the input.
    Fail,
    /// The authority could not decide.
    Inconclusive,
}

impl Verdict {
    /// The name of the verdict in the record.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Pass => "PASS",
            Self::Fail => "FAIL",
            Self::Inconclusive => "INCONCLUSIVE",
        }
    }

    /// The verdict of its name in the record; any other name is `None`, so a
    /// misspelt or missing verdict never reads as PASS.
    pub fn parse(name: &str) -> Option<Self> {
        match name {
            "PASS" => Some(Self::Pass),
            "FAIL" => Some(Self::Fail),
            "INCONCLUSIVE" => Some(Self::Inconclusive),
            _ => None,
        }
    }
}

/// The validation record of one candidate: what the authority returned for
/// the exact input and the exact candidate, with the identity of the pass
/// the record is for. The record binds the regions themselves, which is
/// stronger than a digest of them: a record made for another input or
/// another candidate never applies.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValidationRecord {
    /// The verdict of the authority.
    pub verdict: Verdict,
    /// The name of the authority that returned the verdict.
    pub checker: String,
    /// The version of the authority that returned the verdict.
    pub checker_version: String,
    /// The name of the pass the record is for.
    pub pass_name: String,
    /// The version of the pass the record is for.
    pub pass_version: String,
    /// The version of the rule table of the pass the record is for.
    pub rule_table_version: u16,
    /// The input the pass ran on.
    pub input: Region,
    /// The candidate the pass returned.
    pub candidate: Region,
}

impl ValidationRecord {
    /// A record of the authority for the input and the candidate of an
    /// outcome of the pass, with the verdict the authority gave. The pass
    /// never calls this function: a producer of records does, with the
    /// verdict it read from the authority.
    pub fn new(
        verdict: Verdict,
        checker_version: impl Into<String>,
        input: &Region,
        outcome: &Outcome,
    ) -> Self {
        Self {
            verdict,
            checker: AUTHORITY.to_owned(),
            checker_version: checker_version.into(),
            pass_name: PASS_NAME.to_owned(),
            pass_version: PASS_VERSION.to_owned(),
            rule_table_version: RULE_TABLE_VERSION,
            input: input.clone(),
            candidate: outcome.candidate.clone(),
        }
    }
}

/// Why a record does not install its candidate.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Refusal {
    /// The verdict is not PASS.
    Verdict(Verdict),
    /// The record does not come from the authority.
    Checker,
    /// The record is for another version of the pass.
    PassVersion,
    /// The record is for another version of the rule table.
    RuleTableVersion,
    /// The record was made for another input.
    Input,
    /// The record was made for another candidate.
    Candidate,
}

impl std::fmt::Display for Refusal {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Verdict(verdict) => write!(f, "the verdict is {verdict:?}, not PASS"),
            Self::Checker => f.write_str("the record does not come from the authority"),
            Self::PassVersion => f.write_str("the record is for another version of the pass"),
            Self::RuleTableVersion => f.write_str("the record is for another rule table"),
            Self::Input => f.write_str("the record was made for another input"),
            Self::Candidate => f.write_str("the record was made for another candidate"),
        }
    }
}

/// The result of the gate on one outcome: the region to continue with, and
/// the refusal when the candidate was not installed.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Decision {
    /// The region to continue with: the candidate when the record installed
    /// it, otherwise the last verified region.
    pub region: Region,
    /// Whether the candidate was installed.
    pub installed: bool,
    /// Why the candidate was not installed.
    pub refusal: Option<Refusal>,
}

/// Applies the verdict of a record. The candidate of the outcome becomes the
/// region to continue with only when the record says PASS for it; otherwise
/// the last verified region stays and the decision names the refusal.
#[must_use]
pub fn apply(verified: &Region, outcome: &Outcome, record: &ValidationRecord) -> Decision {
    let refusal = if record.verdict != Verdict::Pass {
        Refusal::Verdict(record.verdict)
    } else if record.checker != AUTHORITY {
        Refusal::Checker
    } else if record.pass_name != PASS_NAME || record.pass_version != PASS_VERSION {
        Refusal::PassVersion
    } else if record.rule_table_version != RULE_TABLE_VERSION {
        Refusal::RuleTableVersion
    } else if &record.input != verified {
        Refusal::Input
    } else if outcome.candidate != record.candidate {
        Refusal::Candidate
    } else {
        return Decision {
            region: outcome.candidate.clone(),
            installed: true,
            refusal: None,
        };
    };
    Decision {
        region: verified.clone(),
        installed: false,
        refusal: Some(refusal),
    }
}
