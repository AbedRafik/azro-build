//! The evidence record of one pass run (`VERIFIED_OPTIMIZATION_LAYER_SPEC`,
//! section 5): its types, its writer and its fail-closed validator.
//!
//! The record is the only output a person or a script reads to learn what the
//! gate decided. Its validator treats a record as hostile input: a member
//! that is absent, empty, of the wrong shape, or that disagrees with what
//! the validator recomputes makes the record invalid.

use crate::contract::{Contract, Strategy};
use crate::json::Json;
use crate::sha256::{is_hex, sha256_hex};
use crate::snapshot::is_current_snapshot_record;

/// The version of the record schema (EV-16).
pub const SCHEMA_VERSION: i64 = 1;

/// The five components of the trusted base (section 6.5), named in the
/// `residual_trusted` of every record with verdict PASS (EV-12).
pub const TRUSTED_COMPONENTS: [&str; 5] = [
    "the canonical printer of azro-ir",
    "the structural verifier of azro-ir",
    "the checker of azro-opt and its certificate validator",
    "the JSON parser and validator of azro-opt",
    "the gate of azro-opt",
];

/// The kinds of run (section 8.1): a run of the compiler, or a run that
/// validates a pass.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RunKind {
    /// A run of the compiler.
    Compile,
    /// A run that validates a pass.
    Validation,
}

impl RunKind {
    /// The name in the record and in the path of the run directory.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Compile => "compile",
            Self::Validation => "validation",
        }
    }
}

/// The outcome of one check, and the verdict of a run: the three values of
/// section 5.4. No other value exists.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Outcome {
    /// The check established its obligation.
    Pass,
    /// The check established that the candidate is wrong.
    Fail,
    /// The check could not establish its obligation.
    Inconclusive,
}

impl Outcome {
    /// The name in the record.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Pass => "PASS",
            Self::Fail => "FAIL",
            Self::Inconclusive => "INCONCLUSIVE",
        }
    }

    /// The outcome of its name.
    #[must_use]
    pub fn parse(name: &str) -> Option<Self> {
        match name {
            "PASS" => Some(Self::Pass),
            "FAIL" => Some(Self::Fail),
            "INCONCLUSIVE" => Some(Self::Inconclusive),
            _ => None,
        }
    }
}

/// The verdict of a run.
pub type Verdict = Outcome;

/// One entry of the `checks` of a record (section 5.4).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckEntry {
    /// The identifier of the check in the contract.
    pub id: String,
    /// One of the kinds of section 6.4.
    pub kind: String,
    /// The outcome.
    pub outcome: Outcome,
    /// A code of [`REASONS`]; `None` when the outcome is PASS.
    pub reason: Option<String>,
    /// Text; an IR position is `@function/block/index`.
    pub diagnostic: String,
    /// Paths relative to the run directory.
    pub artifacts: Vec<String>,
}

impl CheckEntry {
    /// A passing entry.
    #[must_use]
    pub fn passed(id: &str, kind: &str) -> Self {
        Self {
            id: id.to_owned(),
            kind: kind.to_owned(),
            outcome: Outcome::Pass,
            reason: None,
            diagnostic: String::new(),
            artifacts: Vec::new(),
        }
    }

    /// An entry that did not pass.
    #[must_use]
    pub fn not_passed(
        id: &str,
        kind: &str,
        outcome: Outcome,
        reason: &str,
        diagnostic: &str,
        artifacts: Vec<String>,
    ) -> Self {
        debug_assert_ne!(outcome, Outcome::Pass);
        debug_assert!(REASONS.contains(&reason), "unknown reason `{reason}`");
        Self {
            id: id.to_owned(),
            kind: kind.to_owned(),
            outcome,
            reason: Some(reason.to_owned()),
            diagnostic: diagnostic.to_owned(),
            artifacts,
        }
    }

    /// The entry as a JSON value.
    #[must_use]
    pub fn to_json(&self) -> Json {
        Json::object(vec![
            ("id", Json::string(&self.id)),
            ("kind", Json::string(&self.kind)),
            ("outcome", Json::string(self.outcome.as_str())),
            (
                "reason",
                match &self.reason {
                    Some(reason) => Json::string(reason),
                    None => Json::Null,
                },
            ),
            ("diagnostic", Json::string(&self.diagnostic)),
            ("artifacts", Json::strings(&self.artifacts)),
        ])
    }
}

/// What the verdict does not establish (EV-12).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Residual {
    /// `skipped-construct`, `bound` or `trusted-component`.
    pub kind: String,
    /// The statement.
    pub text: String,
}

/// The codes of section 7.2 this version writes.
pub const REASONS: &[&str] = &[
    "counterexample",
    "invariant-violated",
    "ir-out-of-vocabulary",
    "location-invented",
    "location-lost",
    "condition-false",
    "binding-mismatch",
    "witness-invalid",
    "evidence-forged",
    "evidence-malformed",
    "nondeterministic-pass",
    "precondition-false",
    "unsupported-construct",
    "missing-semantic-rule",
    "checker-timeout",
    "resource-limit",
    "pass-limit-exceeded",
    "pass-aborted",
    "not-run",
    "not-run-after-fail",
    "not-run-after-inconclusive",
    "suite-not-run",
    "not-run-correctness-rejected",
];

/// The members of `environment` beside `checker` (section 5.6).
pub const ENVIRONMENT_MEMBERS: [&str; 13] = [
    "commit",
    "os",
    "cpu",
    "ram",
    "compiler_version",
    "runtime_version",
    "llvm_patch",
    "inkwell_version",
    "inkwell_features",
    "flags",
    "environment_variables",
    "input_hash",
    "exact_command",
];

/// The members of the environment whose value is a list of strings.
pub const LIST_MEMBERS: [&str; 3] = ["inkwell_features", "flags", "environment_variables"];

/// The record of one pass run.
#[derive(Clone, Debug, PartialEq)]
pub struct Evidence {
    /// The kind of run.
    pub run_kind: RunKind,
    /// The id of the pass, copied from the contract.
    pub pass_id: String,
    /// The version of the pass, copied from the contract.
    pub pass_version: String,
    /// The digest of the contract file the gate loaded.
    pub contract_digest: String,
    /// The snapshot record of the input.
    pub input: Json,
    /// The snapshot record of the candidate; `None` when the pass did not
    /// run or did not return.
    pub output: Option<Json>,
    /// The context.
    pub context: Json,
    /// The pass-authored part; `None` when the pass did not run or did not
    /// return.
    pub claims: Option<Json>,
    /// The limits of the contract.
    pub limits: Json,
    /// The check entries.
    pub checks: Vec<CheckEntry>,
    /// The verdict.
    pub verdict: Verdict,
    /// The environment.
    pub environment: Json,
    /// What the verdict does not establish.
    pub residual_trusted: Vec<Residual>,
}

fn member<'a>(object: &'a Json, name: &str) -> Result<&'a Json, String> {
    object
        .get(name)
        .ok_or_else(|| format!("the member `{name}` is absent"))
}

fn text<'a>(object: &'a Json, name: &str) -> Result<&'a str, String> {
    member(object, name)?
        .as_str()
        .ok_or_else(|| format!("the member `{name}` is not a string"))
}

fn non_empty<'a>(object: &'a Json, name: &str) -> Result<&'a str, String> {
    let value = text(object, name)?;
    if value.is_empty() {
        return Err(format!("the member `{name}` is empty"));
    }
    Ok(value)
}

fn digest_text<'a>(object: &'a Json, name: &str) -> Result<&'a str, String> {
    let value = non_empty(object, name)?;
    if !is_hex(value, 64) {
        return Err(format!("the member `{name}` is not a digest"));
    }
    Ok(value)
}

fn string_list<'a>(value: &'a Json, name: &str) -> Result<&'a [Json], String> {
    value
        .get(name)
        .and_then(Json::as_array)
        .ok_or_else(|| format!("the member `{name}` is not a list"))
}

/// The verdict that follows from the entries (section 5.4, RB-03): PASS only
/// when every declared check has exactly one entry and every entry is PASS,
/// FAIL when one entry is FAIL, INCONCLUSIVE otherwise. The second value is
/// the reason: that of the first FAIL entry, else that of the first entry
/// that is not PASS, else `not-run` when a declared check has no entry.
#[must_use]
pub fn verdict_of(entries: &[CheckEntry], declared: &[String]) -> (Verdict, Option<String>) {
    if let Some(failure) = entries.iter().find(|entry| entry.outcome == Outcome::Fail) {
        return (Outcome::Fail, failure.reason.clone());
    }
    let complete = declared
        .iter()
        .all(|id| entries.iter().filter(|entry| entry.id == *id).count() == 1);
    if complete
        && entries.len() == declared.len()
        && entries.iter().all(|entry| entry.outcome == Outcome::Pass)
    {
        return (Outcome::Pass, None);
    }
    let reason = entries
        .iter()
        .find(|entry| entry.outcome != Outcome::Pass)
        .and_then(|entry| entry.reason.clone())
        .unwrap_or_else(|| "not-run".to_owned());
    (Outcome::Inconclusive, Some(reason))
}

impl Evidence {
    /// The record as a JSON value, its members in the order of section 5.7.
    #[must_use]
    pub fn to_json(&self) -> Json {
        Json::object(vec![
            ("schema_version", Json::Int(SCHEMA_VERSION)),
            ("run_kind", Json::string(self.run_kind.as_str())),
            (
                "pass",
                Json::object(vec![
                    ("id", Json::string(&self.pass_id)),
                    ("version", Json::string(&self.pass_version)),
                ]),
            ),
            ("contract_digest", Json::string(&self.contract_digest)),
            ("input", self.input.clone()),
            ("output", self.output.clone().unwrap_or(Json::Null)),
            ("context", self.context.clone()),
            ("claims", self.claims.clone().unwrap_or(Json::Null)),
            ("limits", self.limits.clone()),
            (
                "checks",
                Json::Array(self.checks.iter().map(CheckEntry::to_json).collect()),
            ),
            ("verdict", Json::string(self.verdict.as_str())),
            ("environment", self.environment.clone()),
            (
                "residual_trusted",
                Json::Array(
                    self.residual_trusted
                        .iter()
                        .map(|residual| {
                            Json::object(vec![
                                ("kind", Json::string(&residual.kind)),
                                ("text", Json::string(&residual.text)),
                            ])
                        })
                        .collect(),
                ),
            ),
        ])
    }

    /// The record as JSON text.
    pub fn write(&self) -> Result<String, crate::json::JsonError> {
        self.to_json().write()
    }

    /// Validates a record read back from bytes, against the contract of the
    /// run. Every deviation makes the record invalid.
    pub fn from_json(value: &Json, contract: &Contract) -> Result<Evidence, String> {
        if value.as_object().map(<[_]>::len) != Some(13) {
            return Err("the record does not have its 13 members".to_owned());
        }
        match member(value, "schema_version")?.as_int() {
            Some(SCHEMA_VERSION) => {}
            _ => return Err("the member `schema_version` is not 1".to_owned()),
        }
        let run_kind = match text(value, "run_kind")? {
            "compile" => RunKind::Compile,
            "validation" => RunKind::Validation,
            other => return Err(format!("the member `run_kind` is `{other}`")),
        };
        let pass = member(value, "pass")?;
        let pass_id = non_empty(pass, "id")?.to_owned();
        let pass_version = non_empty(pass, "version")?.to_owned();
        if pass_id != contract.id() || pass_version != contract.version() {
            return Err("the member `pass` differs from the contract".to_owned());
        }
        let contract_digest = digest_text(value, "contract_digest")?.to_owned();
        let input = member(value, "input")?.clone();
        let snapshot_record = |record: &Json, name: &str| -> Result<(), String> {
            if record.as_object().map(<[_]>::len) != Some(5) || !is_current_snapshot_record(record)
            {
                return Err(format!(
                    "the member `{name}` is not a snapshot record of this build"
                ));
            }
            Ok(())
        };
        snapshot_record(&input, "input")?;
        let output_value = member(value, "output")?;
        let output = if output_value.is_null() {
            None
        } else {
            snapshot_record(output_value, "output")?;
            Some(output_value.clone())
        };
        let context = member(value, "context")?.clone();
        let context_text = context.canonical_object_text().map_err(|_| {
            "the member `context` is not an object of strings and objects".to_owned()
        })?;
        let context_digest = sha256_hex(context_text.as_bytes());
        let claims_value = member(value, "claims")?;
        let claims = if claims_value.is_null() {
            None
        } else {
            if let Err(message) = Self::validate_claims(
                claims_value,
                contract,
                &context_digest,
                text(&input, "canonical_digest")?,
                output
                    .as_ref()
                    .map(|record| text(record, "canonical_digest"))
                    .transpose()?,
            ) {
                let refused = value
                    .get("checks")
                    .and_then(Json::as_array)
                    .is_some_and(|entries| {
                        entries.iter().any(|entry| {
                            entry.get("id").and_then(Json::as_str) == Some("integrity")
                                && entry.get("outcome").and_then(Json::as_str) != Some("PASS")
                        })
                    });
                if !refused {
                    return Err(message);
                }
            }
            Some(claims_value.clone())
        };
        if output.is_none() && claims.is_some() {
            return Err("the member `claims` is present without `output`".to_owned());
        }
        let limits = member(value, "limits")?;
        for name in crate::contract::Limits::names() {
            match limits.get(name).and_then(Json::as_int) {
                Some(value) if value > 0 => {}
                _ => return Err(format!("the limit `{name}` is absent or not above zero")),
            }
        }
        let mut checks = Vec::new();
        for check in string_list(value, "checks")? {
            checks.push(Self::validate_entry(check)?);
        }
        if checks
            .iter()
            .enumerate()
            .any(|(index, entry)| checks[index + 1..].iter().any(|other| other.id == entry.id))
        {
            return Err("two check entries have the same id".to_owned());
        }
        let declared = contract.declared_checks(run_kind);
        let (verdict, _) = verdict_of(&checks, &declared);
        let recorded = Outcome::parse(text(value, "verdict")?)
            .ok_or("the member `verdict` is not a verdict")?;
        if recorded != verdict {
            return Err(format!(
                "the member `verdict` is {} and its entries give {}",
                recorded.as_str(),
                verdict.as_str()
            ));
        }
        let environment = member(value, "environment")?.clone();
        Self::validate_environment(&environment, &input)?;
        let residual_values = member(value, "residual_trusted")?
            .as_array()
            .filter(|list| !list.is_empty())
            .ok_or("the member `residual_trusted` is not a non-empty list")?;
        let mut residual_trusted = Vec::with_capacity(residual_values.len());
        for residual in residual_values {
            let kind = non_empty(residual, "kind")?.to_owned();
            if !matches!(
                kind.as_str(),
                "skipped-construct" | "bound" | "trusted-component"
            ) {
                return Err(format!(
                    "the kind `{kind}` of a residual component is unknown"
                ));
            }
            residual_trusted.push(Residual {
                kind,
                text: non_empty(residual, "text")?.to_owned(),
            });
        }
        if verdict == Outcome::Pass
            && residual_trusted
                .iter()
                .filter(|residual| residual.kind == "trusted-component")
                .count()
                != TRUSTED_COMPONENTS.len()
        {
            return Err(
                "a record with verdict PASS does not name the five trusted components".to_owned(),
            );
        }
        Ok(Evidence {
            run_kind,
            pass_id,
            pass_version,
            contract_digest,
            input,
            output,
            context,
            claims,
            limits: limits.clone(),
            checks,
            verdict,
            environment,
            residual_trusted,
        })
    }

    fn validate_claims(
        claims: &Json,
        contract: &Contract,
        context_digest: &str,
        input_digest: &str,
        output_digest: Option<&str>,
    ) -> Result<(), String> {
        let object = claims
            .as_object()
            .ok_or("the member `claims` is not an object")?;
        if object
            .iter()
            .any(|(name, _)| name == "checks" || name == "verdict")
            || claims.contains_any_string(&["PASS", "FAIL", "INCONCLUSIVE"])
        {
            return Err("the claims hold an outcome: evidence-forged".to_owned());
        }
        let strategy = claims
            .get("strategy")
            .and_then(Json::as_str)
            .ok_or("the claims have no `strategy`")?;
        if Strategy::parse(strategy) != Some(contract.strategy()) {
            return Err("the strategy of the claims differs from the contract".to_owned());
        }
        if digest_text(claims, "context_digest")? != context_digest {
            return Err("the claims name another context: binding-mismatch".to_owned());
        }
        string_list(claims, "required_facts")?;
        string_list(claims, "assumptions")?;
        if contract.strategy() == Strategy::Certificate
            && claims.get("witness").is_none_or(Json::is_null)
        {
            return Err("the claims of a certificate have no `witness`".to_owned());
        }
        for (name, computed) in [
            ("input_digest", Some(input_digest)),
            ("output_digest", output_digest),
        ] {
            if claims.get(name).is_some_and(|value| !value.is_null())
                && digest_text(claims, name)? != computed.unwrap_or("")
            {
                return Err(format!(
                    "the `{name}` of the claims differs from the computed digest: binding-mismatch"
                ));
            }
        }
        Ok(())
    }

    fn validate_entry(value: &Json) -> Result<CheckEntry, String> {
        if value.as_object().map(<[_]>::len) != Some(6) {
            return Err("a check entry does not have its six members".to_owned());
        }
        let id = non_empty(value, "id")?.to_owned();
        let kind = non_empty(value, "kind")?.to_owned();
        let outcome = Outcome::parse(text(value, "outcome")?)
            .ok_or("the outcome of a check entry is unknown")?;
        let reason_value = member(value, "reason")?;
        let reason = match (outcome, reason_value) {
            (Outcome::Pass, Json::Null) => None,
            (Outcome::Pass, _) => return Err("a passing entry carries a reason".to_owned()),
            (_, Json::Str(code)) if REASONS.contains(&code.as_str()) => Some(code.clone()),
            (_, _) => return Err("the reason of a check entry is not a code".to_owned()),
        };
        let diagnostic = text(value, "diagnostic")?.to_owned();
        let artifacts = string_list(value, "artifacts")?
            .iter()
            .map(|item| {
                item.as_str()
                    .map(str::to_owned)
                    .ok_or_else(|| "an artifact is not a string".to_owned())
            })
            .collect::<Result<Vec<_>, _>>()?;
        Ok(CheckEntry {
            id,
            kind,
            outcome,
            reason,
            diagnostic,
            artifacts,
        })
    }

    fn validate_environment(environment: &Json, input: &Json) -> Result<(), String> {
        let checker = member(environment, "checker")?;
        non_empty(checker, "id")?;
        non_empty(checker, "version")?;
        for name in ENVIRONMENT_MEMBERS {
            member(environment, name)?;
            if LIST_MEMBERS.contains(&name) {
                for item in string_list(environment, name)? {
                    let text = item
                        .as_str()
                        .ok_or_else(|| format!("an element of `{name}` is not a string"))?;
                    if text.is_empty() || (name == "environment_variables" && text.contains('=')) {
                        return Err(format!("an element of `{name}` is invalid"));
                    }
                }
            } else {
                non_empty(environment, name)?;
            }
        }
        if text(environment, "input_hash")? != text(input, "canonical_digest")? {
            return Err("the `input_hash` differs from `input.canonical_digest`".to_owned());
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{CheckEntry, Outcome, TRUSTED_COMPONENTS, verdict_of};

    #[test]
    fn the_verdict_follows_the_entries() {
        let declared = |ids: &[&str]| ids.iter().map(|id| (*id).to_owned()).collect::<Vec<_>>();
        let pass = |id: &str| CheckEntry::passed(id, "kind");
        let fail = |id: &str| {
            CheckEntry::not_passed(id, "kind", Outcome::Fail, "witness-invalid", "", Vec::new())
        };
        let unsure = |id: &str| {
            CheckEntry::not_passed(id, "kind", Outcome::Inconclusive, "not-run", "", Vec::new())
        };
        assert_eq!(
            verdict_of(&[pass("a"), pass("b")], &declared(&["a", "b"])),
            (Outcome::Pass, None)
        );
        assert_eq!(
            verdict_of(&[pass("a")], &declared(&["a", "b"])),
            (Outcome::Inconclusive, Some("not-run".to_owned()))
        );
        assert_eq!(
            verdict_of(&[pass("a"), pass("a")], &declared(&["a"])).0,
            Outcome::Inconclusive
        );
        assert_eq!(
            verdict_of(&[unsure("a"), fail("b")], &declared(&["a", "b"])),
            (Outcome::Fail, Some("witness-invalid".to_owned()))
        );
        assert_eq!(
            verdict_of(&[fail("b"), unsure("a")], &declared(&["a", "b"])).1,
            Some("witness-invalid".to_owned())
        );
        assert_eq!(
            verdict_of(&[unsure("a")], &declared(&["a"])),
            (Outcome::Inconclusive, Some("not-run".to_owned()))
        );
        assert_eq!(TRUSTED_COMPONENTS.len(), 5);
        let entry = fail("semantic");
        let json = entry.to_json();
        assert_eq!(
            json.get("reason").and_then(crate::json::Json::as_str),
            Some("witness-invalid")
        );
        assert_eq!(
            CheckEntry::passed("x", "k").to_json().get("reason"),
            Some(&crate::json::Json::Null)
        );
    }
}
