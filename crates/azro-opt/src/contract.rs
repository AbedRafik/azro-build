//! The contract of a pass (section 4.1 of `VERIFIED_OPTIMIZATION_LAYER_SPEC`)
//! and the context of a run (section 2.2).
//!
//! A contract is a JSON file. The gate loads it with [`Contract::from_bytes`],
//! which validates every member and names the first invalid one (CT-01), and
//! which computes the digest of the file as loaded (CT-09). No JSON Schema
//! document exists in the repository yet (open point 8 of section 11), so
//! the validator here is the schema of this version: the members are those
//! of the table of section 4.1, plus `canonical_form_version` and
//! `digest_algorithm`, which the gate needs to compare snapshot records
//! (SN-09), and the names of the members of `limits` are those of
//! [`LIMIT_NAMES`].

use azro_ir::Module;

use crate::evidence::RunKind;
use crate::json::{self, Json};
use crate::sha256::{is_hex, sha256_hex};
use crate::vocabulary::{self, FAMILIES, TYPES};

/// The identity of the checker, written in `environment.checker`.
pub const CHECKER_ID: &str = "azro-opt-checker";
/// The version of the checker.
pub const CHECKER_VERSION: &str = "1.0.0";

/// The members of the context, in the order of section 2.2.
pub const CONTEXT_MEMBERS: [&str; 6] = [
    "target_triple",
    "data_layout",
    "cpu_assumptions",
    "runtime_abi_version",
    "object_model_version",
    "mmtk",
];

/// The members of `context.mmtk`.
pub const MMTK_MEMBERS: [&str; 3] = ["version", "plan", "binding_contract_version"];

/// The four kinds of complementary evidence (CT-06).
pub const COMPLEMENTARY_KINDS: [&str; 4] = ["differential", "property", "fuzz", "gc-stress"];

/// The invariants every contract preserves (CT-04).
pub const INVARIANTS: [&str; 10] = ["V1", "V2", "V3", "V4", "V5", "V6", "V7", "V8", "V9", "V10"];

/// The members of `limits` (CT-07). Their names are a proposal: open point
/// 8 of section 11 of the specification.
pub const LIMIT_NAMES: [&str; 9] = [
    "pass_cpu_ms",
    "checker_cpu_ms",
    "pass_memory_bytes",
    "checker_memory_bytes",
    "pass_recursion_depth",
    "checker_recursion_depth",
    "parallel_tasks",
    "evidence_bytes",
    "artifacts_bytes",
];

/// The checks every contract declares.
pub const BASE_CHECKS: [&str; 6] = [
    "integrity",
    "structure",
    "vocabulary",
    "location",
    "condition",
    "semantic",
];

/// How the checker establishes semantic preservation (CT-08).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Strategy {
    /// The pass returns a witness and the checker validates it (POST-05b).
    Certificate,
    /// The checker establishes the preservation itself (POST-05a).
    TranslationValidation,
}

impl Strategy {
    /// The name in the contract and in the claims.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Certificate => "certificate",
            Self::TranslationValidation => "translation-validation",
        }
    }

    /// The strategy of its name.
    #[must_use]
    pub fn parse(name: &str) -> Option<Self> {
        match name {
            "certificate" => Some(Self::Certificate),
            "translation-validation" => Some(Self::TranslationValidation),
            _ => None,
        }
    }
}

/// A condition of a contract: a boolean expression over the six atomic
/// predicates of section 4.4 (CT-03).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Condition {
    /// Conjunction.
    And(Vec<Condition>),
    /// Disjunction.
    Or(Vec<Condition>),
    /// Negation.
    Not(Box<Condition>),
    /// One atomic predicate with its arguments.
    Atom { name: String, args: Vec<String> },
}

const PREDICATES: [&str; 6] = [
    "family_present",
    "type_present",
    "slot_declared",
    "has_err_block",
    "count",
    "count_relation",
];

fn condition_from_json(value: &Json) -> Result<Condition, String> {
    let Some(members) = value.as_object() else {
        return Err("a condition is not an object".to_owned());
    };
    let mut names = members
        .iter()
        .map(|(name, _)| name.as_str())
        .collect::<Vec<_>>();
    names.sort_unstable();
    match names.as_slice() {
        ["and"] | ["or"] => {
            let items = value
                .get(names[0])
                .and_then(Json::as_array)
                .ok_or("`and` and `or` take a list")?;
            let conditions = items
                .iter()
                .map(condition_from_json)
                .collect::<Result<Vec<_>, _>>()?;
            Ok(if names[0] == "and" {
                Condition::And(conditions)
            } else {
                Condition::Or(conditions)
            })
        }
        ["not"] => {
            let inner = value.get("not").ok_or("`not` takes one condition")?;
            Ok(Condition::Not(Box::new(condition_from_json(inner)?)))
        }
        ["args", "name"] => {
            let name = value
                .get("name")
                .and_then(Json::as_str)
                .ok_or("the name of a predicate is not a string")?;
            if !PREDICATES.contains(&name) {
                return Err(format!("`{name}` is not one of the six atomic predicates"));
            }
            let mut args = Vec::new();
            for arg in value
                .get("args")
                .and_then(Json::as_array)
                .ok_or("`args` is not a list")?
            {
                match arg {
                    Json::Str(text) => args.push(text.clone()),
                    Json::Int(integer) => args.push(integer.to_string()),
                    _ => {
                        return Err(
                            "an argument of a predicate is not a string or an integer".to_owned()
                        );
                    }
                }
            }
            let expected = match name {
                "family_present" | "type_present" | "slot_declared" | "has_err_block" => 1,
                "count_relation" => 2,
                "count" => 3,
                _ => unreachable!("the name is one of the six predicates"),
            };
            if args.len() != expected {
                return Err(format!(
                    "`{name}` takes {expected} argument(s), not {}",
                    args.len()
                ));
            }
            match name {
                "family_present" if !FAMILIES.contains(&args[0].as_str()) => {
                    return Err(format!("`{}` is not an instruction family", args[0]));
                }
                "type_present" if !TYPES.contains(&args[0].as_str()) => {
                    return Err(format!("`{}` is not a type", args[0]));
                }
                "count_relation" | "count" if !FAMILIES.contains(&args[0].as_str()) => {
                    return Err(format!("`{}` is not an instruction family", args[0]));
                }
                "count_relation" | "count"
                    if !matches!(args[1].as_str(), "<" | "<=" | "=" | ">=" | ">") =>
                {
                    return Err(format!("`{}` is not a comparison operator", args[1]));
                }
                "count" if args[2].parse::<u64>().is_err() => {
                    return Err(format!("`{}` is not a non-negative integer", args[2]));
                }
                _ => {}
            }
            Ok(Condition::Atom {
                name: name.to_owned(),
                args,
            })
        }
        _ => Err(format!(
            "a condition is `{{\"and\": [...]}}`, `{{\"or\": [...]}}`, `{{\"not\": ...}}` or `{{\"name\": ..., \"args\": [...]}}`, not `{}`",
            names.join(", ")
        )),
    }
}

impl Condition {
    /// Evaluates the condition on the input and, for a postcondition, on
    /// the candidate and the pair.
    pub fn evaluate(&self, input: &Module, candidate: Option<&Module>) -> Result<bool, String> {
        let module = candidate.unwrap_or(input);
        match self {
            Self::And(conditions) => {
                for condition in conditions {
                    if !condition.evaluate(input, candidate)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            Self::Or(conditions) => {
                for condition in conditions {
                    if condition.evaluate(input, candidate)? {
                        return Ok(true);
                    }
                }
                Ok(false)
            }
            Self::Not(condition) => Ok(!condition.evaluate(input, candidate)?),
            Self::Atom { name, args } => match (name.as_str(), args.as_slice()) {
                ("family_present", [family]) => vocabulary::family_present(module, family),
                ("type_present", [ty]) => vocabulary::type_present(module, ty),
                ("slot_declared", [slot]) => Ok(vocabulary::slot_declared(module, slot)),
                ("has_err_block", [function]) => vocabulary::has_err_block(module, function),
                ("count", [family, operator, constant]) => {
                    let constant = constant
                        .parse::<u64>()
                        .map_err(|_| format!("`{constant}` is not a non-negative integer"))?;
                    vocabulary::count(module, family, operator, constant)
                }
                ("count_relation", [family, operator]) => {
                    vocabulary::count_relation(candidate.unwrap_or(input), input, family, operator)
                }
                _ => Err(format!("`{name}` is not an atomic predicate")),
            },
        }
    }
}

/// The limits of a contract (CT-07): each above zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// Wall-clock time the pass may take, in milliseconds.
    pub pass_cpu_ms: i64,
    /// Time the checker may take, in milliseconds.
    pub checker_cpu_ms: i64,
    /// Memory the pass may use, in bytes.
    pub pass_memory_bytes: i64,
    /// Memory the checker may use, in bytes.
    pub checker_memory_bytes: i64,
    /// Recursion depth of the pass.
    pub pass_recursion_depth: i64,
    /// Recursion depth of the checker, applied to the nesting of the claims.
    pub checker_recursion_depth: i64,
    /// Parallel tasks; this version runs one.
    pub parallel_tasks: i64,
    /// Size of `evidence.json`, in bytes.
    pub evidence_bytes: i64,
    /// Size of the artifacts of the run directory, in bytes.
    pub artifacts_bytes: i64,
}

impl Limits {
    /// The names of the limits.
    pub fn names() -> impl Iterator<Item = &'static str> {
        LIMIT_NAMES.iter().copied()
    }

    /// The value of the limit `name`.
    #[must_use]
    pub fn get(&self, name: &str) -> Option<i64> {
        Some(match name {
            "pass_cpu_ms" => self.pass_cpu_ms,
            "checker_cpu_ms" => self.checker_cpu_ms,
            "pass_memory_bytes" => self.pass_memory_bytes,
            "checker_memory_bytes" => self.checker_memory_bytes,
            "pass_recursion_depth" => self.pass_recursion_depth,
            "checker_recursion_depth" => self.checker_recursion_depth,
            "parallel_tasks" => self.parallel_tasks,
            "evidence_bytes" => self.evidence_bytes,
            "artifacts_bytes" => self.artifacts_bytes,
            _ => return None,
        })
    }

    fn from_json(value: &Json) -> Result<Self, String> {
        let value_of = |name: &str| -> Result<i64, String> {
            match value.get(name).and_then(Json::as_int) {
                Some(number) if number > 0 => Ok(number),
                _ => Err(format!("the limit `{name}` is absent or not above zero")),
            }
        };
        Ok(Self {
            pass_cpu_ms: value_of("pass_cpu_ms")?,
            checker_cpu_ms: value_of("checker_cpu_ms")?,
            pass_memory_bytes: value_of("pass_memory_bytes")?,
            checker_memory_bytes: value_of("checker_memory_bytes")?,
            pass_recursion_depth: value_of("pass_recursion_depth")?,
            checker_recursion_depth: value_of("checker_recursion_depth")?,
            parallel_tasks: value_of("parallel_tasks")?,
            evidence_bytes: value_of("evidence_bytes")?,
            artifacts_bytes: value_of("artifacts_bytes")?,
        })
    }

    /// The limits as a JSON object.
    #[must_use]
    pub fn to_json(&self) -> Json {
        Json::object(
            LIMIT_NAMES
                .iter()
                .map(|name| (*name, Json::Int(self.get(name).unwrap_or(0))))
                .collect(),
        )
    }
}

/// One entry of `complementary` (CT-06).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Complementary {
    /// `differential`, `property`, `fuzz` or `gc-stress`.
    pub name: String,
    /// Whether the suite applies to the pass.
    pub applies: bool,
    /// The kinds of run in which it executes.
    pub run_kinds: Vec<RunKind>,
    /// Why the suite does not apply, when it does not.
    pub reason: String,
}

/// A loaded and validated contract.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Contract {
    id: String,
    version: String,
    ir_schema_version: String,
    semantics_version: String,
    canonical_form_version: String,
    supported_families: Vec<String>,
    supported_types: Vec<String>,
    preconditions: Vec<Condition>,
    postconditions: Vec<Condition>,
    ir_stage: String,
    context_members: Vec<String>,
    strategy: Strategy,
    determinism_probe: [bool; 2],
    complementary: Vec<Complementary>,
    limits: Limits,
    failure_artifacts: Vec<String>,
    digest: String,
}

/// A refusal of a contract.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ContractError {
    /// The file is not a JSON object.
    Invalid(String),
    /// A member is absent; the string names it.
    MissingMember(String),
    /// A member is present and invalid; the string names it.
    InvalidMember(String),
}

impl std::fmt::Display for ContractError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Invalid(message) => write!(f, "invalid contract: {message}"),
            Self::MissingMember(name) => {
                write!(f, "invalid contract: the member `{name}` is absent")
            }
            Self::InvalidMember(name) => {
                write!(f, "invalid contract: the member `{name}` is invalid")
            }
        }
    }
}

impl std::error::Error for ContractError {}

fn member<'a>(json: &'a Json, name: &str) -> Result<&'a Json, ContractError> {
    json.get(name)
        .ok_or_else(|| ContractError::MissingMember(name.to_owned()))
}

fn text_member(json: &Json, name: &str) -> Result<String, ContractError> {
    match json.get(name).and_then(Json::as_str) {
        Some(text) if !text.is_empty() => Ok(text.to_owned()),
        _ => Err(ContractError::InvalidMember(name.to_owned())),
    }
}

fn list_member<'a>(json: &'a Json, name: &str) -> Result<&'a [Json], ContractError> {
    json.get(name)
        .and_then(Json::as_array)
        .ok_or_else(|| ContractError::InvalidMember(name.to_owned()))
}

fn known_names(json: &Json, name: &str, known: &[&str]) -> Result<Vec<String>, ContractError> {
    let mut names = Vec::new();
    for item in list_member(json, name)? {
        let text = item
            .as_str()
            .ok_or_else(|| ContractError::InvalidMember(name.to_owned()))?;
        if !known.contains(&text) || names.iter().any(|other: &String| other == text) {
            return Err(ContractError::InvalidMember(name.to_owned()));
        }
        names.push(text.to_owned());
    }
    Ok(names)
}

impl Contract {
    /// Loads a contract from the bytes of its file.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, ContractError> {
        let text = std::str::from_utf8(bytes)
            .map_err(|_| ContractError::Invalid("the file is not UTF-8".to_owned()))?;
        let json = json::parse(text)
            .map_err(|error| ContractError::Invalid(format!("the file is not JSON: {error}")))?;
        let Some(object) = json.as_object() else {
            return Err(ContractError::Invalid(
                "the contract is not an object".to_owned(),
            ));
        };
        const KNOWN: [&str; 18] = [
            "id",
            "version",
            "ir_schema_version",
            "semantics_version",
            "canonical_form_version",
            "supported_subset",
            "preconditions",
            "postconditions",
            "preserved_invariants",
            "ir_stage",
            "analyses",
            "required_facts",
            "context",
            "checker",
            "complementary",
            "limits",
            "failure_artifacts",
            "performance",
        ];
        if let Some((unknown, _)) = object
            .iter()
            .find(|(name, _)| !KNOWN.contains(&name.as_str()))
        {
            return Err(ContractError::Invalid(format!(
                "the member `{unknown}` is unknown"
            )));
        }
        if json
            .get("performance")
            .is_some_and(|value| !value.is_null())
        {
            return Err(ContractError::InvalidMember(
                "performance: this version has no benchmark tooling".to_owned(),
            ));
        }

        let id = text_member(&json, "id")?;
        let version = text_member(&json, "version")?;
        let ir_schema_version = text_member(&json, "ir_schema_version")?;
        let semantics_version = text_member(&json, "semantics_version")?;
        let canonical_form_version = text_member(&json, "canonical_form_version")?;
        let subset = member(&json, "supported_subset")?;
        if subset.as_object().map(<[_]>::len) != Some(2) {
            return Err(ContractError::InvalidMember("supported_subset".to_owned()));
        }
        let supported_families = known_names(subset, "families", &FAMILIES)?;
        let supported_types = known_names(subset, "types", &TYPES)?;
        let conditions = |name: &str| -> Result<Vec<Condition>, ContractError> {
            list_member(&json, name)?
                .iter()
                .map(|value| {
                    condition_from_json(value)
                        .map_err(|_| ContractError::InvalidMember(name.to_owned()))
                })
                .collect()
        };
        let preconditions = conditions("preconditions")?;
        let postconditions = conditions("postconditions")?;
        let invariants = known_names(&json, "preserved_invariants", &INVARIANTS)?;
        if INVARIANTS
            .iter()
            .any(|invariant| !invariants.iter().any(|kept| kept == invariant))
        {
            return Err(ContractError::InvalidMember(
                "preserved_invariants: V1 to V10 must all be present".to_owned(),
            ));
        }
        let ir_stage = text_member(&json, "ir_stage")?;
        for name in ["analyses", "failure_artifacts"] {
            if list_member(&json, name)?
                .iter()
                .any(|item| item.as_str().is_none())
            {
                return Err(ContractError::InvalidMember(name.to_owned()));
            }
        }
        for fact in list_member(&json, "required_facts")? {
            let provenance = fact
                .get("analysis")
                .or_else(|| fact.get("context"))
                .is_some();
            if !provenance || fact.get("name").and_then(Json::as_str).is_none() {
                return Err(ContractError::InvalidMember("required_facts".to_owned()));
            }
        }
        let mut context_members = known_names(&json, "context", &CONTEXT_MEMBERS)?;
        context_members.sort();
        let checker = member(&json, "checker")?;
        let strategy = Strategy::parse(
            checker
                .get("strategy")
                .and_then(Json::as_str)
                .ok_or_else(|| ContractError::InvalidMember("checker.strategy".to_owned()))?,
        )
        .ok_or_else(|| ContractError::InvalidMember("checker.strategy".to_owned()))?;
        let probe = checker
            .get("determinism_probe")
            .ok_or_else(|| ContractError::InvalidMember("checker.determinism_probe".to_owned()))?;
        let determinism_probe = [
            probe
                .get("compile")
                .and_then(Json::as_bool)
                .ok_or_else(|| {
                    ContractError::InvalidMember("checker.determinism_probe.compile".to_owned())
                })?,
            probe
                .get("validation")
                .and_then(Json::as_bool)
                .ok_or_else(|| {
                    ContractError::InvalidMember("checker.determinism_probe.validation".to_owned())
                })?,
        ];
        let mut complementary = Vec::new();
        for entry in list_member(&json, "complementary")? {
            let name = entry
                .get("name")
                .and_then(Json::as_str)
                .ok_or_else(|| ContractError::InvalidMember("complementary".to_owned()))?;
            let applies = entry
                .get("applies")
                .and_then(Json::as_bool)
                .ok_or_else(|| ContractError::InvalidMember("complementary".to_owned()))?;
            let run_kinds = entry
                .get("run_kinds")
                .and_then(Json::as_array)
                .ok_or_else(|| ContractError::InvalidMember("complementary".to_owned()))?
                .iter()
                .map(|kind| match kind.as_str() {
                    Some("compile") => Ok(RunKind::Compile),
                    Some("validation") => Ok(RunKind::Validation),
                    _ => Err(ContractError::InvalidMember("complementary".to_owned())),
                })
                .collect::<Result<Vec<_>, _>>()?;
            let reason = entry
                .get("reason")
                .and_then(Json::as_str)
                .unwrap_or_default()
                .to_owned();
            if (!applies || run_kinds.is_empty()) && reason.is_empty() {
                return Err(ContractError::InvalidMember(
                    "complementary: an entry that does not apply carries a reason".to_owned(),
                ));
            }
            complementary.push(Complementary {
                name: name.to_owned(),
                applies,
                run_kinds,
                reason,
            });
        }
        if complementary.len() != COMPLEMENTARY_KINDS.len()
            || COMPLEMENTARY_KINDS
                .iter()
                .any(|kind| !complementary.iter().any(|entry| entry.name == *kind))
        {
            return Err(ContractError::InvalidMember(
                "complementary: the four entries `differential`, `property`, `fuzz` and `gc-stress` are required".to_owned(),
            ));
        }
        let limits =
            Limits::from_json(member(&json, "limits")?).map_err(ContractError::InvalidMember)?;
        let failure_artifacts = list_member(&json, "failure_artifacts")?
            .iter()
            .filter_map(Json::as_str)
            .map(str::to_owned)
            .collect();
        Ok(Self {
            id,
            version,
            ir_schema_version,
            semantics_version,
            canonical_form_version,
            supported_families,
            supported_types,
            preconditions,
            postconditions,
            ir_stage,
            context_members,
            strategy,
            determinism_probe,
            complementary,
            limits,
            failure_artifacts,
            digest: sha256_hex(bytes),
        })
    }

    /// The id of the pass.
    #[must_use]
    pub fn id(&self) -> &str {
        &self.id
    }

    /// The version of the pass.
    #[must_use]
    pub fn version(&self) -> &str {
        &self.version
    }

    /// The name of the run directory: `<id>@<version>`.
    #[must_use]
    pub fn pass_directory(&self) -> String {
        format!("{}@{}", self.id, self.version)
    }

    /// The IR schema version the pass is written for.
    #[must_use]
    pub fn ir_schema_version(&self) -> &str {
        &self.ir_schema_version
    }

    /// The semantics version the pass is written for.
    #[must_use]
    pub fn semantics_version(&self) -> &str {
        &self.semantics_version
    }

    /// The canonical form version the pass is written for.
    #[must_use]
    pub fn canonical_form_version(&self) -> &str {
        &self.canonical_form_version
    }

    /// The families the pass accepts.
    #[must_use]
    pub fn supported_families(&self) -> &[String] {
        &self.supported_families
    }

    /// The types the pass accepts.
    #[must_use]
    pub fn supported_types(&self) -> &[String] {
        &self.supported_types
    }

    /// The preconditions of the pass.
    #[must_use]
    pub fn preconditions(&self) -> &[Condition] {
        &self.preconditions
    }

    /// The postconditions of the pass.
    #[must_use]
    pub fn postconditions(&self) -> &[Condition] {
        &self.postconditions
    }

    /// The strategy of the checker.
    #[must_use]
    pub fn strategy(&self) -> Strategy {
        self.strategy
    }

    /// Whether the determinism probe runs in this kind of run.
    #[must_use]
    pub fn determinism_probe(&self, run_kind: RunKind) -> bool {
        self.determinism_probe[usize::from(run_kind == RunKind::Validation)]
    }

    /// The entries of `complementary`.
    #[must_use]
    pub fn complementary(&self) -> &[Complementary] {
        &self.complementary
    }

    /// The limits.
    #[must_use]
    pub fn limits(&self) -> Limits {
        self.limits
    }

    /// The artifacts the pass leaves when it fails.
    #[must_use]
    pub fn failure_artifacts(&self) -> &[String] {
        &self.failure_artifacts
    }

    /// The digest of the contract file as loaded (CT-09).
    #[must_use]
    pub fn digest(&self) -> &str {
        &self.digest
    }

    /// The checks the contract declares for a kind of run (EV-06).
    #[must_use]
    pub fn declared_checks(&self, run_kind: RunKind) -> Vec<String> {
        let mut checks = BASE_CHECKS
            .iter()
            .map(|id| (*id).to_owned())
            .collect::<Vec<_>>();
        checks.extend(
            self.complementary
                .iter()
                .filter(|entry| entry.applies && entry.run_kinds.contains(&run_kind))
                .map(|entry| format!("complementary-{}", entry.name)),
        );
        if self.determinism_probe(run_kind) {
            checks.push("determinism".to_owned());
        }
        checks
    }
}

/// The context of a run (section 2.2): six members, every value a string
/// except `mmtk`, an object of three strings. Its digest (G-05) is the
/// SHA-256 of the canonical text of the object.
#[derive(Clone, Debug, PartialEq)]
pub struct Context {
    json: Json,
    digest: String,
}

/// A refusal of a context.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ContextError(pub String);

impl std::fmt::Display for ContextError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "incomplete context: {}", self.0)
    }
}

impl std::error::Error for ContextError {}

impl Context {
    /// Builds the context from its five string members and the three
    /// strings of `mmtk`, in the order of [`MMTK_MEMBERS`]. A missing or
    /// empty member is refused (PRE-04).
    pub fn new(
        target_triple: String,
        data_layout: String,
        cpu_assumptions: String,
        runtime_abi_version: String,
        object_model_version: String,
        mmtk: [String; 3],
    ) -> Result<Self, ContextError> {
        let values = [
            ("target_triple", target_triple),
            ("data_layout", data_layout),
            ("cpu_assumptions", cpu_assumptions),
            ("runtime_abi_version", runtime_abi_version),
            ("object_model_version", object_model_version),
        ];
        for (name, value) in &values {
            if value.is_empty() {
                return Err(ContextError(format!("the member `{name}` is empty")));
            }
        }
        for (name, value) in MMTK_MEMBERS.iter().zip(mmtk.iter()) {
            if value.is_empty() {
                return Err(ContextError(format!("the member `mmtk.{name}` is empty")));
            }
        }
        let json = Json::object(vec![
            ("target_triple", Json::string(values[0].1.clone())),
            ("data_layout", Json::string(values[1].1.clone())),
            ("cpu_assumptions", Json::string(values[2].1.clone())),
            ("runtime_abi_version", Json::string(values[3].1.clone())),
            ("object_model_version", Json::string(values[4].1.clone())),
            (
                "mmtk",
                Json::object(
                    MMTK_MEMBERS
                        .iter()
                        .zip(mmtk.iter())
                        .map(|(name, value)| (*name, Json::string(value.clone())))
                        .collect(),
                ),
            ),
        ]);
        let text = json
            .canonical_object_text()
            .map_err(|error| ContextError(error.message))?;
        Ok(Self {
            digest: sha256_hex(text.as_bytes()),
            json,
        })
    }

    /// The context as a JSON object.
    #[must_use]
    pub fn to_json(&self) -> Json {
        self.json.clone()
    }

    /// The digest of the context (G-05).
    #[must_use]
    pub fn digest(&self) -> &str {
        &self.digest
    }

    /// The value of the member `name`.
    #[must_use]
    pub fn get(&self, name: &str) -> Option<&Json> {
        self.json.get(name)
    }
}

/// Whether `digest` is a lowercase hexadecimal SHA-256.
#[must_use]
pub fn is_digest(digest: &str) -> bool {
    is_hex(digest, 64)
}
