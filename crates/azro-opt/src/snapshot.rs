//! The snapshot (`docs/architecture/VERIFIED_OPTIMIZATION_LAYER_SPEC.md`,
//! section 3): one module at one moment, with the canonical form the printer
//! of `azro-ir` produces and the SHA-256 digest of that form.
//!
//! A snapshot is immutable: it gives access to its module only through a
//! shared reference. It has two public constructors. [`Snapshot::from_frontend`]
//! is the entry of the frontend; it runs the structural verifier and refuses
//! a module the verifier rejects (PRE-01). [`Snapshot::from_candidate`] is the
//! only way a candidate becomes an accepted snapshot, and it requires the
//! acceptance token of the checker (G-06): a value whose only constructor is
//! private to this crate and that only the checker issues, after a verdict
//! PASS, bound to the digest of the candidate it accepted.

use azro_ir::Module;
use azro_ir::printer::print_module;
use azro_ir::verify::verify_module;

use crate::json::Json;
use crate::sha256::sha256_hex;

/// The identity of the Typed IR schema of slice 0. A proposed value: no
/// document of the repository fixes it (open point 2 of section 11 of the
/// specification).
pub const IR_SCHEMA_VERSION: &str = "azro-tir-slice0/1";
/// The identity of the language semantics of slice 0. A proposed value.
pub const SEMANTICS_VERSION: &str = "azro-semantics-slice0/1";
/// The identity of the byte layout of the canonical printer.
pub const CANONICAL_FORM_VERSION: &str = "azro-ir-printer/1";
/// The digest algorithm of every snapshot record.
pub const DIGEST_ALGORITHM: &str = "sha-256";

/// An immutable module with its canonical form and its digest.
#[derive(Clone, Debug)]
pub struct Snapshot {
    module: Module,
    canonical: String,
    digest: String,
}

/// The acceptance token of G-06: the proof that the checker accepted the
/// candidate of one digest. Only the checker issues it, only on PASS.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Acceptance {
    candidate_digest: String,
}

impl Acceptance {
    pub(crate) fn issue(candidate_digest: String) -> Self {
        Self { candidate_digest }
    }

    /// The digest of the accepted candidate.
    #[must_use]
    pub fn candidate_digest(&self) -> &str {
        &self.candidate_digest
    }
}

impl Snapshot {
    /// The entry of the frontend: a module the structural verifier accepts.
    pub fn from_frontend(module: Module) -> Result<Self, azro_ir::verify::VerifierError> {
        verify_module(&module)?;
        Ok(Self::of(module))
    }

    /// Installs a candidate as the accepted snapshot. The gate calls this
    /// only after it compared the digest of the candidate with the digest
    /// of the acceptance; the function returns no error because the gate
    /// fails closed (G-06).
    #[must_use]
    pub fn from_candidate(module: Module, acceptance: &Acceptance) -> Self {
        let snapshot = Self::of(module);
        debug_assert_eq!(
            snapshot.digest, acceptance.candidate_digest,
            "the gate installs a candidate only behind an acceptance of its digest"
        );
        snapshot
    }

    /// Builds the snapshot of a module without accepting it: the gate, for
    /// the candidate it hands to the checker.
    pub(crate) fn of(module: Module) -> Self {
        let canonical = print_module(&module);
        let digest = sha256_hex(canonical.as_bytes());
        Self {
            module,
            canonical,
            digest,
        }
    }

    /// The module.
    #[must_use]
    pub fn module(&self) -> &Module {
        &self.module
    }

    /// The module, by value; the gate hands it to the accepted snapshot.
    pub(crate) fn into_module(self) -> Module {
        self.module
    }

    /// The canonical form.
    #[must_use]
    pub fn canonical_form(&self) -> &str {
        &self.canonical
    }

    /// The digest of the canonical form, lowercase hexadecimal.
    #[must_use]
    pub fn digest(&self) -> &str {
        &self.digest
    }

    /// The snapshot record: exactly the five members of section 3.3.
    #[must_use]
    pub fn record(&self) -> Json {
        Json::object(vec![
            ("ir_schema_version", Json::string(IR_SCHEMA_VERSION)),
            ("semantics_version", Json::string(SEMANTICS_VERSION)),
            (
                "canonical_form_version",
                Json::string(CANONICAL_FORM_VERSION),
            ),
            ("digest_algorithm", Json::string(DIGEST_ALGORITHM)),
            ("canonical_digest", Json::string(&self.digest)),
        ])
    }
}

/// Whether `record` is a snapshot record of the versions of this build and
/// of the digest algorithm of this build (SN-09).
#[must_use]
pub fn is_current_snapshot_record(record: &Json) -> bool {
    record.get("ir_schema_version").and_then(Json::as_str) == Some(IR_SCHEMA_VERSION)
        && record.get("semantics_version").and_then(Json::as_str) == Some(SEMANTICS_VERSION)
        && record.get("canonical_form_version").and_then(Json::as_str)
            == Some(CANONICAL_FORM_VERSION)
        && record.get("digest_algorithm").and_then(Json::as_str) == Some(DIGEST_ALGORITHM)
        && record
            .get("canonical_digest")
            .and_then(Json::as_str)
            .is_some_and(|digest| crate::sha256::is_hex(digest, 64))
}

#[cfg(test)]
mod tests {
    use azro_ir::verify::verify_module;

    use super::{Acceptance, Snapshot, is_current_snapshot_record};
    use crate::test_support;

    #[test]
    fn the_digest_is_that_of_the_canonical_form() {
        let module = test_support::sum_module();
        let snapshot = Snapshot::from_frontend(module).expect("a valid module");
        assert_eq!(
            snapshot.digest(),
            crate::sha256::sha256_hex(azro_ir::printer::print_module(snapshot.module()).as_bytes())
        );
        assert_eq!(
            snapshot.canonical_form(),
            azro_ir::printer::print_module(snapshot.module())
        );
        let record = snapshot.record();
        assert_eq!(record.as_object().map(<[_]>::len), Some(5));
        assert!(is_current_snapshot_record(&record));
        // The same module gives the same digest twice.
        assert_eq!(
            Snapshot::from_frontend(snapshot.module().clone())
                .unwrap()
                .digest(),
            snapshot.digest()
        );
    }

    #[test]
    fn a_changed_location_changes_the_digest() {
        let base = Snapshot::from_frontend(test_support::sum_module()).unwrap();
        let mut moved = test_support::sum_module();
        moved.functions[0].blocks[0].instrs[2].loc = azro_ir::SourceLoc::new(9, 9);
        assert_eq!(moved.functions[0].blocks[0].instrs[2].loc.line, 9);
        let other = Snapshot::from_frontend(moved).unwrap();
        assert_ne!(base.digest(), other.digest());
    }

    #[test]
    fn the_frontend_entry_refuses_what_the_verifier_refuses() {
        let mut module = test_support::sum_module();
        // V1: an operand nobody defined.
        module.functions[0].blocks[0].instrs[1].op = azro_ir::Op::ConstInt(4);
        let function = &mut module.functions[0].blocks[0].instrs[2];
        if let azro_ir::Op::Binary { rhs, .. } = &mut function.op {
            *rhs = test_support::value("nobody");
        }
        assert!(verify_module(&module).is_err());
        let error = Snapshot::from_frontend(module).expect_err("V1");
        assert_eq!(error.id, "V1");
        let _ = Acceptance::issue("digest".to_owned());
    }

    #[test]
    fn the_candidate_entry_keeps_the_module() {
        let module = test_support::sum_module();
        let expected = Snapshot::of(module.clone());
        let snapshot =
            Snapshot::from_candidate(module, &Acceptance::issue(expected.digest().to_owned()));
        assert_eq!(snapshot.digest(), expected.digest());
    }
}
