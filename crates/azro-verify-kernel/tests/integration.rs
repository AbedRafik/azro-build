//! The tests of the public interface of the kernel: what a producer of
//! proofs (a tactic, a solver, an AI or a cache) can and cannot do.

use azro_verify_kernel::{
    CacheError, DecodeError, Evidence, Kernel, Limits, Lookup, ProofCache, Prop, Reason, Term,
    Verdict,
};

#[test]
fn a_complete_proof_passes_and_is_tied_to_its_inputs() {
    let kernel = Kernel::new();
    let context = azro_verify_kernel::Context::new();
    let bytes = Kernel::encode(&Term::TrueI);
    let r = kernel.check(&Prop::True, &context, Evidence::Encoded(&bytes));
    assert_eq!(
        (r.verdict, r.reason),
        (Verdict::Pass, Reason::CompleteProof)
    );
    assert!(r.registry.is_empty());
    assert!(r.axioms_used.is_empty());
    let digests = kernel.input_digests(&Prop::True, &context).unwrap();
    assert_eq!(r.inputs, Some(digests));
    assert_eq!(kernel.decode(&bytes), Ok(Term::TrueI));
}

#[test]
fn every_other_outcome_is_fail_or_inconclusive() {
    let kernel = Kernel::new();
    let context = azro_verify_kernel::Context::new();
    let good = Kernel::encode(&Term::TrueI);
    let mut trailing = good.clone();
    trailing.push(0xFF);
    let mut other_version = good.clone();
    other_version[4..6].copy_from_slice(&7u16.to_le_bytes());

    let failures = [
        (Evidence::Missing, &Prop::True, Reason::MissingProof),
        (
            Evidence::Encoded(&good[..5]),
            &Prop::True,
            Reason::TruncatedArtifact,
        ),
        (
            Evidence::Encoded(&trailing),
            &Prop::True,
            Reason::MalformedArtifact,
        ),
        (
            Evidence::Encoded(b"not a proof"),
            &Prop::True,
            Reason::MalformedArtifact,
        ),
        (
            Evidence::Encoded(&good),
            &Prop::False,
            Reason::WrongProposition,
        ),
        (Evidence::Term(&Term::Hole(1)), &Prop::True, Reason::Hole),
        (
            Evidence::Term(&Term::Hyp(0)),
            &Prop::True,
            Reason::IllFormedTerm,
        ),
        (
            Evidence::Term(&Term::Axiom(1)),
            &Prop::True,
            Reason::UnknownAxiom,
        ),
    ];
    for (evidence, goal, reason) in failures {
        let r = kernel.check(goal, &context, evidence);
        assert_eq!((r.verdict, r.reason), (Verdict::Fail, reason));
    }
    let r = kernel.check(&Prop::True, &context, Evidence::Encoded(&other_version));
    assert_eq!(
        (r.verdict, r.reason),
        (Verdict::Inconclusive, Reason::UnsupportedFormatVersion)
    );

    let small = Kernel::with_limits(Limits {
        max_input_bytes: 4,
        ..Limits::default()
    });
    let r = small.check(&Prop::True, &context, Evidence::Encoded(&good));
    assert_eq!(
        (r.verdict, r.reason),
        (Verdict::Inconclusive, Reason::InputSizeLimit)
    );
    assert_eq!(small.decode(&good), Err(DecodeError::TooLarge));
    let no_work = Kernel::with_limits(Limits {
        max_work: 1,
        ..Limits::default()
    });
    let r = no_work.check(&Prop::True, &context, Evidence::Encoded(&good));
    assert_eq!(
        (r.verdict, r.reason),
        (Verdict::Inconclusive, Reason::WorkLimitReached)
    );
}

#[test]
fn the_registry_is_fixed_in_the_code() {
    assert!(Kernel::registry().is_empty());
    let kernel = Kernel::new();
    let r = kernel.check(
        &Prop::True,
        &azro_verify_kernel::Context::new(),
        Evidence::Term(&Term::Axiom(0)),
    );
    assert_eq!((r.verdict, r.reason), (Verdict::Fail, Reason::UnknownAxiom));
}

#[test]
fn the_cache_never_turns_a_forged_entry_into_a_pass() {
    let kernel = Kernel::new();
    let context = azro_verify_kernel::Context::new();
    let bytes = Kernel::encode(&Term::TrueI);
    let mut cache = ProofCache::new(8);
    assert!(cache.insert(&kernel, &Prop::True, &context, &bytes));
    assert!(matches!(
        cache.lookup(&kernel, &Prop::True, &context),
        Lookup::Verified(_)
    ));
    assert_eq!(cache.lookup(&kernel, &Prop::False, &context), Lookup::Miss);

    let key = kernel.input_digests(&Prop::False, &context).unwrap().key;
    let mut forged = b"AZPC".to_vec();
    forged.extend_from_slice(&1u16.to_le_bytes());
    forged.extend_from_slice(&1u32.to_le_bytes());
    forged.extend_from_slice(&key);
    forged.extend_from_slice(&u32::try_from(bytes.len()).unwrap().to_le_bytes());
    forged.extend_from_slice(&bytes);
    let forged = ProofCache::from_bytes(&forged, 8, 1_048_576).unwrap();
    assert!(matches!(
        forged.lookup(&kernel, &Prop::False, &context),
        Lookup::Rejected(_)
    ));

    let truncated = ProofCache::from_bytes(&cache.to_bytes()[..20], 8, 1_048_576);
    assert_eq!(truncated, Err(CacheError::Truncated));
}
