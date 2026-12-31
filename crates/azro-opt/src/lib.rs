//! The Verified Optimization Layer (VOL) of the Azro compiler
//! (`docs/architecture/VERIFIED_OPTIMIZATION_LAYER_SPEC.md`, card AZ-0061).
//!
//! The layer turns one optimization into a transaction on the Typed IR:
//!
//! * [`snapshot`] holds the accepted module, its canonical form and the
//!   SHA-256 digest of that form; a candidate becomes the accepted module
//!   only behind the acceptance token of the checker.
//! * [`contract`] is the contract of a pass (the versioned statement of
//!   what it supports, requires and preserves) and the context of the
//!   compilation.
//! * [`passes`] are the transactions; the first is [`passes::ConstFold`].
//! * [`gate`] runs a pass on the accepted module, hands the candidate and
//!   the claims of the pass to [`checker`], writes the [`evidence`] record
//!   and applies the verdict: PASS installs the candidate, FAIL or
//!   INCONCLUSIVE keeps the last verified module.
//!
//! The passes depend on the crates that hold their transformations
//! (`azro-egraph`, `azro-loopnest`). The SHA-256, the JSON parser and
//! writer, the validator of the records and the replays of the checker are
//! written here (section 6.5 of the specification) and read `azro-ir` alone,
//! with one exception: the replay of the loop-nest certificate
//! ([`passes::loop_nest`]) is written here too but recomputes the nest, its
//! dependences and the rewriting with `recognize`, `analyze`, `interchange`
//! and `emit` of `azro-loopnest`, the pure functions the pass calls as well.
//! It is not a second implementation of them; whether that shared base is
//! trusted is a decision of the owner (D-13, card AZ-0117), not taken here.

pub mod checker;
pub mod contract;
pub mod evidence;
pub mod gate;
pub mod json;
mod loop_nest_replay;
pub mod passes;
pub mod sha256;
pub mod snapshot;
pub mod vocabulary;

#[cfg(test)]
pub(crate) mod test_support {
    use azro_ir::{
        Block, FnName, Instruction, Label, Module, Op, SourceLoc, Terminator, Type, ValueId,
    };

    /// The target of the tests of the crate: the triple with its data
    /// layout, one fixture.
    pub(crate) mod target;

    pub fn value(name: &str) -> ValueId {
        ValueId::new(name.to_owned())
    }

    pub fn loc() -> SourceLoc {
        SourceLoc::new(1, 1)
    }

    pub fn instruction(result: Option<&str>, ty: Option<Type>, op: Op) -> Instruction {
        Instruction {
            result: result.map(value),
            ty,
            op,
            loc: loc(),
        }
    }

    /// A valid module: `fn @f() -> int { %1 = const.int 1; %2 = const.int
    /// 2; %3 = iadd %1, %2 -> int; ret %3 }`.
    pub fn sum_module() -> Module {
        let entry = Block {
            label: Label::new("entry".to_owned()),
            params: Vec::new(),
            instrs: vec![
                instruction(Some("1"), None, Op::ConstInt(1)),
                instruction(Some("2"), None, Op::ConstInt(2)),
                instruction(
                    Some("3"),
                    Some(Type::Int),
                    Op::Binary {
                        op: azro_ir::BinaryOp::IAdd,
                        lhs: value("1"),
                        rhs: value("2"),
                    },
                ),
            ],
            term: Terminator::Ret {
                value: Some(value("3")),
                loc: loc(),
            },
        };
        let function = azro_ir::Function {
            name: FnName::new("f".to_owned()),
            params: Vec::new(),
            result: Type::Int,
            loc: Some(loc()),
            slots: Vec::new(),
            blocks: vec![entry],
        };
        Module {
            classes: Vec::new(),
            name: "sum".to_owned(),
            slots: Vec::new(),
            functions: vec![function],
        }
    }

    /// The sources of the crate as they are compiled: every `.rs` file under
    /// `src/` and `tests/`, read here once.
    const SOURCES: [(&str, &str); 17] = [
        ("src/checker.rs", include_str!("checker.rs")),
        ("src/contract.rs", include_str!("contract.rs")),
        ("src/evidence.rs", include_str!("evidence.rs")),
        ("src/gate.rs", include_str!("gate.rs")),
        ("src/json.rs", include_str!("json.rs")),
        ("src/lib.rs", include_str!("lib.rs")),
        (
            "src/loop_nest_replay.rs",
            include_str!("loop_nest_replay.rs"),
        ),
        (
            "src/passes/const_fold.rs",
            include_str!("passes/const_fold.rs"),
        ),
        ("src/passes/egraph.rs", include_str!("passes/egraph.rs")),
        (
            "src/passes/loop_nest.rs",
            include_str!("passes/loop_nest.rs"),
        ),
        ("src/passes/mod.rs", include_str!("passes/mod.rs")),
        ("src/sha256.rs", include_str!("sha256.rs")),
        ("src/snapshot.rs", include_str!("snapshot.rs")),
        (
            "src/test_support/target.rs",
            include_str!("test_support/target.rs"),
        ),
        ("src/vocabulary.rs", include_str!("vocabulary.rs")),
        (
            "tests/egraph_pass.rs",
            include_str!("../tests/egraph_pass.rs"),
        ),
        (
            "tests/loop_nest_pass.rs",
            include_str!("../tests/loop_nest_pass.rs"),
        ),
    ];

    /// The triple and its data layout are written once in the sources of the
    /// crate, in the fixture: no test holds them outside it.
    #[test]
    fn the_target_is_one_fixture() {
        let mut holders = Vec::new();
        for (name, source) in SOURCES {
            for (member, value) in [
                ("triple", target::TARGET.triple),
                ("data_layout", target::TARGET.data_layout),
            ] {
                let times = source.matches(value).count();
                if times != 0 {
                    holders.push((name, member, times));
                }
            }
        }
        assert_eq!(
            holders,
            vec![
                ("src/test_support/target.rs", "triple", 1),
                ("src/test_support/target.rs", "data_layout", 1),
            ]
        );
    }

    /// The sources read above are every `.rs` file of `src/` and of
    /// `tests/`: a file added to the crate is refused until it is read.
    #[test]
    fn every_source_is_read() {
        let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"));
        let mut on_disk = Vec::new();
        for dir in ["src", "tests"] {
            sources_under(root, &root.join(dir), &mut on_disk);
        }
        on_disk.sort();
        let mut read: Vec<std::path::PathBuf> = SOURCES
            .iter()
            .map(|(name, _)| std::path::Path::new(name).to_path_buf())
            .collect();
        read.sort();
        assert_eq!(on_disk, read);
    }

    /// The `.rs` files under `dir`, by their path relative to `root`.
    fn sources_under(
        root: &std::path::Path,
        dir: &std::path::Path,
        found: &mut Vec<std::path::PathBuf>,
    ) {
        for entry in std::fs::read_dir(dir).expect("a directory of the sources of the crate") {
            let path = entry
                .expect("an entry of a directory of the sources")
                .path();
            if path.is_dir() {
                sources_under(root, &path, found);
            } else if path.extension().is_some_and(|extension| extension == "rs") {
                found.push(
                    path.strip_prefix(root)
                        .expect("under the crate")
                        .to_path_buf(),
                );
            }
        }
    }
}
