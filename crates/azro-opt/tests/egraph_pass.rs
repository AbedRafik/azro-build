//! The e-graph pass behind the gate of the Verified Optimization Layer: its
//! contract is bound to the rule table of the crate, a refused pass changes
//! no module, a module without an eligible region comes back unchanged, and a
//! limit stops the search without installing anything.

use std::path::PathBuf;

use azro_egraph::Limits as SearchLimits;
use azro_ir::printer::print_module;
use azro_ir::{
    BinaryOp, Block, FnName, Function, Instruction, Label, Module, Op, Param, SourceLoc,
    Terminator, Type, ValueId,
};
use azro_opt::contract::{Context, Contract};
use azro_opt::evidence::{Outcome, RunKind};
use azro_opt::gate::{EnvironmentInput, Gate};
use azro_opt::json::Json;
use azro_opt::passes::{Egraph, Pass};
use azro_opt::snapshot::Snapshot;

/// The digest of the bytes of `contracts/egraph.json` (CT-09).
const CONTRACT_DIGEST: &str = "0c0b235414c47986e9757450b0785b22156aadca9d520968b00b3fb0441bf180";

fn value(name: &str) -> ValueId {
    ValueId::new(name.to_owned())
}

fn loc() -> SourceLoc {
    SourceLoc::new(1, 1)
}

fn instruction(result: Option<&str>, ty: Option<Type>, op: Op) -> Instruction {
    Instruction {
        result: result.map(value),
        ty,
        op,
        loc: loc(),
    }
}

fn module(name: &str, params: Vec<Param>, instrs: Vec<Instruction>, returned: &str) -> Module {
    let entry = Block {
        label: Label::new("entry".to_owned()),
        params: Vec::new(),
        instrs,
        term: Terminator::Ret {
            value: Some(value(returned)),
            loc: loc(),
        },
    };
    let function = Function {
        name: FnName::new("f".to_owned()),
        params,
        result: Type::Int,
        loc: Some(loc()),
        slots: Vec::new(),
        blocks: vec![entry],
    };
    Module {
        classes: Vec::new(),
        name: name.to_owned(),
        slots: Vec::new(),
        functions: vec![function],
    }
}

/// `fn @f(%1: int) -> int { %2 = const.int 0; %3 = iadd %1, %2 -> int; ret %3 }`:
/// one region, which the search rewrites (`a + 0` is `a`).
fn add_zero() -> Module {
    module(
        "add_zero",
        vec![Param {
            name: value("1"),
            ty: Type::Int,
        }],
        vec![
            instruction(Some("2"), None, Op::ConstInt(0)),
            instruction(
                Some("3"),
                Some(Type::Int),
                Op::Binary {
                    op: BinaryOp::IAdd,
                    lhs: value("1"),
                    rhs: value("2"),
                },
            ),
        ],
        "3",
    )
}

/// `fn @f(%1: int, %2: int) -> int { %3 = ishl %1, %2 -> int; ret %3 }`: no
/// instruction lowers, the count of the shift is not a constant.
fn no_region() -> Module {
    module(
        "no_region",
        vec![
            Param {
                name: value("1"),
                ty: Type::Int,
            },
            Param {
                name: value("2"),
                ty: Type::Int,
            },
        ],
        vec![instruction(
            Some("3"),
            Some(Type::Int),
            Op::Binary {
                op: BinaryOp::IShl,
                lhs: value("1"),
                rhs: value("2"),
            },
        )],
        "3",
    )
}

/// `fn @f(%1: int, %2: int) -> int { %3 = const.int 0; %4 = iadd %1, %3 -> int;
/// %5 = ishl %4, %2 -> int; ret %5 }`: a region, then a shift whose count is
/// a value, which ends the region.
fn barrier() -> Module {
    module(
        "barrier",
        vec![
            Param {
                name: value("1"),
                ty: Type::Int,
            },
            Param {
                name: value("2"),
                ty: Type::Int,
            },
        ],
        vec![
            instruction(Some("3"), None, Op::ConstInt(0)),
            instruction(
                Some("4"),
                Some(Type::Int),
                Op::Binary {
                    op: BinaryOp::IAdd,
                    lhs: value("1"),
                    rhs: value("3"),
                },
            ),
            instruction(
                Some("5"),
                Some(Type::Int),
                Op::Binary {
                    op: BinaryOp::IShl,
                    lhs: value("4"),
                    rhs: value("2"),
                },
            ),
        ],
        "5",
    )
}

/// The target of the tests: the fixture of the unit tests of the crate,
/// the triple with its data layout.
#[path = "../src/test_support/target.rs"]
mod target;

fn context() -> Context {
    Context::new(
        target::TARGET.triple.to_owned(),
        target::TARGET.data_layout.to_owned(),
        "none".to_owned(),
        "azro_abi_version_1".to_owned(),
        "azro-object-model/1".to_owned(),
        [
            "not-linked".to_owned(),
            "none".to_owned(),
            "none".to_owned(),
        ],
    )
    .expect("a context")
}

fn environment() -> EnvironmentInput {
    EnvironmentInput {
        commit: "0000000000000000000000000000000000000000".to_owned(),
        os: "linux".to_owned(),
        cpu: "test-cpu".to_owned(),
        ram: "0".to_owned(),
        compiler_version: "0.1.0".to_owned(),
        runtime_version: "azro-runtime/1".to_owned(),
        llvm_patch: "23.1.0".to_owned(),
        inkwell_version: "0.11.0".to_owned(),
        inkwell_features: vec!["llvm23-1".to_owned()],
        flags: Vec::new(),
        exact_command: "cargo test -p azro-opt".to_owned(),
    }
}

fn str_of<'a>(json: &'a Json, name: &str) -> Option<&'a str> {
    json.get(name).and_then(Json::as_str)
}

fn count_of(json: &Json, name: &str) -> Option<i64> {
    json.get(name).and_then(Json::as_int)
}

/// The entries of the first block of the module.
fn entries(claims: &Json) -> &[Json] {
    claims
        .get("witness")
        .and_then(|witness| witness.get("blocks"))
        .and_then(Json::as_array)
        .and_then(<[Json]>::first)
        .and_then(|block| block.get("regions"))
        .and_then(Json::as_array)
        .expect("the entries of the first block")
}

fn first_region(claims: &Json) -> &Json {
    entries(claims).first().expect("one entry")
}

#[test]
fn the_contract_digest_is_stable_and_bound_to_the_rule_table() {
    let pass = Egraph::new();
    let contract = pass.contract();
    assert_eq!(contract.digest(), CONTRACT_DIGEST);
    assert_eq!(
        Contract::from_bytes(pass.contract_bytes())
            .expect("a valid contract")
            .digest(),
        CONTRACT_DIGEST
    );
    assert_eq!(contract.id(), "azro.egraph");
    assert!(
        Egraph::table_is_bound(),
        "the contract names the rule table the crate holds"
    );
    assert_eq!(contract.version(), Egraph::bound_version());
    assert!(contract.version().ends_with(&Egraph::rule_table_digest()));
}

#[test]
fn a_refused_pass_changes_no_module() {
    let pass = Egraph::new();
    let contract = pass.contract();
    let input = add_zero();
    let before = print_module(&input);
    let output = pass.run(&input, &context(), &contract.limits());
    assert_eq!(print_module(&output.candidate), before);
    let witness = output.claims.get("witness").expect("a witness");
    assert_eq!(str_of(witness, "version"), Some("azro-egraph-witness/1"));
    assert_eq!(count_of(witness, "regions_rewritten"), Some(1));
    assert_eq!(count_of(witness, "regions_installed"), Some(0));
    let region = first_region(&output.claims);
    assert_eq!(str_of(region, "status"), Some("rewritten"));
    assert_eq!(region.get("applied").and_then(Json::as_bool), Some(false));
    assert_eq!(str_of(region, "refusal"), Some("no-validation-record"));
    let instances = region
        .get("instances")
        .and_then(Json::as_array)
        .expect("the witness");
    assert!(
        instances
            .iter()
            .any(|instance| str_of(instance, "family") == Some("I08")),
        "a + 0 is the family I08"
    );
    // The claims keep the rules of integrity of the checker.
    assert_eq!(str_of(&output.claims, "strategy"), Some("certificate"));
    assert!(
        !output
            .claims
            .contains_any_string(&["PASS", "FAIL", "INCONCLUSIVE"])
    );
    assert!(output.claims.depth() < 16, "the claims stay flat");
}

#[test]
fn the_gate_refuses_the_pass_and_keeps_the_snapshot() {
    let pass = Egraph::new();
    let input = add_zero();
    let snapshot = Snapshot::from_frontend(input.clone()).expect("a module of the subset");
    let before = print_module(snapshot.module());
    let dir = PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("egraph-pass");
    std::fs::create_dir_all(&dir).expect("the directory of the records");
    let gate = Gate::new(context(), dir, RunKind::Validation, environment());
    let contract = pass.contract();
    let transaction = gate
        .run(&snapshot, &contract, &pass)
        .expect("the gate runs");
    eprintln!(
        "gate: accepted {}, reason {:?}",
        transaction.is_accepted(),
        transaction.reason
    );
    assert!(
        !transaction.is_accepted(),
        "no axiom is admitted, nothing is accepted"
    );
    assert!(!matches!(transaction.verdict, Outcome::Pass));
    assert!(transaction.accepted.is_none());
    assert_eq!(print_module(snapshot.module()), before);
}

#[test]
fn a_module_with_no_eligible_block_comes_back_unchanged() {
    let pass = Egraph::new();
    let contract = pass.contract();
    let input = no_region();
    let before = print_module(&input);
    let output = pass.run(&input, &context(), &contract.limits());
    assert_eq!(print_module(&output.candidate), before);
    let witness = output.claims.get("witness").expect("a witness");
    assert_eq!(count_of(witness, "regions_rewritten"), Some(0));
    assert_eq!(count_of(witness, "instances"), Some(0));
    let region = first_region(&output.claims);
    assert_eq!(str_of(region, "status"), Some("outside"));
    assert_eq!(str_of(region, "reason"), Some("shift-count"));
}

#[test]
fn an_instruction_outside_the_subset_ends_the_region() {
    let pass = Egraph::new();
    let contract = pass.contract();
    let input = barrier();
    let output = pass.run(&input, &context(), &contract.limits());
    let entries = entries(&output.claims);
    assert_eq!(entries.len(), 2);
    assert_eq!(str_of(&entries[0], "status"), Some("rewritten"));
    assert_eq!(str_of(&entries[1], "status"), Some("outside"));
    assert_eq!(str_of(&entries[1], "reason"), Some("shift-count"));
    assert_eq!(print_module(&output.candidate), print_module(&input));
}

#[test]
fn a_limit_stops_the_search_and_nothing_is_applied() {
    let input = add_zero();
    let before = print_module(&input);

    // The region holds more nodes than the limit: the search stops at once.
    let limited = Egraph::with_search_limits(SearchLimits {
        max_nodes: 1,
        ..SearchLimits::PROPOSED
    });
    let contract = limited.contract();
    let output = limited.run(&input, &context(), &contract.limits());
    assert_eq!(print_module(&output.candidate), before);
    let region = first_region(&output.claims);
    assert_eq!(str_of(region, "status"), Some("unchanged"));
    assert_eq!(
        str_of(region.get("stop").expect("a stop"), "reason"),
        Some("limit-nodes")
    );
    assert_eq!(region.get("applied").and_then(Json::as_bool), Some(false));
    let witness = output.claims.get("witness").expect("a witness");
    assert_eq!(count_of(witness, "regions_rewritten"), Some(0));
    assert_eq!(count_of(witness, "regions_installed"), Some(0));

    // A limit of zero is an error of the crate: the region stays as it is.
    let zero = Egraph::with_search_limits(SearchLimits {
        max_rounds: 0,
        ..SearchLimits::PROPOSED
    });
    let contract = zero.contract();
    let output = zero.run(&input, &context(), &contract.limits());
    assert_eq!(print_module(&output.candidate), before);
    let region = first_region(&output.claims);
    assert_eq!(str_of(region, "status"), Some("failed"));
    assert_eq!(region.get("applied").and_then(Json::as_bool), Some(false));
    assert!(
        str_of(region, "refusal").is_some(),
        "the error of the crate is reported"
    );
}
