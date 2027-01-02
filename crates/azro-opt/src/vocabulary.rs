//! The instruction families and the types of the Typed IR, and the atomic
//! predicates of section 4.4 of `VERIFIED_OPTIMIZATION_LAYER_SPEC` that a
//! contract declares its conditions with.
//!
//! The families are the sections 4.1 to 4.12 of `TYPED_IR.md`. The table
//! below maps every operation of `azro-ir` to one of them; the match has no
//! default arm, so an operation added to `azro-ir` without a family does not
//! compile here (POST-02).

use azro_ir::{BinaryOp, Function, Instruction, Module, Op, Terminator, Type, UnaryOp};

/// The twelve instruction families of `TYPED_IR.md`, sections 4.1 to 4.12.
pub const FAMILIES: [&str; 13] = [
    "constants",
    "boxes",
    "storage",
    "truthiness",
    "integer-arithmetic",
    "conversions-and-booleans",
    "float-arithmetic",
    "comparisons",
    "control-flow",
    "calls",
    "dynamic-operations",
    "raising",
    // The explicit domain (AZ-0145, `EXPLICIT_DOMAIN_WIRING_PLAN.md`): a
    // family of its own; no transformation names it in its precondition, so a
    // function that holds one of its forms is outside every candidate's subset.
    "explicit-memory",
];

/// The eight types of `TYPED_IR.md`, section 3, and the two of the explicit
/// domain (AZ-0145). `error` and `never` are analysis types and are not
/// values of `azro_ir::Type`.
pub const TYPES: [&str; 10] = [
    "int", "float", "bool", "str", "none", "function", "union", "dynamic", "own", "ref",
];

/// The family of one instruction.
#[must_use]
pub fn instruction_family(instruction: &Instruction) -> &'static str {
    match &instruction.op {
        Op::ConstInt(_)
        | Op::ConstFloat(_)
        | Op::ConstBool(_)
        | Op::ConstStr(_)
        | Op::ConstNone => "constants",
        Op::Box { .. } | Op::Unbox { .. } | Op::KindTest { .. } => "boxes",
        Op::StoreBox { .. } | Op::LoadGlobal { .. } | Op::LoadLocal { .. }
        // The code of the pending error (AZ-0157): a pure read.
        | Op::ErrCode => "storage",
        Op::Truthy { .. } | Op::DynTruthy { .. } => "truthiness",
        Op::Unary {
            op: UnaryOp::INeg | UnaryOp::BNot,
            ..
        } => "integer-arithmetic",
        Op::Unary {
            op: UnaryOp::I2F | UnaryOp::B2I,
            ..
        } => "conversions-and-booleans",
        Op::Unary {
            op: UnaryOp::FNeg | UnaryOp::FSqrt,
            ..
        } => "float-arithmetic",
        // `band`, `bor` and `bxor` belong to two families: on two ints to
        // 4.5, on two bools to 4.6.
        Op::Binary {
            op: BinaryOp::BAnd | BinaryOp::BOr | BinaryOp::BXor,
            ..
        } => {
            if instruction.ty == Some(Type::Int) {
                "integer-arithmetic"
            } else {
                "conversions-and-booleans"
            }
        }
        Op::Binary {
            op:
                BinaryOp::IAdd
                | BinaryOp::ISub
                | BinaryOp::IMul
                | BinaryOp::IShl
                | BinaryOp::IShr
                | BinaryOp::ITrueDiv
                | BinaryOp::IFloorDiv
                | BinaryOp::IMod
                | BinaryOp::IPow,
            ..
        } => "integer-arithmetic",
        Op::Binary {
            op: BinaryOp::BEq | BinaryOp::BNe,
            ..
        } => "conversions-and-booleans",
        Op::Binary {
            op:
                BinaryOp::FAdd
                | BinaryOp::FSub
                | BinaryOp::FMul
                | BinaryOp::FPow
                | BinaryOp::FDiv
                | BinaryOp::FFloorDiv
                | BinaryOp::FMod,
            ..
        } => "float-arithmetic",
        Op::Binary {
            op:
                BinaryOp::IEq
                | BinaryOp::INe
                | BinaryOp::ILt
                | BinaryOp::ILe
                | BinaryOp::IGt
                | BinaryOp::IGe
                | BinaryOp::FEq
                | BinaryOp::FNe
                | BinaryOp::FLt
                | BinaryOp::FLe
                | BinaryOp::FGt
                | BinaryOp::FGe
                | BinaryOp::SEq
                | BinaryOp::SNe
                | BinaryOp::SLt
                | BinaryOp::SLe
                | BinaryOp::SGt
                | BinaryOp::SGe,
            ..
        } => "comparisons",
        Op::Call { .. } | Op::DynCall { .. } | Op::Print { .. } => "calls",
        Op::DynBinop { .. } | Op::DynUnop { .. } => "dynamic-operations",
        // The explicit domain (AZ-0145, `EXPLICIT_DOMAIN_WIRING_PLAN.md`): a family of its
        // own, which no transformation of the optimizer names in its precondition.
        Op::MemBlockAlloc { .. }
        | Op::MemBlockBorrow { .. }
        | Op::MemBlockRead { .. }
        | Op::MemBlockRelease { .. } => "explicit-memory",
        // The list forms (AZ-0099, slice 4b): operations on dynamic boxes that
        // the services of the runtime answer, opaque to every transformation,
        // as the dynamic operations are.
        Op::ListNew { .. }
        | Op::TupleNew { .. }
        | Op::ListLen { .. }
        | Op::ErrTake
        | Op::ValueText { .. }
        | Op::StrGet { .. }
        | Op::StrSlice { .. }
        | Op::StrLen { .. }
        | Op::StrRepeat { .. }
        | Op::StrUpper { .. }
        | Op::StrSplit { .. }
        | Op::StrFind { .. }
        | Op::StrOrd { .. }
        | Op::IntChr { .. }
        | Op::IntHex { .. }
        | Op::DictKeys { .. }
        | Op::TypeName { .. }
        | Op::StrParseInt { .. }
        | Op::StrParseFloat { .. }
        | Op::ListGet { .. }
        | Op::ListSet { .. }
        | Op::ListAppend { .. }
        | Op::DictNew { .. }
        | Op::DictLen { .. }
        | Op::DictGet { .. }
        | Op::DictSet { .. }
        | Op::DictHas { .. } => "dynamic-operations",
        // The forms of a function value (AZ-0066): `list.map` and `list.filter` are operations on
        // dynamic boxes that a service of the runtime answers, opaque to every transformation, as
        // the list forms are; `fn.ref` names a function of the module, a value no transformation
        // decides about, so it stays under the same opaque family.
        Op::ListMap { .. } | Op::ListFilter { .. } | Op::FnRef { .. } => "dynamic-operations",
        Op::FnClosure { .. } | Op::ClosureGet { .. } => "dynamic-operations",
        // The class forms (AZ-0158): a family of dynamic operations, as the
        // collection forms are; the passes do not model them.
        Op::ClassNew { .. }
        | Op::InstanceNew { .. }
        | Op::InstanceGet { .. }
        | Op::InstanceSet { .. }
        | Op::InstanceCall { .. } => "dynamic-operations",
    }
}

/// The family of one terminator.
#[must_use]
pub fn terminator_family(terminator: &Terminator) -> &'static str {
    match terminator {
        Terminator::Jump { .. }
        | Terminator::Br { .. }
        | Terminator::Ret { .. }
        | Terminator::RetErr => "control-flow",
        Terminator::Raise { .. }
        | Terminator::RaiseType { .. }
        | Terminator::RaiseUndefined { .. }
        // The two raising terminators of the error text (AZ-0157).
        | Terminator::RaiseErr { .. }
        | Terminator::RaiseValue { .. } => "raising",
    }
}

/// The type identifiers a type contains (`union(int, bool)` holds `union`,
/// `int` and `bool`).
pub fn type_identifiers(ty: &Type, out: &mut Vec<&'static str>) {
    match ty {
        Type::Int => out.push("int"),
        Type::Float => out.push("float"),
        Type::Bool => out.push("bool"),
        Type::Str => out.push("str"),
        Type::None => out.push("none"),
        Type::Function => out.push("function"),
        Type::Union(members) => {
            out.push("union");
            for member in members {
                type_identifiers(member, out);
            }
        }
        Type::Dynamic => out.push("dynamic"),
        // The explicit domain (AZ-0145, `EXPLICIT_DOMAIN_WIRING_PLAN.md`).
        Type::Own { element, align: _ } => {
            out.push("own");
            type_identifiers(element, out);
        }
        Type::Ref { element } => {
            out.push("ref");
            type_identifiers(element, out);
        }
    }
}

fn sorted_unique(names: Vec<&'static str>) -> Vec<&'static str> {
    let mut names = names;
    names.sort_unstable();
    names.dedup();
    names
}

/// The families the module uses, sorted.
#[must_use]
pub fn families_present(module: &Module) -> Vec<&'static str> {
    let mut families = Vec::new();
    for function in &module.functions {
        for block in &function.blocks {
            families.extend(block.instrs.iter().map(instruction_family));
            families.push(terminator_family(&block.term));
        }
    }
    sorted_unique(families)
}

/// The types the module uses: the types of its instructions, of its
/// function and block parameters and of its function results, sorted.
#[must_use]
pub fn types_present(module: &Module) -> Vec<&'static str> {
    let mut types = Vec::new();
    for function in &module.functions {
        type_identifiers(&function.result, &mut types);
        for param in &function.params {
            type_identifiers(&param.ty, &mut types);
        }
        for block in &function.blocks {
            for param in &block.params {
                type_identifiers(&param.ty, &mut types);
            }
            for instruction in &block.instrs {
                if let Some(ty) = &instruction.ty {
                    type_identifiers(ty, &mut types);
                }
            }
        }
    }
    sorted_unique(types)
}

/// The families and the types the module uses outside the supported subset.
#[must_use]
pub fn outside_subset(
    module: &Module,
    supported_families: &[String],
    supported_types: &[String],
) -> (Vec<&'static str>, Vec<&'static str>) {
    let families = families_present(module)
        .into_iter()
        .filter(|family| !supported_families.iter().any(|f| f == family))
        .collect();
    let types = types_present(module)
        .into_iter()
        .filter(|ty| !supported_types.iter().any(|t| t == ty))
        .collect();
    (families, types)
}

/// The number of instructions and terminators of one family.
pub fn count_family(module: &Module, family: &str) -> Result<usize, String> {
    if !FAMILIES.contains(&family) {
        return Err(format!("unknown family `{family}`"));
    }
    Ok(module
        .functions
        .iter()
        .map(|function| count_in_function(function, family))
        .sum())
}

fn count_in_function(function: &Function, family: &str) -> usize {
    function
        .blocks
        .iter()
        .map(|block| {
            block
                .instrs
                .iter()
                .filter(|instruction| instruction_family(instruction) == family)
                .count()
                + usize::from(terminator_family(&block.term) == family)
        })
        .sum()
}

fn compare_count(count: usize, operator: &str, constant: u64) -> Result<bool, String> {
    let count = u64::try_from(count).map_err(|_| "a count above 2^64".to_owned())?;
    match operator {
        "<" => Ok(count < constant),
        "<=" => Ok(count <= constant),
        "=" => Ok(count == constant),
        ">=" => Ok(count >= constant),
        ">" => Ok(count > constant),
        other => Err(format!("unknown comparison operator `{other}`")),
    }
}

/// `family_present(f)`.
pub fn family_present(module: &Module, family: &str) -> Result<bool, String> {
    Ok(count_family(module, family)? > 0)
}

/// `type_present(t)`.
pub fn type_present(module: &Module, ty: &str) -> Result<bool, String> {
    if !TYPES.contains(&ty) {
        return Err(format!("unknown type `{ty}`"));
    }
    Ok(types_present(module).contains(&ty))
}

/// `slot_declared(name)`.
#[must_use]
pub fn slot_declared(module: &Module, name: &str) -> bool {
    module.slots.iter().any(|slot| slot.name.as_str() == name)
        || module
            .functions
            .iter()
            .any(|function| function.slots.iter().any(|slot| slot.name.as_str() == name))
}

/// `has_err_block(fn)`.
pub fn has_err_block(module: &Module, function_name: &str) -> Result<bool, String> {
    match module
        .functions
        .iter()
        .find(|function| function.name.as_str() == function_name)
    {
        Some(function) => Ok(function
            .blocks
            .iter()
            .any(|block| block.label.as_str() == "err")),
        None => Err(format!("no function `{function_name}`")),
    }
}

/// `count(f, op, n)`.
pub fn count(module: &Module, family: &str, operator: &str, constant: u64) -> Result<bool, String> {
    compare_count(count_family(module, family)?, operator, constant)
}

/// `count_relation(f, op)`.
pub fn count_relation(
    candidate: &Module,
    input: &Module,
    family: &str,
    operator: &str,
) -> Result<bool, String> {
    compare_count(
        count_family(candidate, family)?,
        operator,
        u64::try_from(count_family(input, family)?).map_err(|_| "a count above 2^64".to_owned())?,
    )
}

#[cfg(test)]
mod tests {
    use azro_ir::{FnName, Module, Op, SourceLoc, Terminator, Type};

    use super::{
        FAMILIES, TYPES, count, count_family, count_relation, families_present, has_err_block,
        instruction_family, outside_subset, slot_declared, terminator_family, types_present,
    };
    use crate::test_support;

    fn instruction(op: Op, ty: Option<Type>) -> azro_ir::Instruction {
        azro_ir::Instruction {
            result: Some(test_support::value("r")),
            ty,
            op,
            loc: SourceLoc::new(1, 1),
        }
    }

    #[test]
    fn every_operation_has_a_family_and_the_table_is_total() {
        let samples = [
            instruction(Op::ConstInt(1), None),
            instruction(Op::ConstFloat(1.0), None),
            instruction(Op::ConstBool(true), None),
            instruction(Op::ConstStr("s".to_owned()), None),
            instruction(Op::ConstNone, None),
            instruction(
                Op::Box {
                    operand: test_support::value("a"),
                },
                Some(Type::Dynamic),
            ),
            instruction(
                Op::Unbox {
                    operand: test_support::value("a"),
                },
                Some(Type::Int),
            ),
            instruction(
                Op::KindTest {
                    operand: test_support::value("a"),
                    kind: azro_ir::Kind::Int,
                },
                Some(Type::Bool),
            ),
            instruction(
                Op::Truthy {
                    operand: test_support::value("a"),
                },
                Some(Type::Bool),
            ),
            instruction(
                Op::Unary {
                    op: azro_ir::UnaryOp::INeg,
                    operand: test_support::value("a"),
                },
                Some(Type::Int),
            ),
            instruction(
                Op::Unary {
                    op: azro_ir::UnaryOp::B2I,
                    operand: test_support::value("a"),
                },
                Some(Type::Int),
            ),
            instruction(
                Op::Binary {
                    op: azro_ir::BinaryOp::BAnd,
                    lhs: test_support::value("a"),
                    rhs: test_support::value("b"),
                },
                Some(Type::Int),
            ),
            instruction(
                Op::Binary {
                    op: azro_ir::BinaryOp::BAnd,
                    lhs: test_support::value("a"),
                    rhs: test_support::value("b"),
                },
                Some(Type::Bool),
            ),
            instruction(
                Op::Binary {
                    op: azro_ir::BinaryOp::IPow,
                    lhs: test_support::value("a"),
                    rhs: test_support::value("b"),
                },
                Some(Type::Union(vec![Type::Int, Type::Float])),
            ),
            instruction(
                Op::Binary {
                    op: azro_ir::BinaryOp::FAdd,
                    lhs: test_support::value("a"),
                    rhs: test_support::value("b"),
                },
                Some(Type::Float),
            ),
            instruction(
                Op::Binary {
                    op: azro_ir::BinaryOp::SGe,
                    lhs: test_support::value("a"),
                    rhs: test_support::value("b"),
                },
                Some(Type::Bool),
            ),
            instruction(
                Op::Call {
                    callee: FnName::new("f".to_owned()),
                    args: Vec::new(),
                    catch: None,
                },
                None,
            ),
            instruction(
                Op::DynBinop {
                    op: azro_ir::OperatorCode::Add,
                    lhs: test_support::value("a"),
                    rhs: test_support::value("b"),
                },
                Some(Type::Dynamic),
            ),
        ];
        let families = samples.iter().map(instruction_family).collect::<Vec<_>>();
        for family in &families {
            assert!(FAMILIES.contains(family), "{family}");
        }
        assert_eq!(families[11], "integer-arithmetic");
        assert_eq!(families[12], "conversions-and-booleans");
        assert_eq!(terminator_family(&Terminator::RetErr), "control-flow");
        assert_eq!(
            terminator_family(&Terminator::Raise {
                code: azro_ir::ErrorCode::DivByZero,
                loc: SourceLoc::new(1, 1)
            }),
            "raising"
        );
        assert_eq!(TYPES.len(), 10);
        assert_eq!(FAMILIES.len(), 13);
    }

    /// The forms of the explicit domain (AZ-0145, `EXPLICIT_DOMAIN_WIRING_PLAN.md`)
    /// have a family of their own and their types have identifiers, so the
    /// tables stay total: a function that holds one is outside the subset of
    /// every pass, which refuses it; nothing panics.
    #[test]
    fn the_explicit_forms_are_a_family_of_their_own_outside_every_subset() {
        let mut function = test_support::sum_module()
            .functions
            .into_iter()
            .next()
            .unwrap();
        let owner = instruction(
            Op::MemBlockAlloc {
                value: test_support::value("a"),
                align: 8,
            },
            Some(Type::Own {
                element: Box::new(Type::Int),
                align: 8,
            }),
        );
        function.blocks[0].instrs.push(owner);
        let read = instruction(
            Op::MemBlockRead {
                pointer: test_support::value("1"),
            },
            Some(Type::Int),
        );
        function.blocks[0].instrs.push(read);
        let module = Module {
            classes: Vec::new(),
            name: "explicit".to_owned(),
            slots: Vec::new(),
            functions: vec![function],
        };
        let families = families_present(&module);
        assert!(families.contains(&"explicit-memory"), "{families:?}");
        let types = types_present(&module);
        assert!(types.contains(&"own"), "{types:?}");
        let supported = ["constants", "control-flow", "integer-arithmetic"].map(String::from);
        let (outside, _) = outside_subset(&module, &supported, &[String::from("int")]);
        assert!(outside.contains(&"explicit-memory"), "{outside:?}");
        assert_eq!(count_family(&module, "explicit-memory"), Ok(2));
        assert!(count_family(&module, "no-such-family").is_err());
    }

    #[test]
    fn predicates_hold_or_not_on_a_stored_module() {
        let module = test_support::sum_module();
        assert_eq!(
            families_present(&module),
            ["constants", "control-flow", "integer-arithmetic"]
        );
        assert_eq!(types_present(&module), ["int"]);
        assert!(count(&module, "integer-arithmetic", "=", 1).unwrap());
        assert!(!count(&module, "integer-arithmetic", ">", 1).unwrap());
        assert!(count_relation(&module, &module, "constants", "<=").unwrap());
        assert!(count(&module, "boxes", "=", 0).unwrap());
        assert!(count(&module, "no-such-family", "=", 0).is_err());
        assert!(!slot_declared(&module, "x"));
        assert!(!has_err_block(&module, "f").unwrap());
        assert!(has_err_block(&module, "nobody").is_err());
        let (families, types) =
            outside_subset(&module, &["constants".to_owned()], &["int".to_owned()]);
        assert_eq!(families, ["control-flow", "integer-arithmetic"]);
        assert!(types.is_empty());
        let (_, types) = outside_subset(&module, &[], &["bool".to_owned()]);
        assert_eq!(types, ["int"]);
    }
}
