//! The generator of Typed IR modules for the fuzz target.
//!
//! A module is built from a plan (its functions, their parameters and
//! results, its slots and its classes) and then block by block: for every
//! operand the generator picks a value in scope that satisfies the rule of
//! the row ([`Want`]), or synthesizes one with a few instructions, or picks an
//! arbitrary name. The last choice happens with probability `noise` (0 to
//! 0.5), drawn once per module: a module of noise 0 follows every rule the
//! generator knows, and one of noise above 0 breaks some of them at random at
//! every depth of the rule set. The deep rules (V13 to V16) run only on a
//! module the earlier rules accept, so the modules of noise 0 are what
//! reaches them, and the noise around them is what tries them.
//!
//! The generator reads the rules in [`crate::model`]: the result type of a
//! row, the raising rows, the kinds of the boxes and the compatibility of T3.
//! A module of noise 0 is then mutated by [`crate::mutate`] in three cases of
//! ten.

use azro_ir::{
    BinaryOp, ClassDesc, ClassName, ErrorCode, FnName, Function, Kind, Module, Op, OperatorCode,
    SlotDecl, SlotId, Type, UnaryOp, ValueId,
};

use crate::model::{self, compatible, is_box, is_scalar};
mod families;
mod function;
mod terminators;

use crate::mutate;
use crate::rng::Rng;
use function::FunctionGen;

/// The names of the values when a choice is arbitrary: the last three are
/// never defined by a consistent choice.
pub(super) const POOL: [&str; 11] = ["a", "b", "c", "d", "e", "f", "g", "h", "u", "v", "w"];
/// The scalar types.
pub(super) const SCALARS: [Type; 5] = [Type::Int, Type::Float, Type::Bool, Type::Str, Type::None];
/// The codes of `raise`.
pub(super) const ERROR_CODES: [ErrorCode; 5] = [
    ErrorCode::DivByZero,
    ErrorCode::Type,
    ErrorCode::Value,
    ErrorCode::Unsupported,
    ErrorCode::Attribute,
];
/// The unary operations.
pub(super) const UNARY_OPS: [UnaryOp; 6] = [
    UnaryOp::INeg,
    UnaryOp::BNot,
    UnaryOp::I2F,
    UnaryOp::B2I,
    UnaryOp::FNeg,
    UnaryOp::FSqrt,
];
/// Every binary operation.
pub(super) const BINARY_OPS: [BinaryOp; 39] = [
    BinaryOp::IAdd,
    BinaryOp::ISub,
    BinaryOp::IMul,
    BinaryOp::BAnd,
    BinaryOp::BOr,
    BinaryOp::BXor,
    BinaryOp::IShl,
    BinaryOp::IShr,
    BinaryOp::ITrueDiv,
    BinaryOp::IFloorDiv,
    BinaryOp::IMod,
    BinaryOp::IPow,
    BinaryOp::BEq,
    BinaryOp::BNe,
    BinaryOp::FAdd,
    BinaryOp::FSub,
    BinaryOp::FMul,
    BinaryOp::FPow,
    BinaryOp::FDiv,
    BinaryOp::FFloorDiv,
    BinaryOp::FMod,
    BinaryOp::IEq,
    BinaryOp::INe,
    BinaryOp::ILt,
    BinaryOp::ILe,
    BinaryOp::IGt,
    BinaryOp::IGe,
    BinaryOp::FEq,
    BinaryOp::FNe,
    BinaryOp::FLt,
    BinaryOp::FLe,
    BinaryOp::FGt,
    BinaryOp::FGe,
    BinaryOp::SEq,
    BinaryOp::SNe,
    BinaryOp::SLt,
    BinaryOp::SLe,
    BinaryOp::SGt,
    BinaryOp::SGe,
];
/// The codes of `dyn.unop` and `raise.type` with one operand.
pub(super) const UNARY_CODES: [OperatorCode; 3] =
    [OperatorCode::Neg, OperatorCode::BitNot, OperatorCode::Not];
/// The codes of `dyn.binop` and `raise.type` with two operands.
pub(super) const BINARY_CODES: [OperatorCode; 10] = [
    OperatorCode::Add,
    OperatorCode::Sub,
    OperatorCode::Mul,
    OperatorCode::Div,
    OperatorCode::Eq,
    OperatorCode::In,
    OperatorCode::Is,
    OperatorCode::NotIn,
    OperatorCode::FloorDiv,
    OperatorCode::Pow,
];
/// The kinds a `kind.test` names.
pub(super) const KINDS: [Kind; 8] = [
    Kind::Invalid,
    Kind::Int,
    Kind::Float,
    Kind::Bool,
    Kind::StrStatic,
    Kind::None,
    Kind::List,
    Kind::Instance,
];
/// The texts of the attributes and methods of an instance form.
pub(super) const ATTRIBUTES: [&str; 3] = ["x", "y", "m"];

/// One value in scope: its name, the type the rules give it, the kind of its
/// box when its instruction states one, and its constant when it is a
/// `const.int`.
#[derive(Clone)]
pub(super) struct Def {
    pub(super) id: ValueId,
    pub(super) ty: Option<Type>,
    pub(super) kind: Option<Kind>,
    pub(super) constant: Option<i64>,
    pub(super) string_box: bool,
}

impl Def {
    fn new(id: ValueId, ty: Option<Type>) -> Self {
        Self {
            id,
            ty,
            kind: None,
            constant: None,
            string_box: false,
        }
    }

    fn with_kind(mut self, op: &Op) -> Self {
        self.kind = model::produced_kind(op);
        self
    }
}

/// What a row asks of one operand.
#[derive(Clone)]
pub(super) enum Want {
    /// A box: a union, `dynamic` or `function`.
    Box,
    /// A scalar a `box` or a `truthy` takes.
    Scalar,
    /// Exactly `dynamic`.
    Dynamic,
    /// An `int` or a box: the index of a list form.
    IntOrBox,
    /// A `str`, or a `dynamic` the `box` of a `str` defines.
    StrOrStringBox,
    /// A union or `dynamic`: the operand of an `unbox`.
    UnionOrDynamic,
    /// An `own<T, A>`.
    Owner,
    /// A `ref<T>`.
    Reference,
    /// A `const.int` of at least 0: the exponent of an `ipow` of result `int`.
    NonNegativeConst,
    /// A list, a tuple or a box of no stated kind: what `list.len` and
    /// `list.get` read.
    ListReads,
    /// A list, or a box of no stated kind.
    ListOnly,
    /// A dict, or a box of no stated kind.
    DictOnly,
    /// A class object, or a box of no stated kind.
    ClassObject,
    /// An instance, or a box of no stated kind.
    Instance,
    /// A type compatible with the one named (T3).
    Compatible(Type),
    /// Exactly the type named: what a rule checks with an equality.
    Exact(Type),
}

impl Want {
    fn accepts(&self, def: &Def) -> bool {
        let Some(ty) = &def.ty else {
            return false;
        };
        // An owner or a reference reaches the forms of its domain alone (V12).
        if ty.is_explicit() && !matches!(self, Self::Owner | Self::Reference) {
            return false;
        }
        match self {
            Self::Exact(t) => ty == t,
            Self::Box => is_box(ty),
            Self::Scalar => is_scalar(ty),
            Self::Dynamic => *ty == Type::Dynamic,
            Self::IntOrBox => *ty == Type::Int || is_box(ty),
            Self::StrOrStringBox => *ty == Type::Str || (*ty == Type::Dynamic && def.string_box),
            Self::UnionOrDynamic => matches!(ty, Type::Union(_) | Type::Dynamic),
            Self::Owner => matches!(ty, Type::Own { .. }),
            Self::Reference => matches!(ty, Type::Ref { .. }),
            Self::NonNegativeConst => *ty == Type::Int && def.constant.is_some_and(|n| n >= 0),
            Self::ListReads => {
                is_box(ty) && matches!(def.kind, None | Some(Kind::List) | Some(Kind::Tuple))
            }
            Self::ListOnly => is_box(ty) && matches!(def.kind, None | Some(Kind::List)),
            Self::DictOnly => is_box(ty) && matches!(def.kind, None | Some(Kind::Dict)),
            Self::ClassObject => is_box(ty) && matches!(def.kind, None | Some(Kind::Class)),
            Self::Instance => is_box(ty) && matches!(def.kind, None | Some(Kind::Instance)),
            Self::Compatible(t) => compatible(ty, t),
        }
    }
}

/// The symbol of a function of another unit, as the mangling of the ABI
/// writes it (`abi::mangle_function`, restated): the name of the unit and the
/// name of the function, each byte that is not an ASCII letter or digit
/// written as `_`, two hex digits and `_`, each part preceded by its byte
/// length. The name of a declaration (AZ-0303), which the model reads back
/// with its own parser.
pub(super) fn mangle(unit: &str, function: &str) -> String {
    let escape = |name: &str| -> String {
        name.bytes()
            .map(|byte| {
                if byte.is_ascii_alphanumeric() {
                    (char::from(byte)).to_string()
                } else {
                    format!("_{byte:02x}_")
                }
            })
            .collect()
    };
    let unit = escape(unit);
    let function = escape(function);
    format!(
        "azro_fn_{}_{}_{}_{}",
        unit.len(),
        unit,
        function.len(),
        function
    )
}

/// A function of the plan.
pub(super) struct FnSpec {
    pub(super) name: String,
    pub(super) params: Vec<Type>,
    pub(super) result: Type,
    /// Whether `fn.closure` names this function: its first parameter is its
    /// environment.
    pub(super) closure_target: bool,
    /// A declaration (AZ-0303): a function of another unit under its mangled
    /// symbol, with no block, that the first function of the plan calls.
    pub(super) declaration: bool,
}

/// The plan of a module: its functions, its slots and its classes.
pub(super) struct Plan {
    pub(super) functions: Vec<FnSpec>,
    /// How many values every `fn.closure` of the module captures.
    pub(super) closure_count: usize,
    /// Whether a `fn.closure` of the module names its target (then the
    /// target may read its environment).
    pub(super) closure_used: bool,
    pub(super) module_slots: Vec<SlotDecl>,
    pub(super) classes: Vec<ClassDesc>,
}

/// The probability that a module holds a declaration.
const DECLARATION: f64 = 0.3;

impl Plan {
    fn new(rng: &mut Rng, noise: f64) -> Self {
        let mut names: Vec<&'static str> = vec!["f", "g", "h"];
        shuffle(rng, &mut names);
        names.truncate(rng.between(1, 3));
        if rng.chance(0.6) {
            let at = rng.below(names.len() + 1);
            names.insert(at, "module");
        }
        if noise > 0.0
            && rng.chance(0.1)
            && let Some(&dup) = names.first()
        {
            names.push(dup);
        }
        let plain: Vec<usize> = names
            .iter()
            .enumerate()
            .filter(|(_, name)| **name != "module")
            .map(|(index, _)| index)
            .collect();
        // A closure target only when a second function stays plain: the
        // functions of a `fn.ref` are neither the module body nor a target.
        let mut closure_target = (plain.len() >= 2)
            .then(|| plain[0])
            .filter(|_| rng.chance(0.6));
        let method_host: Option<usize> = plain
            .iter()
            .copied()
            .find(|index| Some(*index) != closure_target)
            .filter(|_| rng.chance(0.6));
        if method_host == closure_target {
            closure_target = None;
        }
        let mut functions: Vec<FnSpec> = names
            .iter()
            .enumerate()
            .map(|(index, name)| {
                // A closure target or a method host has the parameter its
                // role needs.
                let count = if closure_target == Some(index) || method_host == Some(index) {
                    rng.between(1, 3)
                } else {
                    rng.between(0, 3)
                };
                let mut params: Vec<Type> = Vec::new();
                for position in 0..count {
                    let first = position == 0;
                    params.push(if first && closure_target == Some(index) {
                        Type::Function
                    } else if first && method_host == Some(index) {
                        Type::Dynamic
                    } else {
                        parameter_type(rng, noise)
                    });
                }
                FnSpec {
                    name: (*name).to_owned(),
                    params,
                    result: if *name == "module" {
                        Type::None
                    } else {
                        parameter_type(rng, noise)
                    },
                    closure_target: closure_target == Some(index),
                    declaration: false,
                }
            })
            .collect();
        // A declaration in some modules: a function of another unit, under
        // the symbol the mangling of the ABI gives it, that no `fn.closure`
        // and no method names (V17). Under noise its name departs from the
        // shape of a symbol.
        if rng.chance(DECLARATION) {
            let symbol = mangle(
                rng.pick(&["b", "c", "a.b", "a_"]),
                rng.pick(&["f", "g", "h", "get_x"]),
            );
            let name = if noise > 0.0 && rng.chance(noise) {
                (*rng.pick(&[
                    "f",
                    "module",
                    "azro_fn_",
                    "azro_fn_2_b_1_f",
                    "azro_fn_1_b_1_",
                    "azro_fn_01_b_1_f",
                    "azro_fn_1_b1_f",
                    "azro_fn_1_b_1_fx",
                    "azro_fn_3_a.b_1_f",
                    "azro_dy_1_b_1_f",
                ]))
                .to_owned()
            } else {
                symbol
            };
            let params = (0..rng.between(0, 3))
                .map(|_| parameter_type(rng, noise))
                .collect();
            functions.push(FnSpec {
                name,
                params,
                result: parameter_type(rng, noise),
                closure_target: false,
                declaration: true,
            });
        }
        let module_slots = slot_decls(rng, noise, &["s", "t"]);
        let host = method_host.and_then(|index| names.get(index)).copied();
        Self {
            functions,
            closure_count: rng.between(0, 2),
            closure_used: rng.chance(0.7),
            module_slots,
            classes: classes(rng, noise, host),
        }
    }

    /// A function that is neither the module body, nor the target of a
    /// closure, nor a declaration: what a `fn.ref` names.
    fn plain_function(&self) -> Option<&str> {
        self.functions
            .iter()
            .find(|spec| spec.name != "module" && !spec.closure_target && !spec.declaration)
            .map(|spec| spec.name.as_str())
    }

    /// The declaration of the plan: the function of another unit the first
    /// function of the plan calls first.
    fn declaration(&self) -> Option<&FnSpec> {
        self.functions.iter().find(|spec| spec.declaration)
    }

    fn function(&self, name: &str) -> Option<&FnSpec> {
        self.functions.iter().find(|spec| spec.name == name)
    }
}

/// A type a parameter or a result may have: a scalar, `dynamic`, `function`
/// or a union the analysis builds; under noise, any type.
pub(super) fn parameter_type(rng: &mut Rng, noise: f64) -> Type {
    if noise > 0.0 && rng.chance(noise) {
        return random_type(rng);
    }
    match rng.below(8) {
        0..=3 => scalar(rng),
        4 => Type::Dynamic,
        5 => Type::Function,
        _ => good_union(rng),
    }
}

pub(super) fn scalar(rng: &mut Rng) -> Type {
    rng.pick(&SCALARS).clone()
}

/// A union of one to four distinct types of the table, in the order of T1.
pub(super) fn good_union(rng: &mut Rng) -> Type {
    let mut members: Vec<Type> = SCALARS.to_vec();
    members.push(Type::Function);
    shuffle(rng, &mut members);
    members.truncate(rng.between(1, 4));
    members.sort_by_key(model::rank);
    Type::Union(members)
}

/// A union of the scalar `member` and the members of a good union, in the
/// order of T1: what the `box` of a value of type `member` may write.
pub(super) fn union_with(rng: &mut Rng, member: &Type) -> Type {
    let Type::Union(others) = good_union(rng) else {
        return Type::Union(vec![member.clone()]);
    };
    let mut members: Vec<Type> = others
        .into_iter()
        .filter(|other| other != member)
        .take(3)
        .collect();
    members.push(member.clone());
    members.sort_by_key(model::rank);
    members.dedup();
    Type::Union(members)
}

/// Any type: a scalar, `dynamic`, `function`, a union of any shape, an owner
/// or a reference of any element type.
pub(super) fn random_type(rng: &mut Rng) -> Type {
    match rng.below(10) {
        0..=3 => scalar(rng),
        4 => Type::Dynamic,
        5 => Type::Function,
        6 | 7 => {
            let members = (0..rng.between(0, 5))
                .map(|_| match rng.below(8) {
                    0..=4 => scalar(rng),
                    5 => Type::Dynamic,
                    6 => good_union(rng),
                    _ => Type::Own {
                        element: Box::new(scalar(rng)),
                        align: 8,
                    },
                })
                .collect();
            Type::Union(members)
        }
        8 => Type::Own {
            element: Box::new(match rng.below(4) {
                0 => Type::Int,
                1 => Type::Float,
                2 => Type::Str,
                _ => Type::Own {
                    element: Box::new(Type::Int),
                    align: 8,
                },
            }),
            align: *rng.pick(&[0, 1, 2, 4, 8, 16, 3, 7]),
        },
        _ => Type::Ref {
            element: Box::new(scalar(rng)),
        },
    }
}

/// The slot declarations of a pool, with a duplicate under noise.
pub(super) fn slot_decls(rng: &mut Rng, noise: f64, pool: &[&str]) -> Vec<SlotDecl> {
    let mut names: Vec<&str> = pool.to_vec();
    shuffle(rng, &mut names);
    names.truncate(rng.between(0, names.len()));
    if noise > 0.0
        && rng.chance(0.1)
        && let Some(&dup) = names.first()
    {
        names.push(dup);
    }
    names
        .into_iter()
        .map(|name| SlotDecl {
            name: SlotId::from(name),
            comment: None,
        })
        .collect()
}

/// The classes of the module; under noise 0 a method names the host of the
/// methods when there is one, and a base is a class declared before.
fn classes(rng: &mut Rng, noise: f64, method_host: Option<&str>) -> Vec<ClassDesc> {
    let mut names: Vec<&str> = vec!["K", "L"];
    shuffle(rng, &mut names);
    names.truncate(rng.between(0, 2));
    let mut classes: Vec<ClassDesc> = Vec::new();
    for (index, name) in names.iter().enumerate() {
        let base = if index == 0 || rng.chance(0.6) {
            None
        } else {
            Some(ClassName::from(names.first().copied().unwrap_or(name)))
        };
        let base = if noise > 0.0 && rng.chance(noise) {
            Some(ClassName::from(*rng.pick(&["K", "L", "M"])))
        } else {
            base
        };
        let mut fields: Vec<String> = ["x", "y"].iter().map(|f| (*f).to_owned()).collect();
        shuffle(rng, &mut fields);
        fields.truncate(rng.between(0, 2));
        if noise > 0.0
            && rng.chance(noise)
            && let Some(dup) = fields.first().cloned()
        {
            fields.push(dup);
        }
        let mut methods = Vec::new();
        if let Some(host) = method_host.filter(|_| noise == 0.0) {
            for name in ["m", "n"].iter().take(rng.between(0, 2)) {
                methods.push(((*name).to_owned(), FnName::from(host)));
            }
        }
        if noise > 0.0 && rng.chance(noise) {
            methods.push((
                (*rng.pick(&["m", "n", "m"])).to_owned(),
                FnName::from(*rng.pick(&["f", "g", "module", "nowhere"])),
            ));
        }
        classes.push(ClassDesc {
            name: ClassName::from(*name),
            base,
            fields,
            methods,
        });
    }
    classes
}

fn shuffle<T>(rng: &mut Rng, items: &mut [T]) {
    for n in (1..items.len()).rev() {
        let k = rng.below(n + 1);
        items.swap(n, k);
    }
}

/// A generated module, the noise it was built with and the rules a mutation
/// then broke in it.
pub struct Generated {
    pub module: Module,
    /// The probability that a choice was arbitrary; 0 for a module that
    /// follows every rule the generator knows.
    pub noise: f64,
    /// The rules the mutations broke, in order; empty for a module that was
    /// not mutated.
    pub broken: Vec<&'static str>,
}

/// The probability that a module of noise 0 is mutated.
const MUTATED: f64 = 0.3;

/// Generates the next module of the stream: a module of noise 0, mutated or
/// not, or a module of noise above 0.
pub fn module(rng: &mut Rng) -> Generated {
    let noise = if rng.chance(0.35) {
        0.0
    } else {
        rng.between(2, 50) as f64 / 100.0
    };
    let plan = Plan::new(rng, noise);
    // The function-local slots of two functions never share a name (R4):
    // each function draws from the pool under its own prefix.
    let functions: Vec<Function> = plan
        .functions
        .iter()
        .enumerate()
        .map(|(index, spec)| FunctionGen::new(&plan, spec, noise, index).function(rng))
        .collect();
    let mut module = Module {
        name: "fuzz".to_owned(),
        slots: plan.module_slots.clone(),
        functions,
        classes: plan.classes.clone(),
    };
    // A module of noise 0 is sometimes mutated: one to three rules are
    // broken in it, one at a time, so that the refusal path of each rule
    // runs on a module the rules before it accept.
    let broken = if noise == 0.0 && rng.chance(MUTATED) {
        let count = rng.between(1, 3);
        let mut broken = Vec::new();
        for _ in 0..count {
            if let Some(rule) = mutate::mutate(&mut module, rng) {
                broken.push(rule);
            }
        }
        broken
    } else {
        Vec::new()
    };
    Generated {
        module,
        noise,
        broken,
    }
}
