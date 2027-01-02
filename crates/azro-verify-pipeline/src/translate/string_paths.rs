//! The proof that a value is a string box on every path reaching a use
//! (AZ-0200, the decision (559)): the admission of `len(x)` and of an index
//! `x[i]` on a value typed `dynamic`.
//!
//! The verifier proves a string box only where a typed operation consumes a
//! `dynamic` value (the six comparisons, an argument of a parameter typed
//! `str`), through the string plan of the Typed IR; the services of a string
//! take a box and ask nothing (R5). So `len` and the index decided on the
//! optimistic set of the built strings: a value one path alone made a string
//! took R54 or R52 and met another kind at run time, and a string box read
//! through the environment of a lambda took R24 and R25, which refuse it.
//! The one predicate here decides both forms: proved on every path, the string
//! forms; a candidate the proof refuses, a refusal by name with the cause and
//! the form; no candidate, the rule of a list, as before.
//!
//! # The rules
//!
//! A value is a string box on every path reaching here when:
//!
//! 1. it is typed `str`: the lowering boxes it as a static string box where
//!    an edge passes it;
//! 2. it is the box of a `str` value captured by a lambda or a nested
//!    function, read through its environment: a fact of the type of the
//!    capture, which the string plan proves nothing of (it never proves the
//!    result of a `closure.get`);
//! 3. it is a built string by construction: the result of a concatenation, of
//!    `str.get`, `str.slice`, `str.repeat`, `value.text` or of a method of a
//!    string;
//! 4. it is the box of a module-level binding typed `str` that a function
//!    reads (AZ-0201, the decision (556)): a string for the services, which
//!    the plan proves nothing of;
//! 5. it is a join of two paths and both values its edges pass it are one;
//! 6. it is a parameter of a loop and the value its entry passes it and every
//!    value a back edge passes it are one; its exit parameter when, besides,
//!    every `break` passes one.
//!
//! Rule 6 is decided once the function is built: a use inside the loop is
//! recorded ([`StringPaths::uses`]) and answered at its end
//! ([`Builder::refuse_unproven_string_uses`]). A value no rule proves is
//! refused by name: no default to a service of a list, no test at run time.
//!
//! # The concatenation with a box and the argument of a `str` parameter
//! (AZ-0324, AZ-0343)
//!
//! The verifier and the lowering admit a `dynamic` argument of a parameter
//! annotated `str` only when the string analysis of the Typed IR proves the
//! box a string box on every edge (`azro_ir::strings`). The lowering refuses
//! the form otherwise, and on an ordinary file no gate runs before it: the
//! refusal came from the lowering alone, without a position. The translation
//! decides the form here, by the same analysis on the Typed IR of the
//! function once it is built. Each form is recorded where it is built
//! ([`Builder::note_string_concatenation`], [`Builder::note_string_argument`])
//! and answered with the loop parameters at the end of the function, by the
//! plan [`azro_ir::strings::string_plan`] computes on the function alone,
//! under a fact of the module that the analysis of a function alone cannot
//! know and the translation holds in its place: the box of a module-level
//! binding that holds a string is a string box, since the module body stores
//! one into its slot (rule 9; [`Builder::loaded_strings`]). A value the edges
//! of a block give its parameter is decided edge by edge, as rule 3 does. A
//! value decided unproved is refused by name, with the operand and what
//! defines it.
//!
//! The concatenation with `+` of a string and of a box is the dynamic
//! concatenation since AZ-0343 (the plan of the dynamic values, D1 to D8):
//! the translation refuses it no longer. A concatenation the analysis proves
//! keeps its form, the direct call of R18 through `dyn.binop AZOP_ADD` with
//! no kind test (D2). A concatenation with one operand the analysis proves
//! and one it decides unproved takes its dynamic form when the function is
//! built ([`Builder::dynamic_concatenation`]): the block of the `+` tests the
//! kind byte of the unproved box for `AZVK_STR_STATIC` and for `AZVK_STR` and
//! branches; the string arm receives the box as the parameter of a new block
//! and holds the concatenation and the rest of the block; the other arm is a
//! block that ends with `raise.type AZOP_ADD`, which the lowering raises
//! through R10 with the text of the retired interpreter (D3). Both operands
//! are evaluated before the test, each once. The string analysis proves the
//! parameter of the string arm on its guarded edge (its rule 3), so the
//! result is a concatenation whose handle the plan of the releases frees on
//! every exit (D4), as the result of a proved concatenation is. Two operands
//! the analysis decides unproved are refused by name: the dynamic form
//! decides one unknown kind, beside a string the analysis proves. A call
//! result is left to the second pass, which reads the module and refuses it
//! by name when the callee returns another value on an exit.
//!
//! # The result of a call (AZ-0336)
//!
//! The first pass leaves the result of a call undecided: whether its callee
//! returns a string box on every exit is a fact of the module (rule 6). The
//! second pass, [`refuse_unproven_call_results`], holds it: `translate_plain`
//! runs it on the Typed IR of the module once every function of the module is
//! translated, with the plans of the module
//! ([`azro_ir::strings::ModuleStrings`]), which the verifier and the lowering
//! read as well. A form whose box is the result of a call is admitted when the
//! callee returns a string box on every exit and refused by name otherwise,
//! at the call, with the text of the first pass naming the call at its
//! position. The two guards of the lowering stay.

use std::collections::{HashMap, HashSet};

use azro_ast::{Expr, ExprKind, Span};
use azro_ir::strings::{ModuleStrings, StringPlan, string_plan};
use azro_ir::{
    BinaryOp, Block, Edge, FnName, Function, Instruction, Kind, Label, Module, Op, OperatorCode,
    Param, Terminator, Type, ValueId,
};

use crate::lines::Lines;
use crate::{Outside, TranslationDiagnostic};

use super::Builder;

/// The refusal of the concatenation of a string with a box the string
/// analysis does not prove a string box on every edge of the function
/// (AZ-0324): `{side}` names the operand of `+` and `{defined}` what defines
/// it and where. Since AZ-0343 the form is the dynamic concatenation when the
/// function alone decides the operand; the refusal stays for the result of a
/// call, which the second pass decides on the module.
const UNPROVEN_OPERAND: &str = "the concatenation with `+` of a string and of a value the string analysis \
    does not prove a string box on every edge of the function: the {side} operand of `+`, {defined}, is \
    not a string on every path; concatenate two strings the analysis proves (a `str` value, a built \
    string, or a value every path into its block gives a string, or a call of a function that returns \
    a string on every exit)";

/// The refusal of a `dynamic` argument of a parameter annotated `str` that
/// the string analysis does not prove a string box on every edge of the
/// function (AZ-0324): `{what}` names the call, `{number}` the argument and
/// `{defined}` what defines the value and where.
const UNPROVEN_ARGUMENT: &str = "argument {number} of {what}, a `dynamic` value for a parameter annotated `str`: \
    {defined}, which is not a string on every path of the function, and the callee reads the parameter \
    as a string box; pass a string the string analysis proves (a `str` value, a built string, or a \
    value every path into its block gives a string, or a call of a function that returns a string on \
    every exit)";

/// Whether a value is a string box on every path reaching here.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Proof {
    Yes,
    No,
    /// A parameter of a loop: decided when the loop ended, so once the
    /// function is built for a use inside its body.
    Unknown,
}

/// Two proofs under a join: one when both are one, none when either is none.
fn conjunction(left: Proof, right: Proof) -> Proof {
    match (left, right) {
        (Proof::Yes, Proof::Yes) => Proof::Yes,
        (Proof::No, _) | (_, Proof::No) => Proof::No,
        _ => Proof::Unknown,
    }
}

/// The parameters of a loop of the native entry: those of its header and of
/// its exit, the values its entry passes them, and the values every back
/// edge and every `break` passes them, in the order of the carried names.
struct LoopStrings {
    head: Vec<ValueId>,
    exit: Vec<ValueId>,
    entries: Vec<ValueId>,
    back_edges: Vec<Vec<ValueId>>,
    breaks: Vec<Vec<ValueId>>,
}

/// A use of a loop parameter whose proof waits for the end of the loop.
struct StringUse {
    value: ValueId,
    message: String,
    span: Span,
}

/// The concatenation of a string with a box, in the two operand boxes of its
/// `dyn.binop AZOP_ADD` and at the `+`: whether the string analysis proves
/// each box a string box on every edge waits for the end of the function.
struct Concatenation {
    lhs: ValueId,
    rhs: ValueId,
    /// The result of the `dyn.binop AZOP_ADD`: the instruction the dynamic
    /// form replaces (AZ-0343).
    result: ValueId,
    span: Span,
}

/// The operand of a concatenation the string analysis decides unproved.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum Unproved {
    Left,
    Right,
}

/// The argument of a parameter annotated `str` that is a box: the value, the
/// number of the argument, the call as its refusal names it and the argument
/// itself; its proof waits for the end of the function.
struct Argument {
    value: ValueId,
    number: usize,
    what: String,
    span: Span,
}

/// A use of a string service on a box (AZ-0359; the decision (B-78)): the
/// service is emitted on the box as the function is translated, and whether
/// the box is a string box on every path is decided once the function is
/// built. A box the function proves keeps the service as it is; any other
/// takes a kind test on the box ([`Builder::dynamic_service`]).
#[derive(Clone)]
pub(super) enum ServiceForm {
    /// `str.len` on `string`: R54 behind the test, `list.len` on the other arm.
    Len { string: ValueId },
    /// `str.get` on `string` at `index`: R52 behind the test, `list.get` on
    /// the other arm.
    Index { string: ValueId, index: ValueId },
    /// `str.repeat` on `string` with the `int` count: replaced by the dynamic
    /// arithmetic `dyn.binop AZOP_MUL` (R12), which decides by both kinds.
    Repeat {
        string: ValueId,
        count: ValueId,
        count_is_lhs: bool,
    },
    /// A comparison row of `lhs` and `rhs` as the source writes them, whose
    /// unproved operand is on the side `unproved`: the row on the string arm,
    /// `raise.type` with the code `code` on the other arm.
    Compare {
        code: OperatorCode,
        lhs: ValueId,
        rhs: ValueId,
        unproved: Unproved,
    },
    /// A method of a string on `string`, a box the function may not prove a
    /// string box: the method's service on the
    /// string arm, `instance.call` with `name` and the boxed `args` on the
    /// other arm, which R50 answers with the error 19 on a box of another
    /// kind. `args` are the boxes R50 receives and `operands` the operands of
    /// the service beside the receiver, in the order the method takes them;
    /// they differ for `repeat` alone, whose count the service takes as an
    /// `int`.
    Method {
        string: ValueId,
        name: &'static str,
        args: Vec<ValueId>,
        operands: Vec<ValueId>,
    },
}

impl ServiceForm {
    /// The box the kind test reads.
    fn operand(&self) -> &ValueId {
        match self {
            Self::Len { string }
            | Self::Index { string, .. }
            | Self::Repeat { string, .. }
            | Self::Method { string, .. } => string,
            Self::Compare {
                lhs, rhs, unproved, ..
            } => unproved.split(lhs, rhs).0,
        }
    }

    /// The service of a method of a string on `string` ([`Self::Method`]):
    /// the row the string arm holds, on its parameter.
    fn method_service(&self, string: &ValueId) -> Op {
        let Self::Method { name, operands, .. } = self else {
            unreachable!("the service of a method of a string")
        };
        match *name {
            "upper" => Op::StrUpper {
                string: string.clone(),
            },
            "split" => Op::StrSplit {
                string: string.clone(),
                separator: operands[0].clone(),
            },
            "contains" => Op::DynBinop {
                op: OperatorCode::In,
                lhs: operands[0].clone(),
                rhs: string.clone(),
            },
            "find" => Op::StrFind {
                string: string.clone(),
                needle: operands[0].clone(),
            },
            "repeat" => Op::StrRepeat {
                string: string.clone(),
                count: operands[0].clone(),
            },
            _ => unreachable!("one of the five methods of a string"),
        }
    }
}

/// A use of a string service on a box, with the result of the service.
#[derive(Clone)]
struct ServiceUse {
    result: ValueId,
    form: ServiceForm,
    span: Span,
}

/// The code of R10 of a comparison, as the source writes it with `op`.
pub(super) fn comparison_code(op: azro_ast::BinOp) -> OperatorCode {
    match op {
        azro_ast::BinOp::Eq => OperatorCode::Eq,
        azro_ast::BinOp::Ne => OperatorCode::Ne,
        azro_ast::BinOp::Lt => OperatorCode::Lt,
        azro_ast::BinOp::Le => OperatorCode::Le,
        azro_ast::BinOp::Gt => OperatorCode::Gt,
        _ => OperatorCode::Ge,
    }
}

/// The values the rules 5 and 6 decide, and the facts of the rules 2 and 4
/// the plan cannot see.
#[derive(Default)]
pub(super) struct StringPaths {
    /// The two values the edges of a join pass a parameter of a block: the
    /// merge of the two arms of an `if`, the two arms of a conditional
    /// expression.
    joins: HashMap<ValueId, (ValueId, ValueId)>,
    /// The boxes of `str` values captured by a lambda or a nested function.
    captured: HashSet<ValueId>,
    /// Every parameter of every loop of the function.
    parameters: HashSet<ValueId>,
    /// The loops still being translated, innermost last.
    open: Vec<LoopStrings>,
    /// The loops ended.
    closed: Vec<LoopStrings>,
    /// The uses of a loop parameter decided when the function is built.
    uses: Vec<StringUse>,
    /// The concatenations with a box, decided when the function is built.
    concatenations: Vec<Concatenation>,
    /// The box arguments of parameters annotated `str`, decided when the
    /// function is built.
    arguments: Vec<Argument>,
    /// The uses of a string service on a box (AZ-0359), decided when the
    /// function is built.
    services: Vec<ServiceUse>,
}

impl StringPaths {
    /// The proof of `value` under `resolved`, the parameters of the loops
    /// once their proof is settled, when it is.
    fn proof(
        &self,
        builder: &Builder<'_>,
        value: &ValueId,
        resolved: Option<&HashMap<ValueId, bool>>,
    ) -> Proof {
        if let Some(proved) = resolved.and_then(|map| map.get(value)) {
            return if *proved { Proof::Yes } else { Proof::No };
        }
        // Rules 1 and 2.
        if builder.type_of(value) == Type::Str || self.captured.contains(value) {
            return Proof::Yes;
        }
        // Rule 5.
        if let Some((left, right)) = self.joins.get(value) {
            return conjunction(
                self.proof(builder, left, resolved),
                self.proof(builder, right, resolved),
            );
        }
        // Rule 6.
        if self.parameters.contains(value) {
            return Proof::Unknown;
        }
        // Rules 3 and 4: a built string by construction, or the box of a
        // module-level binding typed `str`.
        if builder.is_string(value) {
            return Proof::Yes;
        }
        Proof::No
    }
}

/// The refusal of a use of `operand`, whose value is not proved: the cause
/// and what binds it as a string.
fn unproven(form: &str, operand: &Expr) -> String {
    match &operand.node {
        ExprKind::Name(name) => format!(
            "{form} of `{name}`, whose value the compiler cannot prove a string on every path: \
             bind it as a string (a parameter or a local typed `str`, a call of a `-> str` \
             function)"
        ),
        _ => format!(
            "{form} of a value the compiler cannot prove a string on every path: bind it as a \
             string (a parameter or a local typed `str`, a call of a `-> str` function)"
        ),
    }
}

impl Builder<'_> {
    /// The one predicate read where `len` and the index translate (AZ-0200,
    /// the decision (559)): whether the services of a string take `value`,
    /// the operand `operand` of the form `form`. A value the translation
    /// knows to be a string and no rule proves a string box on every path
    /// is refused by name, at `span`; a value the translation does not take
    /// for a string keeps the rule of a list (`false`). Inside a `mem
    /// explicit` function the refusal of the domain answers first.
    pub(super) fn string_service_operand(
        &mut self,
        value: &ValueId,
        operand: &Expr,
        form: &str,
        span: Span,
    ) -> Result<bool, Outside> {
        if !self.is_string(value) && !self.string_paths.captured.contains(value) {
            return Ok(false);
        }
        match self.string_proof(value) {
            Proof::Yes => Ok(true),
            Proof::No if self.explicit => Ok(true),
            Proof::No => Err(Outside::new(&unproven(form, operand), span)),
            Proof::Unknown => {
                let message = unproven(form, operand);
                self.string_paths.uses.push(StringUse {
                    value: value.clone(),
                    message,
                    span,
                });
                Ok(true)
            }
        }
    }

    /// The proof that `value` is a string box on every path reaching here.
    fn string_proof(&self, value: &ValueId) -> Proof {
        self.string_paths.proof(self, value, None)
    }

    /// The two values the edges of a join pass its parameter `value`.
    pub(super) fn note_string_join(&mut self, value: ValueId, left: ValueId, right: ValueId) {
        self.string_paths.joins.insert(value, (left, right));
    }

    /// The box of a `str` value read through the environment of a lambda or
    /// of a nested function.
    pub(super) fn note_captured_string(&mut self, value: ValueId) {
        self.string_paths.captured.insert(value);
    }

    /// The loop whose header parameters, exit parameters and entry values
    /// are given, in the order of its carried names, is being translated.
    pub(super) fn open_string_loop(
        &mut self,
        head: Vec<ValueId>,
        exit: Vec<ValueId>,
        entries: Vec<ValueId>,
    ) {
        self.string_paths.parameters.extend(head.iter().cloned());
        self.string_paths.parameters.extend(exit.iter().cloned());
        self.string_paths.open.push(LoopStrings {
            head,
            exit,
            entries,
            back_edges: Vec::new(),
            breaks: Vec::new(),
        });
    }

    /// The innermost loop receives a back edge passing `args` to the
    /// parameters of its header.
    pub(super) fn note_string_back_edge(&mut self, args: Vec<ValueId>) {
        self.string_paths
            .open
            .last_mut()
            .expect("a loop is being translated")
            .back_edges
            .push(args);
    }

    /// The innermost loop receives a `break` passing `args` to the
    /// parameters of its exit.
    pub(super) fn note_string_break(&mut self, args: Vec<ValueId>) {
        self.string_paths
            .open
            .last_mut()
            .expect("a loop is being translated")
            .breaks
            .push(args);
    }

    /// The innermost loop ended.
    pub(super) fn close_string_loop(&mut self) {
        let loop_strings = self
            .string_paths
            .open
            .pop()
            .expect("a loop is being translated");
        self.string_paths.closed.push(loop_strings);
    }

    /// A use of a string service on a box (AZ-0359): `result` is defined by
    /// the service `form` names on the box; whether the box is a string box
    /// on every path is decided when the function is built.
    pub(super) fn note_string_service(&mut self, result: ValueId, form: ServiceForm, span: Span) {
        self.string_paths
            .services
            .push(ServiceUse { result, form, span });
    }

    /// The concatenation of a string with a box ([`Builder::string_concatenation`]),
    /// its two operand boxes and the span of the `+`: whether the string
    /// analysis proves each box a string box on every edge of the function is
    /// decided when the function is built (AZ-0324).
    pub(super) fn note_string_concatenation(
        &mut self,
        lhs: ValueId,
        rhs: ValueId,
        result: ValueId,
        span: Span,
    ) {
        self.string_paths.concatenations.push(Concatenation {
            lhs,
            rhs,
            result,
            span,
        });
    }

    /// The argument `value` of the call `what`, a box the parameter `number`
    /// of which is annotated `str`: whether the string analysis proves it a
    /// string box on every edge of the function is decided when the function
    /// is built (AZ-0324).
    pub(super) fn note_string_argument(
        &mut self,
        value: ValueId,
        number: usize,
        what: &str,
        span: Span,
    ) {
        self.string_paths.arguments.push(Argument {
            value,
            number,
            what: what.to_owned(),
            span,
        });
    }

    /// Rule 6, once the function is built: every parameter of every loop is
    /// proved or not, from its entry and its back edges, and every use of one
    /// that waited is answered. The proof of a parameter may read the proof
    /// of another, or its own through the value a back edge passes: every
    /// parameter is assumed one, and a contradiction withdraws it, as the
    /// string plan does for a block. The concatenations with a box and the
    /// box arguments of parameters annotated `str` are answered next, by the
    /// string plan of the function ([`StringPaths::refuse_unproven_boxes`]).
    pub(super) fn refuse_unproven_string_uses(&mut self) -> Result<(), Outside> {
        let mut paths = std::mem::take(&mut self.string_paths);
        let result = paths.resolve(self);
        self.string_paths = paths;
        result
    }
}

impl StringPaths {
    fn resolve(&mut self, builder: &mut Builder<'_>) -> Result<(), Outside> {
        let _settled = self.resolve_loops(builder)?;
        // The string services on a box take their kind test before the
        // concatenations are decided, since the result of a dynamic index is
        // a string box no longer (AZ-0359).
        self.dynamic_services(builder)?;
        self.refuse_unproven_boxes(builder)
    }

    fn resolve_loops(&mut self, builder: &Builder<'_>) -> Result<HashMap<ValueId, bool>, Outside> {
        let mut settled: HashMap<ValueId, bool> = HashMap::new();
        for loopy in &self.closed {
            for value in loopy.head.iter().chain(&loopy.exit) {
                settled.insert(value.clone(), true);
            }
        }
        let mut changed = true;
        while changed {
            changed = false;
            for loopy in &self.closed {
                for index in 0..loopy.head.len() {
                    let head = self.proof(builder, &loopy.entries[index], Some(&settled))
                        == Proof::Yes
                        && loopy.back_edges.iter().all(|args| {
                            self.proof(builder, &args[index], Some(&settled)) == Proof::Yes
                        });
                    let exit = head
                        && loopy.breaks.iter().all(|args| {
                            self.proof(builder, &args[index], Some(&settled)) == Proof::Yes
                        });
                    for (value, proved) in [(&loopy.head[index], head), (&loopy.exit[index], exit)]
                    {
                        if proved {
                            continue;
                        }
                        if let Some(settled) = settled.get_mut(value)
                            && *settled
                        {
                            *settled = false;
                            changed = true;
                        }
                    }
                }
            }
        }
        for string_use in &self.uses {
            if self.proof(builder, &string_use.value, Some(&settled)) != Proof::Yes {
                return Err(Outside::new(&string_use.message, string_use.span));
            }
        }
        self.uses.clear();
        Ok(settled)
    }

    /// The string services on a box, once the function is built (AZ-0359):
    /// a box the string plan of the Typed IR proves a string box on every
    /// path, and that no two-kind binding loads, keeps its service; every
    /// other takes the dynamic form of its service
    /// ([`Builder::dynamic_service`]). The plan alone decides: a merged value
    /// the translation marks built because one arm is a string is not proved
    /// when another arm gives another kind.
    fn dynamic_services(&mut self, builder: &mut Builder<'_>) -> Result<(), Outside> {
        let dynamic = self.unproved_services(builder);
        for r#use in &dynamic {
            builder.dynamic_service(r#use)?;
        }
        Ok(())
    }

    /// The uses of a string service whose box the string plan of the
    /// function, computed on the blocks as they are, does not prove a string
    /// box. The blocks are lent to the analysis and given back.
    fn unproved_services(&self, builder: &mut Builder<'_>) -> Vec<ServiceUse> {
        if self.services.is_empty() {
            return Vec::new();
        }
        // The parameters of the function: every typed value its blocks do
        // not define (as `refuse_unproven_boxes` reads them).
        let defined: HashSet<&ValueId> = builder
            .blocks
            .iter()
            .flat_map(|block| {
                block.params.iter().map(|param| &param.name).chain(
                    block
                        .instrs
                        .iter()
                        .filter_map(|instruction| instruction.result.as_ref()),
                )
            })
            .collect();
        let params: Vec<Param> = builder
            .types
            .iter()
            .filter(|(value, _)| !defined.contains(value))
            .map(|(name, ty)| Param {
                name: name.clone(),
                ty: ty.clone(),
            })
            .collect();
        let blocks = std::mem::take(&mut builder.blocks);
        let mut function = Function {
            name: FnName::new(builder.function.clone()),
            params,
            result: Type::None,
            loc: None,
            slots: Vec::new(),
            blocks,
        };
        let plan = string_plan(&function);
        let dynamic = {
            let boxes = Boxes::of(builder, &function, &plan, &self.concatenations);
            self.services
                .iter()
                .filter(|r#use| {
                    let operand = r#use.form.operand();
                    builder.union_loads.contains(operand)
                        || boxes.proof(operand, &mut HashSet::new()) != Proof::Yes
                })
                .cloned()
                .collect::<Vec<_>>()
        };
        builder.blocks = std::mem::take(&mut function.blocks);
        dynamic
    }

    /// The concatenations with a box and the box arguments of parameters
    /// annotated `str`, once the function is built (AZ-0324, AZ-0343): the
    /// string plan of the Typed IR of the function decides each box, the
    /// analysis the verifier and the lowering run
    /// ([`azro_ir::strings::string_plan`]). A concatenation with one operand
    /// the plan proves and one it decides unproved takes its dynamic form
    /// ([`Builder::dynamic_concatenation`]); with two unproved operands it is
    /// refused by name. A box argument the plan does not prove, that the
    /// facts of the module the translation holds do not prove either, refuses
    /// the function by name, at the construct and naming the box. The blocks
    /// of the function are lent to the analysis and given back before the
    /// dynamic forms are built.
    fn refuse_unproven_boxes(&self, builder: &mut Builder<'_>) -> Result<(), Outside> {
        if self.concatenations.is_empty() && self.arguments.is_empty() {
            return Ok(());
        }
        // The parameters of the function: every typed value its blocks do
        // not define, since the analysis reads the type of a parameter from
        // its list and a `str` parameter is boxed where it is used.
        let defined: HashSet<&ValueId> = builder
            .blocks
            .iter()
            .flat_map(|block| {
                block.params.iter().map(|param| &param.name).chain(
                    block
                        .instrs
                        .iter()
                        .filter_map(|instruction| instruction.result.as_ref()),
                )
            })
            .collect();
        let params: Vec<Param> = builder
            .types
            .iter()
            .filter(|(value, _)| !defined.contains(value))
            .map(|(name, ty)| Param {
                name: name.clone(),
                ty: ty.clone(),
            })
            .collect();
        let blocks = std::mem::take(&mut builder.blocks);
        let function = Function {
            name: FnName::new(builder.function.clone()),
            params,
            result: Type::None,
            loc: None,
            slots: Vec::new(),
            blocks,
        };
        let plan = string_plan(&function);
        let boxes = Boxes::of(builder, &function, &plan, &self.concatenations);
        let result = boxes.decide(&self.concatenations, &self.arguments);
        // A concatenation whose operands the plan does not both prove is the
        // arithmetic of R12 (AZ-0359): its result is a string box on no path.
        let unproved: Vec<ValueId> = self
            .concatenations
            .iter()
            .filter(|concatenation| {
                !(boxes.proof(&concatenation.lhs, &mut HashSet::new()) == Proof::Yes
                    && boxes.proof(&concatenation.rhs, &mut HashSet::new()) == Proof::Yes)
            })
            .map(|concatenation| concatenation.result.clone())
            .collect();
        builder.blocks = function.blocks;
        let dynamic = result?;
        for result in unproved {
            builder.built_strings.remove(&result);
        }
        // The dynamic form of each concatenation with an unproved operand
        // (AZ-0343), on the blocks the analysis read.
        for (concatenation, unproved) in &dynamic {
            builder.dynamic_concatenation(concatenation, *unproved)?;
        }
        Ok(())
    }
}

/// The side of the operand of a concatenation.
impl Unproved {
    /// The operand on this side of the two, the other one beside it.
    fn split<'v>(self, lhs: &'v ValueId, rhs: &'v ValueId) -> (&'v ValueId, &'v ValueId) {
        match self {
            Self::Left => (lhs, rhs),
            Self::Right => (rhs, lhs),
        }
    }
}

impl Builder<'_> {
    /// The dynamic form of the concatenation `concatenation` (AZ-0343; the
    /// plan of the dynamic values, D2 and D3), whose unproved operand is on
    /// the side `unproved`: the function is built and the string analysis has
    /// decided that operand. The block that holds the `dyn.binop AZOP_ADD`
    /// keeps its instructions before the addition, then tests the kind byte
    /// of the unproved box for `AZVK_STR_STATIC` and for `AZVK_STR` and ends
    /// with a `br` on the `bor` of the two tests: its string edge reaches a
    /// new block whose one parameter receives the box and which holds the
    /// addition, on that parameter, and the rest of the former block; its
    /// other edge reaches a new block that ends with `raise.type AZOP_ADD`
    /// on the two operands. The operands were evaluated before, each once.
    /// The string analysis proves the parameter of the string arm on that
    /// edge (its rule 3), so the addition is a concatenation R18 lowers and
    /// whose handle the plan of the releases frees on every exit; the result
    /// keeps its value and its type, so nothing after it changes. The two
    /// new blocks are appended: the `ret` the former block held is in the
    /// string arm, and the final values of the parameters at that return
    /// (`at_return`) follow it.
    fn dynamic_concatenation(
        &mut self,
        concatenation: &Concatenation,
        unproved: Unproved,
    ) -> Result<(), Outside> {
        let is_the_addition = |instruction: &Instruction| {
            instruction.result.as_ref() == Some(&concatenation.result)
                && matches!(instruction.op, Op::DynBinop { .. })
        };
        let Some(index) = self
            .blocks
            .iter()
            .position(|block| block.instrs.iter().any(is_the_addition))
        else {
            return Err(Outside::new(
                "a concatenation the translation built is not in the function: an internal error \
                 of the translation",
                concatenation.span,
            ));
        };
        let block = &mut self.blocks[index];
        let at = block
            .instrs
            .iter()
            .position(is_the_addition)
            .expect("the block holds the addition");
        let mut addition = block.instrs[at].clone();
        let loc = addition.loc;
        let rest = block.instrs.split_off(at);
        debug_assert!(rest.first().is_some_and(is_the_addition));
        let Op::DynBinop { lhs, rhs, .. } = &mut addition.op else {
            return Err(Outside::new(
                "a concatenation the translation built is not a `dyn.binop`: an internal error of \
                 the translation",
                concatenation.span,
            ));
        };
        let (tested, _) = unproved.split(lhs, rhs);
        let tested = tested.clone();
        let (left, right) = (lhs.clone(), rhs.clone());
        // The string arm reads the tested box through its parameter.
        let parameter = self.fresh_value("t");
        self.types.insert(parameter.clone(), Type::Dynamic);
        match unproved {
            Unproved::Left => *lhs = parameter.clone(),
            Unproved::Right => *rhs = parameter.clone(),
        }
        let string_arm = self.fresh_label();
        let raise_arm = self.fresh_label();
        let mut tests = Vec::with_capacity(3);
        for kind in [Kind::StrStatic, Kind::Str] {
            let test = self.fresh_value("t");
            self.types.insert(test.clone(), Type::Bool);
            tests.push(Instruction {
                result: Some(test.clone()),
                ty: Some(Type::Bool),
                op: Op::KindTest {
                    operand: tested.clone(),
                    kind,
                },
                loc,
            });
            if kind == Kind::Str {
                let either = self.fresh_value("t");
                self.types.insert(either.clone(), Type::Bool);
                let condition = Instruction {
                    result: Some(either.clone()),
                    ty: Some(Type::Bool),
                    op: Op::Binary {
                        op: BinaryOp::BOr,
                        lhs: tests[0].result.clone().expect("the first test"),
                        rhs: test,
                    },
                    loc,
                };
                tests.push(condition);
            }
        }
        let block = &mut self.blocks[index];
        let former = std::mem::replace(
            &mut block.term,
            Terminator::Br {
                cond: tests[2].result.clone().expect("the condition"),
                then_edge: Edge {
                    target: string_arm.clone(),
                    args: vec![tested.clone()],
                },
                else_edge: Edge {
                    target: raise_arm.clone(),
                    args: Vec::new(),
                },
                loc,
            },
        );
        block.instrs.extend(tests);
        // The former terminator, a `ret` perhaps, ends the string arm now.
        if matches!(former, Terminator::Ret { .. })
            && let Some(values) = self.at_return.remove(&index)
        {
            self.at_return.insert(self.blocks.len(), values);
        }
        let mut instrs = Vec::with_capacity(rest.len());
        instrs.push(addition);
        instrs.extend(rest.into_iter().skip(1));
        self.blocks.push(Block {
            label: string_arm,
            params: vec![Param {
                name: parameter,
                ty: Type::Dynamic,
            }],
            instrs,
            term: former,
        });
        self.blocks.push(Block {
            label: raise_arm,
            params: Vec::new(),
            instrs: Vec::new(),
            term: Terminator::RaiseType {
                op: OperatorCode::Add,
                lhs: left,
                rhs: Some(right),
                loc,
            },
        });
        Ok(())
    }
}

/// The string kind tests of `tested` (AZ-0359): two `kind.test`, for
/// `AZVK_STR_STATIC` and for `AZVK_STR`, and their `bor`; the `bor` ends the
/// vector.
fn string_tests(builder: &mut Builder<'_>, tested: &ValueId, at: &Instruction) -> Vec<Instruction> {
    let loc = at.loc;
    let mut tests = Vec::with_capacity(3);
    for kind in [Kind::StrStatic, Kind::Str] {
        let test = builder.fresh_value("t");
        builder.types.insert(test.clone(), Type::Bool);
        tests.push(Instruction {
            result: Some(test.clone()),
            ty: Some(Type::Bool),
            op: Op::KindTest {
                operand: tested.clone(),
                kind,
            },
            loc,
        });
        if kind == Kind::Str {
            let either = builder.fresh_value("t");
            builder.types.insert(either.clone(), Type::Bool);
            tests.push(Instruction {
                result: Some(either.clone()),
                ty: Some(Type::Bool),
                op: Op::Binary {
                    op: BinaryOp::BOr,
                    lhs: tests[0].result.clone().expect("the first test"),
                    rhs: test,
                },
                loc,
            });
        }
    }
    tests
}

impl Builder<'_> {
    /// The dynamic form of a use of a string service on a box the function
    /// does not prove a string box (AZ-0359; the decision (B-78)). `len` and
    /// the index: the block that holds the service keeps its instructions
    /// before it, then tests the kind byte of the box and branches; the string
    /// edge reaches a block whose parameter receives the box and which holds
    /// the service on that parameter, the other edge a block that holds the
    /// rule of a box of unstated kind on the box (`list.len`, which refuses a
    /// box that is no list; `list.get`, which the lowering dispatches by
    /// kind); both jump to a new block whose parameter keeps the name of the
    /// result and which holds the rest of the former block. The comparison:
    /// the string arm holds the row on the parameter and the rest of the
    /// block, the other arm is `raise.type` with the operands in the order of
    /// the source. The repetition: the `str.repeat` is replaced, where it
    /// stands, by `dyn.binop AZOP_MUL` on the two boxes. A method of a string
    /// on a box the function does not prove: the string arm holds the method's
    /// service on the parameter, the other arm `instance.call` on the box,
    /// which R50 answers with the error 19 on a box of another kind.
    fn dynamic_service(&mut self, r#use: &ServiceUse) -> Result<(), Outside> {
        let internal = |what: &str| Outside::new(what, r#use.span);
        let Some((index, at)) = self.blocks.iter().enumerate().find_map(|(index, block)| {
            block
                .instrs
                .iter()
                .position(|instruction| instruction.result.as_ref() == Some(&r#use.result))
                .map(|at| (index, at))
        }) else {
            return Err(internal(
                "a string service the translation built is not in the function: an internal error \
                 of the translation",
            ));
        };
        let former = self.blocks[index].instrs[at].clone();
        let loc = former.loc;
        let tested = r#use.form.operand().clone();
        let tests = string_tests(self, &tested, &former);
        match &r#use.form {
            ServiceForm::Repeat {
                string,
                count,
                count_is_lhs,
            } => {
                let (count, boxed) = self.box_of(count, Type::Dynamic, r#use.span);
                let (lhs, rhs) = if *count_is_lhs {
                    (count, string.clone())
                } else {
                    (string.clone(), count)
                };
                let block = &mut self.blocks[index];
                block.instrs.insert(at, boxed);
                let instruction = &mut block.instrs[at + 1];
                instruction.op = Op::DynBinop {
                    op: OperatorCode::Mul,
                    lhs,
                    rhs,
                };
                instruction.ty = Some(Type::Dynamic);
                self.built_strings.remove(&r#use.result);
                return Ok(());
            }
            ServiceForm::Compare {
                code,
                lhs,
                rhs,
                unproved,
            } => {
                let mut row = former;
                let Op::Binary { lhs: l, rhs: r, .. } = &mut row.op else {
                    return Err(internal("a comparison the translation built is not a row"));
                };
                let rest = self.blocks[index].instrs.split_off(at);
                debug_assert!(rest[0].result.as_ref() == Some(&r#use.result));
                let parameter = self.fresh_value("t");
                self.types.insert(parameter.clone(), Type::Dynamic);
                match unproved {
                    Unproved::Left => *l = parameter.clone(),
                    Unproved::Right => *r = parameter.clone(),
                }
                let string_arm = self.fresh_label();
                let raise_arm = self.fresh_label();
                let terminator = std::mem::replace(
                    &mut self.blocks[index].term,
                    Terminator::Br {
                        cond: tests[2].result.clone().expect("the condition"),
                        then_edge: Edge {
                            target: string_arm.clone(),
                            args: vec![tested.clone()],
                        },
                        else_edge: Edge {
                            target: raise_arm.clone(),
                            args: Vec::new(),
                        },
                        loc,
                    },
                );
                self.blocks[index].instrs.extend(tests);
                if matches!(terminator, Terminator::Ret { .. })
                    && let Some(values) = self.at_return.remove(&index)
                {
                    self.at_return.insert(self.blocks.len(), values);
                }
                let mut instrs = Vec::with_capacity(rest.len());
                instrs.push(row);
                instrs.extend(rest.into_iter().skip(1));
                self.blocks.push(Block {
                    label: string_arm,
                    params: vec![Param {
                        name: parameter,
                        ty: Type::Dynamic,
                    }],
                    instrs,
                    term: terminator,
                });
                self.blocks.push(Block {
                    label: raise_arm,
                    params: Vec::new(),
                    instrs: Vec::new(),
                    term: Terminator::RaiseType {
                        op: *code,
                        lhs: lhs.clone(),
                        rhs: Some(rhs.clone()),
                        loc,
                    },
                });
                return Ok(());
            }
            ServiceForm::Len { .. } | ServiceForm::Index { .. } | ServiceForm::Method { .. } => {}
        }
        let ty = self.type_of(&r#use.result);
        let rest = self.blocks[index].instrs.split_off(at);
        debug_assert!(rest[0].result.as_ref() == Some(&r#use.result));
        let parameter = self.fresh_value("t");
        self.types.insert(parameter.clone(), Type::Dynamic);
        let string_arm = self.fresh_label();
        let other_arm = self.fresh_label();
        let join = self.fresh_label();
        let terminator = std::mem::replace(
            &mut self.blocks[index].term,
            Terminator::Br {
                cond: tests[2].result.clone().expect("the condition"),
                then_edge: Edge {
                    target: string_arm.clone(),
                    args: vec![tested.clone()],
                },
                else_edge: Edge {
                    target: other_arm.clone(),
                    args: Vec::new(),
                },
                loc,
            },
        );
        self.blocks[index].instrs.extend(tests);
        // An arm: the instruction `op` defines a fresh value of the type of
        // the result, and jumps to the join with it.
        let arm = |builder: &mut Self, label: Label, params: Vec<Param>, op: Op| {
            let value = builder.fresh_value("t");
            builder.types.insert(value.clone(), ty.clone());
            let jumped = value.clone();
            builder.blocks.push(Block {
                label,
                params,
                instrs: vec![Instruction {
                    result: Some(value),
                    ty: Some(ty.clone()),
                    op,
                    loc,
                }],
                term: Terminator::Jump {
                    target: join.clone(),
                    args: vec![jumped],
                    loc,
                },
            });
        };
        match &r#use.form {
            // A method of a string: the string
            // arm holds the method's service on the parameter; the other arm
            // holds `instance.call` on the box with the name of the method
            // and its arguments, which R50 answers with the error 19 on a
            // box of another kind. A result the translation types `int` or
            // `bool` (`find`, `contains`) is unboxed from the box the method
            // of an instance answered: R16 tests its kind.
            ServiceForm::Method { name, args, .. } => {
                let on_parameter = r#use.form.method_service(&parameter);
                arm(
                    self,
                    string_arm,
                    vec![Param {
                        name: parameter,
                        ty: Type::Dynamic,
                    }],
                    on_parameter,
                );
                let called = self.fresh_value("t");
                self.types.insert(called.clone(), Type::Dynamic);
                let on_box = Op::InstanceCall {
                    instance: tested.clone(),
                    name: (*name).to_owned(),
                    args: args.clone(),
                };
                if matches!(ty, Type::Int | Type::Bool) {
                    let value = self.fresh_value("t");
                    self.types.insert(value.clone(), ty.clone());
                    let jumped = value.clone();
                    self.blocks.push(Block {
                        label: other_arm,
                        params: Vec::new(),
                        instrs: vec![
                            Instruction {
                                result: Some(called.clone()),
                                ty: Some(Type::Dynamic),
                                op: on_box,
                                loc,
                            },
                            Instruction {
                                result: Some(value),
                                ty: Some(ty.clone()),
                                op: Op::Unbox { operand: called },
                                loc,
                            },
                        ],
                        term: Terminator::Jump {
                            target: join.clone(),
                            args: vec![jumped],
                            loc,
                        },
                    });
                } else {
                    arm(self, other_arm, Vec::new(), on_box);
                }
            }
            ServiceForm::Len { string } => {
                let on_parameter = Op::StrLen {
                    string: parameter.clone(),
                };
                arm(
                    self,
                    string_arm,
                    vec![Param {
                        name: parameter,
                        ty: Type::Dynamic,
                    }],
                    on_parameter,
                );
                arm(
                    self,
                    other_arm,
                    Vec::new(),
                    Op::ListLen {
                        list: string.clone(),
                    },
                );
            }
            ServiceForm::Index { string, index } => {
                let on_parameter = Op::StrGet {
                    string: parameter.clone(),
                    index: index.clone(),
                };
                arm(
                    self,
                    string_arm,
                    vec![Param {
                        name: parameter,
                        ty: Type::Dynamic,
                    }],
                    on_parameter,
                );
                arm(
                    self,
                    other_arm,
                    Vec::new(),
                    Op::ListGet {
                        list: string.clone(),
                        index: index.clone(),
                    },
                );
            }
            _ => unreachable!("the other forms returned"),
        }
        // The join: its parameter keeps the name of the result, so the rest
        // of the former block reads it. The `ret` the former block held, and
        // the final values of the parameters at that return (`at_return`),
        // are in the join now.
        if matches!(terminator, Terminator::Ret { .. })
            && let Some(values) = self.at_return.remove(&index)
        {
            self.at_return.insert(self.blocks.len(), values);
        }
        self.blocks.push(Block {
            label: join,
            params: vec![Param {
                name: r#use.result.clone(),
                ty,
            }],
            instrs: rest.into_iter().skip(1).collect(),
            term: terminator,
        });
        // The result is a string box on the string arm alone, and a list on
        // it alone (`split`): the other arm may answer the method of an
        // instance.
        self.built_strings.remove(&r#use.result);
        self.lists.remove(&r#use.result);
        Ok(())
    }
}

/// The string plan of the function under construction with what the
/// translation holds in place of the facts of the module (rules 6 and 9).
struct Boxes<'f, 'b, 'a> {
    builder: &'b Builder<'a>,
    function: &'f Function,
    plan: &'f StringPlan<'f>,
    /// The results of the calls whose result is a box: whether the callee
    /// returns a string box on every exit is a fact of the module, which the
    /// analysis of the function alone does not hold. The first pass leaves
    /// them undecided ([`Boxes::proof`]); the second pass
    /// ([`refuse_unproven_call_results`]) decides them.
    calls: HashSet<&'f ValueId>,
    /// The results of the concatenations the translation noted: each is a
    /// string box once built, proved or dynamic (AZ-0343), so a concatenation
    /// of it with another string needs no kind test of its own.
    noted: HashSet<&'f ValueId>,
}

impl<'f, 'b, 'a> Boxes<'f, 'b, 'a> {
    /// The plan `plan` of `function` under construction, with the call
    /// results and the noted concatenations of its blocks.
    fn of(
        builder: &'b Builder<'a>,
        function: &'f Function,
        plan: &'f StringPlan<'f>,
        concatenations: &[Concatenation],
    ) -> Self {
        Self {
            builder,
            function,
            plan,
            calls: function
                .blocks
                .iter()
                .flat_map(|block| &block.instrs)
                .filter_map(|instruction| match &instruction.op {
                    Op::Call { .. }
                        if matches!(instruction.ty, Some(Type::Dynamic | Type::Union(_))) =>
                    {
                        instruction.result.as_ref()
                    }
                    _ => None,
                })
                .collect(),
            noted: concatenations
                .iter()
                .filter_map(|concatenation| {
                    function
                        .blocks
                        .iter()
                        .flat_map(|block| &block.instrs)
                        .find(|instruction| {
                            instruction.result.as_ref() == Some(&concatenation.result)
                        })
                        .and_then(|instruction| instruction.result.as_ref())
                })
                .collect(),
        }
    }

    /// Decides each concatenation and refuses the first argument that is
    /// decided unproved (AZ-0324). A concatenation with one operand proved
    /// and one decided unproved is returned with the side of the unproved
    /// operand, for its dynamic form (AZ-0343); one with two unproved
    /// operands is refused by name; one with an operand the function alone
    /// cannot decide (the result of a call, or a value that depends on one)
    /// is left as it is, for the second pass to decide on the module.
    fn decide<'c>(
        &self,
        concatenations: &'c [Concatenation],
        arguments: &[Argument],
    ) -> Result<Vec<(&'c Concatenation, Unproved)>, Outside> {
        let mut assumed = HashSet::new();
        let mut dynamic = Vec::new();
        for concatenation in concatenations {
            let left = self.proof(&concatenation.lhs, &mut assumed);
            let right = self.proof(&concatenation.rhs, &mut assumed);
            match (left, right) {
                (Proof::Yes, Proof::No) => dynamic.push((concatenation, Unproved::Right)),
                (Proof::No, Proof::Yes) => dynamic.push((concatenation, Unproved::Left)),
                // Two operands the plan proves no string box (`x + x` on a
                // two-kind binding since AZ-0359) are the arithmetic of R12:
                // the addition stays on the two boxes and its result is a
                // string box on no path (`refuse_unproven_boxes` withdraws it
                // from the built strings).
                (Proof::No, Proof::No) => continue,
                (Proof::No, _) => {
                    return Err(Outside::new(
                        &UNPROVEN_OPERAND
                            .replace("{side}", "left")
                            .replace("{defined}", &self.defined(&concatenation.lhs)),
                        concatenation.span,
                    ));
                }
                (_, Proof::No) => {
                    return Err(Outside::new(
                        &UNPROVEN_OPERAND
                            .replace("{side}", "right")
                            .replace("{defined}", &self.defined(&concatenation.rhs)),
                        concatenation.span,
                    ));
                }
                _ => {}
            }
        }
        for argument in arguments {
            if self.proof(&argument.value, &mut assumed) == Proof::No {
                return Err(Outside::new(
                    &UNPROVEN_ARGUMENT
                        .replace("{number}", &argument.number.to_string())
                        .replace("{what}", &argument.what)
                        .replace("{defined}", &self.defined(&argument.value)),
                    argument.span,
                ));
            }
        }
        Ok(dynamic)
    }

    /// Whether the string analysis proves the box `value` a string box on
    /// every edge of the function: `Yes` when the plan proves it, or when it
    /// is the box of a module-level binding that holds a string; `Unknown`
    /// when it is the result of a call, or when it depends on one and on no
    /// unproved value (rule 2 and rule 3, decided here as the plan decides
    /// them); `No` otherwise. A parameter of a block is decided by its edges
    /// as the rule 3 of the analysis does, a `str` value an edge passes being
    /// a string box on its edge. `assumed` holds the values being decided:
    /// a loop header receives its own parameter back through its back edge,
    /// and the concatenation of a parameter reaches it again.
    fn proof(&self, value: &ValueId, assumed: &mut HashSet<ValueId>) -> Proof {
        // A two-kind binding loads a box that may hold an `int`: the module
        // proves nothing of it (AZ-0359).
        if self.plan.is_string_box(value)
            || (self.builder.loaded_strings.contains(value)
                && !self.builder.union_loads.contains(value))
        {
            return Proof::Yes;
        }
        if self.calls.contains(value) || !assumed.insert(value.clone()) {
            return Proof::Unknown;
        }
        let proof = self.decided(value, assumed);
        assumed.remove(value);
        proof
    }

    /// What the rules 2 and 3 make of the box `value` the plan does not
    /// prove: the conjunction of the operands of the concatenation that
    /// defines it, or the conjunction of the values the edges into its block
    /// pass its parameter; a box nothing proves is `No`.
    fn decided(&self, value: &ValueId, assumed: &mut HashSet<ValueId>) -> Proof {
        for instruction in self.function.blocks.iter().flat_map(|block| &block.instrs) {
            let Op::DynBinop {
                op: OperatorCode::Add,
                lhs,
                rhs,
            } = &instruction.op
            else {
                continue;
            };
            if instruction.result.as_ref() == Some(value) {
                let (left, right) = (self.proof(lhs, assumed), self.proof(rhs, assumed));
                // A concatenation the translation noted with a string the
                // analysis proves beside one other operand is a string box
                // once built: proved, or dynamic on its string arm (AZ-0343).
                if self.noted.contains(value)
                    && matches!(
                        (left, right),
                        (Proof::Yes, Proof::Yes)
                            | (Proof::Yes, Proof::No)
                            | (Proof::No, Proof::Yes)
                    )
                {
                    return Proof::Yes;
                }
                return conjunction(left, right);
            }
        }
        let Some((block, position)) =
            self.function
                .blocks
                .iter()
                .enumerate()
                .find_map(|(index, block)| {
                    block
                        .params
                        .iter()
                        .position(|param| param.name == *value)
                        .map(|position| (index, position))
                })
        else {
            return Proof::No;
        };
        let edges = edges_into(self.function, &self.function.blocks[block].label);
        let mut proof = if edges.is_empty() {
            Proof::No
        } else {
            Proof::Yes
        };
        for (_, args) in edges {
            match args.get(position) {
                Some(arg) if self.builder.type_of(arg) == Type::Str => {}
                Some(arg) => proof = conjunction(proof, self.proof(arg, assumed)),
                // An edge that passes no argument for the parameter passes it
                // none.
                None => proof = Proof::No,
            }
            if proof == Proof::No {
                break;
            }
        }
        proof
    }

    /// What defines the box `value` and where, as a refusal names it: the row
    /// of its instruction and the position of that row, the block whose
    /// parameter it is and an edge that reaches the block with a value that
    /// is not a string box, or a parameter of the function.
    fn defined(&self, value: &ValueId) -> String {
        for instruction in self.function.blocks.iter().flat_map(|block| &block.instrs) {
            if instruction.result.as_ref() != Some(value) {
                continue;
            }
            let text = azro_ir::printer::print_instruction(instruction);
            let row = text
                .trim_start()
                .split_once(" = ")
                .map_or(text.as_str(), |(_, rest)| rest)
                .split(" -> ")
                .next()
                .unwrap_or("")
                .split(' ')
                .next()
                .unwrap_or("");
            return format!(
                "defined by `{row}` at {}:{}",
                instruction.loc.line, instruction.loc.column
            );
        }
        let Some(block) = self
            .function
            .blocks
            .iter()
            .find(|block| block.params.iter().any(|param| param.name == *value))
        else {
            return "defined by a parameter of the function".to_owned();
        };
        let label = block.label.as_str();
        let position = block
            .params
            .iter()
            .position(|param| param.name == *value)
            .expect("the parameter is one of the block");
        let edges = edges_into(self.function, &block.label);
        if edges.is_empty() {
            return format!("defined by the parameter of block {label}, which no edge reaches");
        }
        for (from, args) in &edges {
            if let Some(arg) = args.get(position)
                && self.builder.type_of(arg) != Type::Str
                && self.proof(arg, &mut HashSet::new()) == Proof::No
            {
                return format!(
                    "defined by the parameter of block {label}, which an edge from block {from} \
                     reaches with a value that is not a string box"
                );
            }
        }
        format!("defined by the parameter of block {label}")
    }
}

/// The edges into the block `target` of `function`: the label of the block
/// each leaves and the arguments it passes.
fn edges_into<'f>(function: &'f Function, target: &Label) -> Vec<(&'f str, &'f [ValueId])> {
    function
        .blocks
        .iter()
        .flat_map(|block| match &block.term {
            Terminator::Jump {
                target: to, args, ..
            } if to == target => vec![(block.label.as_str(), args.as_slice())],
            Terminator::Br {
                then_edge,
                else_edge,
                ..
            } => [then_edge, else_edge]
                .into_iter()
                .filter(|edge| &edge.target == target)
                .map(|edge| (block.label.as_str(), edge.args.as_slice()))
                .collect(),
            _ => Vec::new(),
        })
        .collect()
}

/// The two refusals of AZ-0324 decided for the result of a call (AZ-0336):
/// the second pass, which `translate_plain` runs on the Typed IR of the module
/// once every function of the module is translated. The first pass, over each
/// function at its end ([`Builder::refuse_unproven_string_uses`]), decides
/// every form the function alone decides and leaves a call result undecided,
/// since whether its callee returns a string box on every exit is a fact of
/// the module (the rule 6 of `azro_ir::strings`). The plans of the module
/// ([`ModuleStrings`]) hold that fact, as they do for the verifier and for the
/// lowering: a form whose box is the result of a call is admitted when the
/// callee returns a string box on every exit, and refused by name otherwise,
/// at the call whose result is the box, in the function that holds the form,
/// with the text of the first pass naming the call at its position. At most
/// one refusal per function: the first form of the function in the order of
/// its blocks.
///
/// The pass reads the Typed IR alone, as the lowering does, so it decides the
/// forms of every function of the module, the lifted ones included, and a call
/// result at its use alone: a call result that reaches its use through a
/// merge or a loop parameter is left to the verifier and to the lowering. A
/// callee of another unit is a declaration, whose body is not read: its `str`
/// result is a `str` value, which the forms take as the lowering boxes it,
/// and its `dynamic` result is a string box on no exit. `lines` gives the
/// byte the position of a call names. The two guards of the lowering stay.
pub(crate) fn refuse_unproven_call_results(
    module: &Module,
    lines: &Lines,
) -> Vec<TranslationDiagnostic> {
    let plans = ModuleStrings::new(module);
    module
        .functions
        .iter()
        .filter_map(|function| {
            let (message, call) = unproved_call_result(module, function, plans.plan(function))?;
            let loc = call.loc;
            let offset = lines.offset(loc.line as usize, loc.column as usize);
            Some(TranslationDiagnostic {
                function: function.name.as_str().to_owned(),
                span: Span::new(offset, offset),
                line: loc.line,
                column: loc.column,
                message,
            })
        })
        .collect()
}

/// The first form of `function` whose box is the result of a call the plan
/// `plan` of the module does not prove a string box: the text of its refusal
/// and the call. The forms are read from the Typed IR as the lowering reads
/// them: a `dyn.binop AZOP_ADD` whose operand is a call result, and a `call`
/// whose argument, at a parameter annotated `str`, is a call result. A call
/// whose result is `str` is no box and is no form.
fn unproved_call_result<'f>(
    module: &Module,
    function: &'f Function,
    plan: &StringPlan<'_>,
) -> Option<(String, &'f Instruction)> {
    // The results of the calls whose result is a box, each with the row
    // that defines it.
    let calls: HashMap<&ValueId, &Instruction> = function
        .blocks
        .iter()
        .flat_map(|block| &block.instrs)
        .filter(|instruction| {
            matches!(&instruction.op, Op::Call { .. })
                && matches!(instruction.ty, Some(Type::Dynamic | Type::Union(_)))
        })
        .filter_map(|instruction| {
            instruction
                .result
                .as_ref()
                .map(|result| (result, instruction))
        })
        .collect();
    // The call whose result `value` is, when the plan of the module does not
    // prove it a string box: the callee returns another value on an exit.
    let unproved = |value: &ValueId| {
        calls
            .get(value)
            .copied()
            .filter(|_| !plan.is_string_box(value))
    };
    for instruction in function.blocks.iter().flat_map(|block| &block.instrs) {
        match &instruction.op {
            Op::DynBinop {
                op: OperatorCode::Add,
                lhs,
                rhs,
            } => {
                // The dynamic concatenation has one operand the string
                // analysis proves (AZ-0343); an addition of two operands
                // neither of which it proves is the arithmetic of R12
                // (AZ-0354), not a concatenation: a call result is a box
                // there, as any box is.
                if !(plan.is_string_box(lhs) || plan.is_string_box(rhs)) {
                    continue;
                }
                for (side, operand) in [("left", lhs), ("right", rhs)] {
                    if let Some(call) = unproved(operand) {
                        let message = UNPROVEN_OPERAND
                            .replace("{side}", side)
                            .replace("{defined}", &defined_by_a_call(call));
                        return Some((message, call));
                    }
                }
            }
            Op::Call { callee, args, .. } => {
                let Some(callee) = module
                    .functions
                    .iter()
                    .find(|defined| defined.name.as_str() == callee.as_str())
                else {
                    continue;
                };
                for (position, argument) in args.iter().enumerate() {
                    if callee
                        .params
                        .get(position)
                        .is_some_and(|param| param.ty == Type::Str)
                        && let Some(call) = unproved(argument)
                    {
                        let message = UNPROVEN_ARGUMENT
                            .replace("{number}", &(position + 1).to_string())
                            .replace("{what}", &call_named(callee))
                            .replace("{defined}", &defined_by_a_call(call));
                        return Some((message, call));
                    }
                }
            }
            _ => {}
        }
    }
    None
}

/// What defines a box that is the result of a call and where, as a refusal
/// names it: the row of the call and the position of that row.
fn defined_by_a_call(call: &Instruction) -> String {
    format!("defined by `call` at {}:{}", call.loc.line, call.loc.column)
}

/// How the refusal of the second pass names the call of `callee`, which reads
/// the Typed IR alone: a function of the module by the name the IR gives it,
/// the name the source gives a function of the file; a declaration carries the
/// symbol of its function in its unit and no name the source gives the call
/// at this position, so it is named as a function of another unit.
fn call_named(callee: &Function) -> String {
    if callee.blocks.is_empty() {
        "a function of another unit".to_owned()
    } else {
        format!("`{}`", callee.name.as_str())
    }
}
