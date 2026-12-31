//! The lowering refuses a managed instruction inside a function published as
//! `mem explicit` (AZ-0145; VERIFY-43, C2; the decision (226) of the
//! Director: the call path of an explicit program does no work of the
//! collector). The translation refuses by name (E-MEM-MANAGED) every
//! construct of the domain that builds or reads a managed object, so no
//! translated module holds one in a published function. The lowering refuses
//! it too, as it refuses a `mem.*` instruction in a function without a
//! publication: the purity of `mem explicit` does not rest on a check in
//! each emitter of the translation alone, and an emitter admitted without
//! that check cannot open the path silently.
//!
//! The modules are built by hand with the structures of the Typed IR: no
//! translated program has the shape under test. Without LLVM, each module
//! passes the verifier of the Typed IR and its publication builds a plan;
//! with the `llvm23-1` feature, the lowering refuses it, naming the
//! instruction and its point, and admits the same instruction in an
//! ordinary function beside the explicit one. The test of the refusal
//! checks every form and collects its failures: a red reports each form
//! the lowering admits or refuses otherwise than expected.

use azro_codegen::release_plan;
use azro_ir::verify::verify_module;
use azro_ir::{
    Block, FnName, Function, Instruction, Module as IrModule, Op, OperatorCode, Param, SourceLoc,
    Terminator, Type, ValueId,
};
use azro_ownership::{Analysis, Position};
use azro_verify_pipeline::{ExplicitFunction, IrPoint};

/// A managed instruction, as an emitter that does not check the explicit
/// domain would build it: the concatenation of two strings (`dyn.binop`, the
/// service R18), the five list forms (R23 to R27) and a `call` whose result
/// is a box (VERIFY-49, F3).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Form {
    Concatenation,
    New,
    Len,
    Get,
    Set,
    Append,
    Call,
}

const FORMS: [Form; 7] = [
    Form::Concatenation,
    Form::New,
    Form::Len,
    Form::Get,
    Form::Set,
    Form::Append,
    Form::Call,
];

impl Form {
    /// The form of `op`, when `op` is a managed instruction.
    fn of(op: &Op) -> Option<Self> {
        match op {
            Op::DynBinop { .. } => Some(Self::Concatenation),
            Op::ListNew { .. } => Some(Self::New),
            Op::ListLen { .. } => Some(Self::Len),
            Op::ListGet { .. } => Some(Self::Get),
            Op::ListSet { .. } => Some(Self::Set),
            Op::ListAppend { .. } => Some(Self::Append),
            Op::Call { .. } => Some(Self::Call),
            _ => None,
        }
    }

    /// The name of the instruction, as the printer of the IR writes it.
    fn name(self) -> &'static str {
        match self {
            Self::Concatenation => "dyn.binop",
            Self::New => "list.new",
            Self::Len => "list.len",
            Self::Get => "list.get",
            Self::Set => "list.set",
            Self::Append => "list.append",
            Self::Call => "call",
        }
    }
}

/// Whether `op` is an instruction of the explicit memory domain.
fn is_explicit(op: &Op) -> bool {
    matches!(
        op,
        Op::MemBlockAlloc { .. }
            | Op::MemBlockBorrow { .. }
            | Op::MemBlockRead { .. }
            | Op::MemBlockRelease { .. }
    )
}

/// A function under construction: one block `entry`, filled in order; a
/// raising instruction gives it an `err` block at the end.
struct Hand {
    function: Function,
    next: u32,
    raising: bool,
}

impl Hand {
    /// `fn @name() -> none`, with an empty block `entry`.
    fn new(name: &str) -> Self {
        Self {
            function: Function {
                name: FnName::new(name.to_owned()),
                params: Vec::new(),
                result: Type::None,
                loc: Some(SourceLoc::new(1, 1)),
                slots: Vec::new(),
                blocks: vec![Block {
                    label: azro_ir::Label::new("entry".to_owned()),
                    params: Vec::new(),
                    instrs: Vec::new(),
                    term: Terminator::Ret {
                        value: None,
                        loc: SourceLoc::new(3, 1),
                    },
                }],
            },
            next: 1,
            raising: false,
        }
    }

    /// Appends an instruction whose row defines a value of type `ty`.
    fn define(&mut self, op: Op, ty: Type) -> ValueId {
        let result = ValueId::new(self.next.to_string());
        self.next += 1;
        self.raising |= Form::of(&op).is_some();
        self.function.blocks[0].instrs.push(Instruction {
            result: Some(result.clone()),
            ty: Some(ty),
            op,
            loc: SourceLoc::new(2, 5),
        });
        result
    }

    /// Appends an instruction whose row defines nothing.
    fn statement(&mut self, op: Op) {
        self.raising |= Form::of(&op).is_some();
        self.function.blocks[0].instrs.push(Instruction {
            result: None,
            ty: None,
            op,
            loc: SourceLoc::new(2, 5),
        });
    }

    /// The function: its block ends on `ret`, and a function that raises
    /// gets its `err` block (V6).
    fn finish(mut self) -> Function {
        if self.raising {
            self.function.blocks.push(Block {
                label: azro_ir::Label::new("err".to_owned()),
                params: Vec::new(),
                instrs: Vec::new(),
                term: Terminator::RetErr,
            });
        }
        self.function
    }
}

fn integer(hand: &mut Hand, number: i64) -> ValueId {
    hand.define(Op::ConstInt(number), Type::Int)
}

/// A string literal boxed to `dynamic`, as the translation boxes an operand
/// of the concatenation.
fn boxed_string(hand: &mut Hand, text: &str) -> ValueId {
    let literal = hand.define(Op::ConstStr(text.to_owned()), Type::Str);
    hand.define(Op::Box { operand: literal }, Type::Dynamic)
}

/// The list operand of the list forms: a box, which the service reads as a
/// list at run time (the translation admits a box of another kind there).
fn list_operand(hand: &mut Hand) -> ValueId {
    let one = integer(hand, 1);
    hand.define(Op::Box { operand: one }, Type::Dynamic)
}

/// The function `name` holding the one managed instruction of `form`.
fn holding(name: &str, form: Form) -> Function {
    let mut hand = Hand::new(name);
    match form {
        Form::Concatenation => {
            let left = boxed_string(&mut hand, "a");
            let right = boxed_string(&mut hand, "b");
            hand.define(
                Op::DynBinop {
                    op: OperatorCode::Add,
                    lhs: left,
                    rhs: right,
                },
                Type::Dynamic,
            );
        }
        Form::New => {
            let element = list_operand(&mut hand);
            hand.define(
                Op::ListNew {
                    elements: vec![element],
                },
                Type::Dynamic,
            );
        }
        Form::Len => {
            let list = list_operand(&mut hand);
            hand.define(Op::ListLen { list }, Type::Int);
        }
        Form::Get => {
            let list = list_operand(&mut hand);
            let index = integer(&mut hand, 0);
            hand.define(Op::ListGet { list, index }, Type::Dynamic);
        }
        Form::Set => {
            let list = list_operand(&mut hand);
            let index = integer(&mut hand, 0);
            let value = list_operand(&mut hand);
            hand.statement(Op::ListSet { list, index, value });
        }
        Form::Append => {
            let list = list_operand(&mut hand);
            let value = list_operand(&mut hand);
            hand.statement(Op::ListAppend { list, value });
        }
        Form::Call => {
            let list = list_operand(&mut hand);
            hand.define(
                Op::Call {
                    callee: FnName::new(CALLEE.to_owned()),
                    args: vec![list],
                    catch: None,
                },
                Type::Dynamic,
            );
        }
    }
    hand.finish()
}

/// The name of the callee of the call form.
const CALLEE: &str = "build";

/// The callee of the call form: `fn @build(xs: dynamic) -> dynamic`, which
/// returns the box it receives: an ordinary function that no table publishes
/// and that holds no managed instruction.
fn callee() -> Function {
    let mut hand = Hand::new(CALLEE);
    let parameter = ValueId::new("xs.p".to_owned());
    hand.function.params.push(Param {
        name: parameter.clone(),
        ty: Type::Dynamic,
    });
    hand.function.result = Type::Dynamic;
    hand.function.blocks[0].term = Terminator::Ret {
        value: Some(parameter),
        loc: SourceLoc::new(3, 1),
    };
    hand.finish()
}

/// The function `name` holding the one managed instruction of `form`, and its
/// module: the callee of the call stands beside the function, which no table
/// publishes.
fn module_holding(name: &str, form: Form) -> (Function, IrModule) {
    let function = holding(name, form);
    let mut functions = Vec::new();
    if form == Form::Call {
        functions.push(callee());
    }
    functions.push(function.clone());
    (function, module(functions))
}

/// A module of `functions`, without slots.
fn module(functions: Vec<Function>) -> IrModule {
    IrModule {
        classes: Vec::new(),
        name: "hand".to_owned(),
        slots: Vec::new(),
        functions,
    }
}

/// The publication of `function` in the ownership tables, as the analysis
/// publishes a body that declares no owner: no site, no cleanup and no flag;
/// the end of the function is the entry of the terminator of its block.
fn publication(function: &Function) -> ExplicitFunction {
    ExplicitFunction {
        name: function.name.as_str().to_owned(),
        analysis: Analysis::default(),
        statements: Vec::new(),
        end: IrPoint {
            block: "entry".to_owned(),
            index: function.blocks[0].instrs.len(),
        },
        end_position: Position::new(3, 1),
        owners: Vec::new(),
    }
}

/// The instructions of the entry block of `function`, with their index.
fn entry_instructions(function: &Function) -> Vec<(usize, &Instruction)> {
    function.blocks[0].instrs.iter().enumerate().collect()
}

/// The one instruction of `form` in the entry block of `function`, with its
/// index.
fn managed_instruction(function: &Function, form: Form) -> (usize, &Instruction) {
    let found: Vec<(usize, &Instruction)> = entry_instructions(function)
        .into_iter()
        .filter(|(_, instruction)| Form::of(&instruction.op) == Some(form))
        .collect();
    assert_eq!(found.len(), 1, "{form:?}: one instruction in {:?}", found);
    let (index, instruction) = found[0];
    (index, instruction)
}

/// The fixtures are well formed without LLVM: each function holds the one
/// managed instruction of its form and no instruction of the explicit
/// domain, passes the verifier of the Typed IR, and its publication builds
/// a plan that places no release.
#[test]
fn the_hand_built_modules_pass_the_verifier_and_build_a_plan() {
    for form in FORMS {
        let (function, ir) = module_holding("f", form);
        let (index, managed) = managed_instruction(&function, form);
        assert_eq!(
            index,
            function.blocks[0].instrs.len() - 1,
            "{form:?}: the managed instruction is the last of the block"
        );
        assert!(
            azro_ir::printer::print_instruction(managed).contains(form.name()),
            "{form:?}: the printer writes the name of the form"
        );
        assert!(
            !entry_instructions(&function)
                .iter()
                .any(|(_, instruction)| is_explicit(&instruction.op)),
            "{form:?}: no instruction of the explicit domain"
        );
        verify_module(&ir)
            .unwrap_or_else(|report| panic!("{form:?}: the verifier refuses: {report}"));
        let plan = release_plan::plan(&function, &publication(&function))
            .unwrap_or_else(|error| panic!("{form:?}: no plan: {error}"));
        assert!(plan.is_empty(), "{form:?}: the plan places no release");
    }
    // The function without a managed instruction: the control of the
    // lowering under LLVM.
    let clean = Hand::new("f").finish();
    verify_module(&module(vec![clean.clone()]))
        .unwrap_or_else(|report| panic!("the verifier refuses the control: {report}"));
    assert!(
        release_plan::plan(&clean, &publication(&clean))
            .expect("the plan of the control")
            .is_empty()
    );
}

/// Under LLVM 23.1: the lowering refuses the module and admits the controls.
#[cfg(feature = "llvm23-1")]
mod under_llvm {
    use std::collections::BTreeMap;

    use super::*;
    use azro_codegen::LoweringError;
    use azro_codegen::lower::{lower_module, lower_module_with_releases};
    use inkwell::context::Context;

    /// The ownership tables that publish `function` and nothing else.
    fn tables(function: &Function) -> BTreeMap<String, ExplicitFunction> {
        let mut tables = BTreeMap::new();
        tables.insert(function.name.as_str().to_owned(), publication(function));
        tables
    }

    /// The refusal of the one managed instruction of `form` inside the
    /// function the tables publish as explicit: `Ok` when the lowering
    /// refuses it as expected, `Err` with the reason it does not, so that
    /// every form is checked before the verdict of the test.
    fn checked_refusal(form: Form) -> Result<(), String> {
        let (function, ir) = module_holding("f", form);
        let (index, _) = managed_instruction(&function, form);
        let context = Context::create();
        let error = match lower_module_with_releases(&context, &ir, &tables(&function)) {
            Err(error) => error,
            Ok(module) => {
                // The services of the managed heap the lowering put on the
                // call path of the explicit function.
                let text = module.print_to_string();
                let text = text.to_string_lossy();
                let services: Vec<&str> = text
                    .lines()
                    .filter(|line| line.contains("call ") && line.contains("@azro_"))
                    .collect();
                return Err(format!(
                    "the lowering admits a managed instruction inside a function published as \
                     `mem explicit`: {services:?}"
                ));
            }
        };
        let LoweringError::Unsupported {
            position,
            instruction,
            reason,
        } = &error
        else {
            return Err(format!("not an unsupported instruction: {error:?}"));
        };
        let expected = format!("@f/entry/{index}");
        if position != &expected {
            return Err(format!("the position is {position:?}, not {expected:?}"));
        }
        if !(instruction.contains(form.name()) && instruction.contains('f')) {
            return Err(format!(
                "the instruction {instruction:?} names neither {:?} nor the function",
                form.name()
            ));
        }
        if !reason.contains("published as `mem explicit`") {
            return Err(format!("the reason {reason:?} does not name the rule"));
        }
        Ok(())
    }

    /// A managed instruction inside a function the tables publish as
    /// explicit is refused: an unsupported instruction at its point, whose
    /// text names the instruction and the function and whose reason names
    /// the rule. Every form is checked and the failures are collected: the
    /// red of one form does not hide the verdict on the others.
    #[test]
    fn a_managed_instruction_inside_a_published_explicit_function_is_refused() {
        let failures: Vec<String> = FORMS
            .into_iter()
            .filter_map(|form| {
                checked_refusal(form)
                    .err()
                    .map(|why| format!("{form:?}: {why}"))
            })
            .collect();
        assert!(
            failures.is_empty(),
            "{} of {} forms are not refused as expected:\n{}",
            failures.len(),
            FORMS.len(),
            failures.join("\n")
        );
    }

    /// The refusal is that of the explicit domain alone: the same functions
    /// lower without the tables, and lower beside an explicit function that
    /// holds no managed instruction; the explicit function lowers with its
    /// publication.
    #[test]
    fn a_managed_instruction_inside_an_ordinary_function_is_admitted() {
        for form in FORMS {
            let context = Context::create();
            let (_, ir) = module_holding("g", form);
            lower_module(&context, &ir)
                .unwrap_or_else(|error| panic!("{form:?}: an ordinary function lowers: {error}"));
        }
        let clean = Hand::new("f").finish();
        let context = Context::create();
        lower_module_with_releases(
            &context,
            &module(vec![clean.clone(), holding("g", Form::Concatenation)]),
            &tables(&clean),
        )
        .unwrap_or_else(|error| {
            panic!("an explicit function beside an ordinary one lowers: {error}")
        });
    }
}
