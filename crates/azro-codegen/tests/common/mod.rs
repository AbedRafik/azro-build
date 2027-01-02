//! The fixtures of the first AOT slice: the Typed IR of the corpus subset,
//! hand-built with the structures of `azro-ir` as the typed frontend will
//! build it for programs whose types it proves, with a small builder.
//!
//! Shared by the tests of `azro-codegen` in both configurations: without
//! LLVM every fixture must pass the structural verifier; with the
//! `llvm23-1` feature each one lowers, compiles, links and must reproduce
//! the recorded run of the program (the `.out` and `.status` files of
//! AZ-0013, or the recording of [`recorded_case`] for a fixture without a
//! file in the corpus).
//!
//! What the fixtures assume of the frontend, for the subset only: a binding
//! defined on every path is one SSA value per version (T16, no slot); a
//! module-level `fn` is called directly through `call` (the dynamic entry
//! and R13 of the open functions are outside the slice); a `bool` operand of
//! `and`, `or` flows into a `box` whose union has the members in the table
//! order; the smallest int is `-9223372036854775807 - 1`.

#![allow(dead_code)]

use std::fs;
use std::io::Read;
use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::thread;
use std::time::{Duration, Instant};

use azro_ir::{
    BinaryOp, Block, Edge, FnName, Function, Instruction, Label, Module, Op, OperatorCode, Param,
    SlotDecl, SourceLoc, Terminator, Type, UnaryOp, ValueId,
};

/// The location of every instruction of the fixtures: a 1-based line and
/// column (R3); runtime errors carry no position (ERR-7).
fn loc() -> SourceLoc {
    SourceLoc::new(1, 1)
}

fn value(n: u32) -> ValueId {
    ValueId::new(n.to_string())
}

/// A function under construction: the entry block first, then the blocks the
/// builder adds, each filled in order and ended by one terminator.
pub struct FnBuilder {
    function: Function,
    /// The index of the block being filled.
    current: usize,
    next_value: u32,
    /// Whether a block with parameters or a raising instruction exists.
    raising: bool,
    /// Whether the current block already has its terminator.
    terminated: bool,
}

impl FnBuilder {
    /// `fn @name(%p: T, ...) -> R`, with an empty entry block as the block
    /// under construction.
    pub fn new(name: &str, params: &[(&str, Type)], result: Type) -> Self {
        Self {
            function: Function {
                name: FnName::new(name.to_owned()),
                params: params
                    .iter()
                    .map(|(name, ty)| Param {
                        name: value_of(name),
                        ty: ty.clone(),
                    })
                    .collect(),
                result,
                loc: Some(loc()),
                slots: Vec::new(),
                blocks: vec![Block {
                    label: Label::new("entry".to_owned()),
                    params: Vec::new(),
                    instrs: Vec::new(),
                    term: Terminator::RetErr,
                }],
            },
            current: 0,
            next_value: 1,
            raising: false,
            terminated: false,
        }
    }

    fn next(&mut self) -> ValueId {
        let id = value(self.next_value);
        self.next_value += 1;
        id
    }

    fn instruction(&mut self, op: Op, result: Option<ValueId>, ty: Option<Type>) -> ValueId {
        assert!(!self.terminated, "no instruction follows a terminator (V3)");
        let result = result.unwrap_or_else(|| self.next());
        self.function.blocks[self.current].instrs.push(Instruction {
            result: Some(result.clone()),
            ty,
            op,
            loc: loc(),
        });
        result
    }

    /// Appends an instruction whose row has no result, such as `print`.
    fn instruction_no_result(&mut self, op: Op) {
        assert!(!self.terminated, "no instruction follows a terminator (V3)");
        self.function.blocks[self.current].instrs.push(Instruction {
            result: None,
            ty: None,
            op,
            loc: loc(),
        });
    }

    fn terminator(&mut self, term: Terminator) {
        assert!(
            !self.terminated,
            "a block ends with exactly one terminator (V3)"
        );
        self.function.blocks[self.current].term = term;
        self.terminated = true;
    }

    /// Appends a block with its parameters, makes it the block under
    /// construction and returns the value identifiers of its parameters. A
    /// parameter is named after its block and its local name, so that two
    /// blocks can use the same local name without defining a value twice (V4).
    pub fn block(&mut self, label: &str, params: &[(&str, Type)]) -> Vec<ValueId> {
        assert!(
            self.terminated,
            "the previous block must be terminated first"
        );
        let params = params
            .iter()
            .map(|(name, ty)| Param {
                name: value_of(&format!("{label}_{name}")),
                ty: ty.clone(),
            })
            .collect::<Vec<_>>();
        let ids = params.iter().map(|param| param.name.clone()).collect();
        self.function.blocks.push(Block {
            label: Label::new(label.to_owned()),
            params,
            instrs: Vec::new(),
            term: Terminator::RetErr,
        });
        self.current = self.function.blocks.len() - 1;
        self.terminated = false;
        ids
    }

    /// `%r = const.int N`.
    pub fn cint(&mut self, number: i64) -> ValueId {
        self.instruction(Op::ConstInt(number), None, None)
    }

    /// `%r = const.bool B`.
    pub fn cbool(&mut self, boolean: bool) -> ValueId {
        self.instruction(Op::ConstBool(boolean), None, None)
    }

    /// `%r = const.float X`.
    pub fn cfloat(&mut self, number: f64) -> ValueId {
        self.instruction(Op::ConstFloat(number), None, None)
    }

    /// `%r = const.none`: the null value, which the backend does not lower.
    pub fn cnone(&mut self) -> ValueId {
        self.instruction(Op::ConstNone, None, None)
    }

    /// `%r = const.str "<text>"`, without a written result type: the text is
    /// the slice of a literal the frontend folds (LANG-10), already in its
    /// final form.
    pub fn cstr(&mut self, text: &str) -> ValueId {
        self.instruction(Op::ConstStr(text.to_owned()), None, None)
    }

    /// `%r = <op> %a, %b` for a binary operation of two ints or two bools,
    /// without a written result type.
    pub fn binary(&mut self, op: BinaryOp, lhs: &ValueId, rhs: &ValueId) -> ValueId {
        self.binary_typed(op, lhs, rhs, None)
    }

    /// `%r = <op> %a, %b` or `%r = <op> %a, %b -> T` for a binary operation;
    /// `ipow` always writes its result type (R1). The rows whose Raises column
    /// is not `no` (TYPED_IR 4.7 and 4.8) mark the function as raising: the
    /// same rows the verifier applies for V6, which then requires the `err`
    /// block that `finish` adds.
    pub fn binary_typed(
        &mut self,
        op: BinaryOp,
        lhs: &ValueId,
        rhs: &ValueId,
        ty: Option<Type>,
    ) -> ValueId {
        let raising = matches!(
            op,
            BinaryOp::IShl
                | BinaryOp::IShr
                | BinaryOp::ITrueDiv
                | BinaryOp::IFloorDiv
                | BinaryOp::IMod
                | BinaryOp::FDiv
                | BinaryOp::FFloorDiv
                | BinaryOp::FMod
        );
        self.raising |= raising;
        self.instruction(
            Op::Binary {
                op,
                lhs: lhs.clone(),
                rhs: rhs.clone(),
            },
            None,
            ty,
        )
    }

    /// `%r = iadd %a, %b`.
    pub fn iadd(&mut self, lhs: &ValueId, rhs: &ValueId) -> ValueId {
        self.binary(BinaryOp::IAdd, lhs, rhs)
    }

    /// `%r = isub %a, %b`.
    pub fn isub(&mut self, lhs: &ValueId, rhs: &ValueId) -> ValueId {
        self.binary(BinaryOp::ISub, lhs, rhs)
    }

    /// `%r = imul %a, %b`.
    pub fn imul(&mut self, lhs: &ValueId, rhs: &ValueId) -> ValueId {
        self.binary(BinaryOp::IMul, lhs, rhs)
    }

    /// `%r = <op> %a` for a unary operation of 4.7 (`ineg`, `bnot`).
    pub fn unary(&mut self, op: UnaryOp, operand: &ValueId) -> ValueId {
        self.instruction(
            Op::Unary {
                op,
                operand: operand.clone(),
            },
            None,
            None,
        )
    }

    /// `%r = ineg %a`.
    pub fn ineg(&mut self, operand: &ValueId) -> ValueId {
        self.unary(UnaryOp::INeg, operand)
    }

    /// `%r = itrue_div`... no: `%r = ifloor_div %a, %b`.
    pub fn ifloor_div(&mut self, lhs: &ValueId, rhs: &ValueId) -> ValueId {
        self.binary(BinaryOp::IFloorDiv, lhs, rhs)
    }

    /// `%r = imod %a, %b`.
    pub fn imod(&mut self, lhs: &ValueId, rhs: &ValueId) -> ValueId {
        self.binary(BinaryOp::IMod, lhs, rhs)
    }

    /// `%r = truthy %a -> bool`.
    pub fn truthy(&mut self, operand: &ValueId) -> ValueId {
        self.instruction(
            Op::Truthy {
                operand: operand.clone(),
            },
            None,
            None,
        )
    }

    /// `%r = box %a -> T`.
    pub fn boxed(&mut self, operand: &ValueId, ty: Type) -> ValueId {
        self.instruction(
            Op::Box {
                operand: operand.clone(),
            },
            None,
            Some(ty),
        )
    }

    /// `print %v`.
    pub fn print(&mut self, operand: &ValueId) {
        self.raising = true;
        self.instruction_no_result(Op::Print {
            operand: operand.clone(),
        });
    }

    /// `%r = call @callee(%a, ...) -> T catch c`: a call whose error goes
    /// to the block `c` and stays pending there (AZ-0157).
    pub fn call_catch(
        &mut self,
        callee: &str,
        args: &[&ValueId],
        ty: Type,
        catch: &str,
    ) -> ValueId {
        self.raising = true;
        self.instruction(
            Op::Call {
                callee: FnName::new(callee.to_owned()),
                args: args.iter().map(|arg| (*arg).clone()).collect(),
                catch: Some(Label::from(catch)),
            },
            None,
            Some(ty),
        )
    }

    /// `%r = call @callee(%a, ...) -> T`.
    pub fn call(&mut self, callee: &str, args: &[&ValueId], ty: Type) -> ValueId {
        self.raising = true;
        self.instruction(
            Op::Call {
                callee: FnName::new(callee.to_owned()),
                args: args.iter().map(|arg| (*arg).clone()).collect(),
                catch: None,
            },
            None,
            Some(ty),
        )
    }

    /// `jump b(%a, ...)`.
    pub fn jump(&mut self, target: &str, args: &[&ValueId]) {
        self.terminator(Terminator::Jump {
            target: Label::new(target.to_owned()),
            args: args.iter().map(|arg| (*arg).clone()).collect(),
            loc: loc(),
        });
    }

    /// `br %c, b1(...), b2(...)`.
    pub fn br(
        &mut self,
        cond: &ValueId,
        then_edge: (&str, &[&ValueId]),
        else_edge: (&str, &[&ValueId]),
    ) {
        let edge = |(target, args): (&str, &[&ValueId])| Edge {
            target: Label::new(target.to_owned()),
            args: args.iter().map(|arg| (*arg).clone()).collect(),
        };
        self.terminator(Terminator::Br {
            cond: cond.clone(),
            then_edge: edge(then_edge),
            else_edge: edge(else_edge),
            loc: loc(),
        });
    }

    /// `%r = dyn.binop O %a, %b -> dynamic` (4.11): the function raises
    /// (V6). On two string boxes with `AZOP_ADD` it is the concatenation the
    /// lowering builds through R18 (AZ-0099, slice 3); any other arithmetic
    /// code is one call of R12 (AZ-0354).
    pub fn dyn_binop(&mut self, op: OperatorCode, lhs: &ValueId, rhs: &ValueId) -> ValueId {
        self.raising = true;
        self.instruction(
            Op::DynBinop {
                op,
                lhs: lhs.clone(),
                rhs: rhs.clone(),
            },
            None,
            Some(Type::Dynamic),
        )
    }

    /// `%r = dyn.binop O %a, %b -> bool` with a comparison code (AZ-0343):
    /// the function raises (V6). An order of two boxes is outside the slice:
    /// the lowering refuses it by name.
    pub fn dyn_compare(&mut self, op: OperatorCode, lhs: &ValueId, rhs: &ValueId) -> ValueId {
        self.raising = true;
        self.instruction(
            Op::DynBinop {
                op,
                lhs: lhs.clone(),
                rhs: rhs.clone(),
            },
            None,
            Some(Type::Bool),
        )
    }

    /// `a + b` on two `str` values, as the typed frontend builds it: each
    /// operand boxed to `dynamic`, then `dyn.binop AZOP_ADD` on the two
    /// boxes; the result is a `dynamic` that is the box `AZVK_STR` of the
    /// managed string.
    pub fn str_concat(&mut self, lhs: &ValueId, rhs: &ValueId) -> ValueId {
        let left = self.boxed(lhs, Type::Dynamic);
        let right = self.boxed(rhs, Type::Dynamic);
        self.str_add(&left, &right)
    }

    /// `a + b` on two boxes the lowering knows to be strings: a literal
    /// boxed to `dynamic`, or the result of a concatenation (already a box).
    pub fn str_add(&mut self, lhs: &ValueId, rhs: &ValueId) -> ValueId {
        self.dyn_binop(OperatorCode::Add, lhs, rhs)
    }

    /// `%l = list.new [%a, ...] -> dynamic` (AZ-0099, slice 4b): the function
    /// raises (V6). The result is the box `AZVK_LIST` of a handle the
    /// function releases on every exit, so it does not cross a boundary of
    /// function.
    pub fn list_new(&mut self, elements: &[&ValueId]) -> ValueId {
        self.raising = true;
        self.instruction(
            Op::ListNew {
                elements: elements.iter().map(|element| (*element).clone()).collect(),
            },
            None,
            Some(Type::Dynamic),
        )
    }

    /// `%t = tuple.new [%a, ...] -> dynamic` (AZ-0159): the function raises
    /// (V6). The result is the box `AZVK_TUPLE` of a handle the function
    /// releases on every exit.
    pub fn tuple_new(&mut self, elements: &[&ValueId]) -> ValueId {
        self.raising = true;
        self.instruction(
            Op::TupleNew {
                elements: elements.iter().map(|element| (*element).clone()).collect(),
            },
            None,
            Some(Type::Dynamic),
        )
    }

    /// `%e = list.get %l, %i -> dynamic`: the function raises (V6). The
    /// result is the box of the element, which may carry a handle.
    pub fn list_get(&mut self, list: &ValueId, index: &ValueId) -> ValueId {
        self.raising = true;
        self.instruction(
            Op::ListGet {
                list: list.clone(),
                index: index.clone(),
            },
            None,
            Some(Type::Dynamic),
        )
    }

    /// `%d = dict.new [%k, ...], [%v, ...] -> dynamic` (AZ-0099, slice 4d):
    /// the function raises (V6). The result is the box `AZVK_DICT` of a
    /// handle the function releases on every exit.
    pub fn dict_new(&mut self, keys: &[&ValueId], values: &[&ValueId]) -> ValueId {
        self.raising = true;
        self.instruction(
            Op::DictNew {
                keys: keys.iter().map(|key| (*key).clone()).collect(),
                values: values.iter().map(|value| (*value).clone()).collect(),
            },
            None,
            Some(Type::Dynamic),
        )
    }

    /// `%v = dict.get %d, %k -> dynamic` (AZ-0099, slice 4d): the function
    /// raises (V6). The result is the box of the value, which may carry a
    /// handle.
    pub fn dict_get(&mut self, dict: &ValueId, key: &ValueId) -> ValueId {
        self.raising = true;
        self.instruction(
            Op::DictGet {
                dict: dict.clone(),
                key: key.clone(),
            },
            None,
            Some(Type::Dynamic),
        )
    }

    /// `%n = dict.len %d -> int` (AZ-0099, slice 4d): the function raises.
    pub fn dict_len(&mut self, dict: &ValueId) -> ValueId {
        self.raising = true;
        self.instruction(Op::DictLen { dict: dict.clone() }, None, Some(Type::Int))
    }

    /// `dict.set %d, %k, %v` (AZ-0099, slice 4d): the function raises.
    pub fn dict_set(&mut self, dict: &ValueId, key: &ValueId, value: &ValueId) {
        self.raising = true;
        self.instruction(
            Op::DictSet {
                dict: dict.clone(),
                key: key.clone(),
                value: value.clone(),
            },
            None,
            None,
        );
    }

    /// `ret %v`, or `ret` when the function returns `none`.
    pub fn ret(&mut self, value: Option<&ValueId>) {
        self.terminator(Terminator::Ret {
            value: value.cloned(),
            loc: loc(),
        });
    }

    /// Ends the function: a function with a raising instruction or a
    /// `raise` terminator gets its `err` block with `ret_err` (V6).
    pub fn finish(mut self) -> Function {
        assert!(self.terminated, "the last block must be terminated");
        if self.raising {
            self.function.blocks.push(Block {
                label: Label::new("err".to_owned()),
                params: Vec::new(),
                instrs: Vec::new(),
                term: Terminator::RetErr,
            });
        }
        self.function
    }
}

fn value_of(name: &str) -> ValueId {
    ValueId::new(name.to_owned())
}

/// The smallest int, as the frontend writes it: `-9223372036854775807 - 1`.
pub fn smallest_int(f: &mut FnBuilder) -> ValueId {
    let base = f.cint(-9_223_372_036_854_775_807);
    let one = f.cint(1);
    f.isub(&base, &one)
}

/// The largest int literal.
pub const LARGEST_INT: i64 = 9_223_372_036_854_775_807;

/// A module of the fixtures: no slots, its functions.
pub fn module(name: &str, functions: Vec<Function>) -> Module {
    Module {
        classes: Vec::new(),
        name: name.to_owned(),
        slots: Vec::<SlotDecl>::new(),
        functions,
    }
}

impl FnBuilder {
    /// `? expr` for an int: box it and print it.
    pub fn print_int(&mut self, value: &ValueId) {
        let boxed = self.boxed(value, Type::Dynamic);
        self.print(&boxed);
    }

    /// `? expr` for a bool: box it and print it.
    pub fn print_bool(&mut self, value: &ValueId) {
        let boxed = self.boxed(value, Type::Dynamic);
        self.print(&boxed);
    }

    /// `? expr` for a float: box it and print it, inside one expression.
    pub fn print_float(&mut self, value: &ValueId) {
        let boxed = self.boxed(value, Type::Dynamic);
        self.print(&boxed);
    }

    /// `? expr` for a str: box it and print it, inside one expression.
    pub fn print_str(&mut self, value: &ValueId) {
        let boxed = self.boxed(value, Type::Dynamic);
        self.print(&boxed);
    }
}

/// The fixtures: one module per corpus case of the subset, in corpus order,
/// plus `print_value_kinds`, `slice_str_literal`, `float_modulo` and
/// `stack_overflow`, which have no corpus case (the program and the recorded
/// output of the first three are held by [`recorded_case`]; the expectation
/// of `stack_overflow` is the recorded error RET-6 of RUNTIME_ABI 10.3, X18,
/// [`STACK_OVERFLOW_ERROR`]).
pub fn fixtures() -> Vec<(&'static str, Module)> {
    vec![
        ("bindings_assign", bindings_assign()),
        ("fn_define_call", fn_define_call()),
        ("fn_recursion_depth_200", fn_recursion_depth_200()),
        ("fn_recursion_factorial", fn_recursion_factorial()),
        ("if_returns_from_function", if_returns_from_function()),
        ("int_arith_add_sub_mul", int_arith_add_sub_mul()),
        ("int_comparisons", int_comparisons()),
        ("int_div_by_zero", int_div_by_zero()),
        ("int_floor_division", int_floor_division()),
        ("int_limits", int_limits()),
        ("int_literals", int_literals()),
        (
            "int_min_floor_div_by_minus_one",
            int_min_floor_div_by_minus_one(),
        ),
        ("int_min_mod_by_minus_one", int_min_mod_by_minus_one()),
        ("int_mod_by_zero", int_mod_by_zero()),
        ("int_modulo", int_modulo()),
        (
            "int_min_true_div_by_minus_one",
            int_min_true_div_by_minus_one(),
        ),
        ("int_true_div_by_zero", int_true_div_by_zero()),
        ("int_true_division", int_true_division()),
        ("float_modulo", float_modulo()),
        ("int_negative_values", int_negative_values()),
        ("int_wrap_add", int_wrap_add()),
        ("int_wrap_mul", int_wrap_mul()),
        ("int_wrap_sub", int_wrap_sub()),
        ("logic_short_circuit", logic_short_circuit()),
        ("print_value_kinds", print_value_kinds()),
        ("slice_str_literal", slice_str_literal()),
        ("stack_overflow", stack_overflow()),
        ("while_break_continue", while_break_continue()),
        ("while_loop", while_loop()),
    ]
}

/// The module body of a fixture, with the result type `none`.
fn body() -> FnBuilder {
    FnBuilder::new("module", &[], Type::None)
}

/// `int_literals.az`: decimal literals print in decimal.
fn int_literals() -> Module {
    let mut f = body();
    for number in [0, 1, 7, 42, 1_000_000, 7, 1000, 1_000_000, LARGEST_INT] {
        let value = f.cint(number);
        f.print_int(&value);
    }
    f.ret(None);
    module("int_literals", vec![f.finish()])
}

/// `int_arith_add_sub_mul.az`: the tree of each expression, left operand
/// first (AR-13).
fn int_arith_add_sub_mul() -> Module {
    let mut f = body();
    for (lhs, op, rhs) in [
        (7, BinaryOp::IAdd, 5),
        (7, BinaryOp::ISub, 5),
        (7, BinaryOp::IMul, 5),
    ] {
        let l = f.cint(lhs);
        let r = f.cint(rhs);
        let sum = f.binary(op, &l, &r);
        f.print_int(&sum);
    }
    let three = f.cint(3);
    let neg3 = f.ineg(&three);
    let ten = f.cint(10);
    let sum = f.iadd(&neg3, &ten);
    f.print_int(&sum);
    let difference = f.isub(&three, &ten);
    f.print_int(&difference);
    let four = f.cint(4);
    let neg4 = f.ineg(&four);
    let product = f.imul(&neg3, &neg4);
    f.print_int(&product);
    let product = f.imul(&neg3, &four);
    f.print_int(&product);
    let two = f.cint(2);
    let product = f.imul(&three, &four);
    let sum = f.iadd(&two, &product);
    f.print_int(&sum);
    let sum = f.iadd(&two, &three);
    let product = f.imul(&sum, &four);
    f.print_int(&product);
    let hundred = f.cint(100);
    let twenty = f.cint(20);
    let five = f.cint(5);
    let difference = f.isub(&hundred, &twenty);
    let difference = f.isub(&difference, &five);
    f.print_int(&difference);
    let product = f.imul(&two, &three);
    let product = f.imul(&product, &four);
    f.print_int(&product);
    f.ret(None);
    module("int_arith_add_sub_mul", vec![f.finish()])
}

/// `int_negative_values.az`: unary minus wraps (AR-2).
fn int_negative_values() -> Module {
    let mut f = body();
    let one = f.cint(1);
    let neg = f.ineg(&one);
    f.print_int(&neg);
    let forty_two = f.cint(42);
    let neg = f.ineg(&forty_two);
    f.print_int(&neg);
    let zero = f.cint(0);
    let neg = f.ineg(&zero);
    f.print_int(&neg);
    let three = f.cint(3);
    let neg3 = f.ineg(&three);
    let neg = f.ineg(&neg3);
    f.print_int(&neg);
    let neg = f.ineg(&neg3);
    f.print_int(&neg);
    let two = f.cint(2);
    let sum = f.iadd(&two, &three);
    let neg = f.ineg(&sum);
    f.print_int(&neg);
    let neg2 = f.ineg(&two);
    let product = f.imul(&neg2, &three);
    f.print_int(&product);
    let difference = f.isub(&two, &neg3);
    f.print_int(&difference);
    let difference = f.isub(&two, &neg3);
    f.print_int(&difference);
    f.ret(None);
    module("int_negative_values", vec![f.finish()])
}

/// `int_wrap_add.az`, `int_wrap_sub.az`, `int_wrap_mul.az`: `+ - *` wrap
/// modulo 2^64 at the limits (AR-1); `small` is one value of two versions.
fn wrap(fixture: &str, lines: fn(&mut FnBuilder, &ValueId, &ValueId)) -> Module {
    let mut f = body();
    let big = f.cint(LARGEST_INT);
    let small = smallest_int(&mut f);
    lines(&mut f, &big, &small);
    f.ret(None);
    module(fixture, vec![f.finish()])
}

fn int_wrap_add() -> Module {
    wrap("int_wrap_add", |f, big, small| {
        let one = f.cint(1);
        let sum = f.iadd(big, &one);
        f.print_int(&sum);
        let sum = f.iadd(big, big);
        f.print_int(&sum);
        let sum = f.iadd(small, small);
        f.print_int(&sum);
        let neg_one = f.cint(-1);
        let sum = f.iadd(small, &neg_one);
        f.print_int(&sum);
    })
}

fn int_wrap_sub() -> Module {
    wrap("int_wrap_sub", |f, big, small| {
        let one = f.cint(1);
        let difference = f.isub(small, &one);
        f.print_int(&difference);
        let difference = f.isub(small, big);
        f.print_int(&difference);
        let neg_one = f.cint(-1);
        let difference = f.isub(big, &neg_one);
        f.print_int(&difference);
        let zero = f.cint(0);
        let difference = f.isub(&zero, small);
        f.print_int(&difference);
    })
}

fn int_wrap_mul() -> Module {
    wrap("int_wrap_mul", |f, big, small| {
        let two = f.cint(2);
        let product = f.imul(big, &two);
        f.print_int(&product);
        let product = f.imul(big, big);
        f.print_int(&product);
        let neg_one = f.cint(-1);
        let product = f.imul(small, &neg_one);
        f.print_int(&product);
        let product = f.imul(small, &two);
        f.print_int(&product);
        let high_bit = f.cint(4_611_686_018_427_387_904);
        let product = f.imul(&high_bit, &two);
        f.print_int(&product);
    })
}

/// `int_limits.az`: the two limits, then comparisons on them (CMP-1, CMP-3).
fn int_limits() -> Module {
    let mut f = body();
    let big = f.cint(LARGEST_INT);
    let small = smallest_int(&mut f);
    f.print_int(&big);
    f.print_int(&small);
    let comparison = f.binary(BinaryOp::ILt, &small, &big);
    f.print_bool(&comparison);
    let comparison = f.binary(BinaryOp::IEq, &small, &small);
    f.print_bool(&comparison);
    let comparison = f.binary(BinaryOp::IGe, &big, &big);
    f.print_bool(&comparison);
    let comparison = f.binary(BinaryOp::INe, &small, &big);
    f.print_bool(&comparison);
    let zero = f.cint(0);
    let comparison = f.binary(BinaryOp::IGt, &big, &zero);
    f.print_bool(&comparison);
    let comparison = f.binary(BinaryOp::ILt, &small, &zero);
    f.print_bool(&comparison);
    f.ret(None);
    module("int_limits", vec![f.finish()])
}

/// `int_comparisons.az`: the six comparison operators, each a `bool`.
fn int_comparisons() -> Module {
    let mut f = body();
    let lines: [(i64, BinaryOp, i64); 13] = [
        (1, BinaryOp::IEq, 1),
        (1, BinaryOp::IEq, 2),
        (1, BinaryOp::INe, 2),
        (1, BinaryOp::INe, 1),
        (1, BinaryOp::ILt, 2),
        (2, BinaryOp::ILt, 1),
        (2, BinaryOp::ILe, 2),
        (3, BinaryOp::ILe, 2),
        (2, BinaryOp::IGt, 1),
        (1, BinaryOp::IGt, 2),
        (2, BinaryOp::IGe, 2),
        (1, BinaryOp::IGe, 2),
        (-1, BinaryOp::ILt, 0),
    ];
    for (lhs, op, rhs) in lines {
        let l = f.cint(lhs);
        let r = f.cint(rhs);
        let comparison = f.binary(op, &l, &r);
        f.print_bool(&comparison);
    }
    f.ret(None);
    module("int_comparisons", vec![f.finish()])
}

/// `int_floor_division.az`, `int_modulo.az`: R5 and R6 (AR-4, AR-5).
fn division(fixture: &str, op: BinaryOp) -> Module {
    let mut f = body();
    let lines: [(i64, i64); 6] = [(10, 3), (9, 3), (-7, 2), (7, -2), (-7, -2), (0, 5)];
    for (lhs, rhs) in lines {
        let l = f.cint(lhs);
        let r = f.cint(rhs);
        let quotient = f.binary(op, &l, &r);
        f.print_int(&quotient);
    }
    f.ret(None);
    module(fixture, vec![f.finish()])
}

fn int_floor_division() -> Module {
    division("int_floor_division", BinaryOp::IFloorDiv)
}

fn int_modulo() -> Module {
    division("int_modulo", BinaryOp::IMod)
}

/// `int_div_by_zero.az`: `? 1 // 0` ends the program on the error edge.
fn int_div_by_zero() -> Module {
    let mut f = body();
    let one = f.cint(1);
    let zero = f.cint(0);
    f.ifloor_div(&one, &zero);
    f.ret(None);
    module("int_div_by_zero", vec![f.finish()])
}

/// `int_mod_by_zero.az`: `? 1 % 0`.
fn int_mod_by_zero() -> Module {
    let mut f = body();
    let one = f.cint(1);
    let zero = f.cint(0);
    f.imod(&one, &zero);
    f.ret(None);
    module("int_mod_by_zero", vec![f.finish()])
}

/// `int_min_floor_div_by_minus_one.az`: R5 raises the overflow.
fn int_min_floor_div_by_minus_one() -> Module {
    let mut f = body();
    let small = smallest_int(&mut f);
    let neg_one = f.cint(-1);
    f.ifloor_div(&small, &neg_one);
    f.ret(None);
    module("int_min_floor_div_by_minus_one", vec![f.finish()])
}

/// `int_min_mod_by_minus_one.az`: R6 raises the overflow.
fn int_min_mod_by_minus_one() -> Module {
    let mut f = body();
    let small = smallest_int(&mut f);
    let neg_one = f.cint(-1);
    f.imod(&small, &neg_one);
    f.ret(None);
    module("int_min_mod_by_minus_one", vec![f.finish()])
}

/// `int_true_division.az`: `/` on two ints is `itrue_div`, one row per line,
/// and its result is a `float` that `?` boxes and prints.
fn int_true_division() -> Module {
    let mut f = body();
    let lines: [(i64, i64); 5] = [(10, 4), (10, 2), (7, 2), (-7, 2), (0, 3)];
    for (lhs, rhs) in lines {
        let l = f.cint(lhs);
        let r = f.cint(rhs);
        let quotient = f.binary(BinaryOp::ITrueDiv, &l, &r);
        f.print_float(&quotient);
    }
    f.ret(None);
    module("int_true_division", vec![f.finish()])
}

/// `int_true_div_by_zero.az`: `? 1 / 0` ends the program on the error edge.
fn int_true_div_by_zero() -> Module {
    let mut f = body();
    let one = f.cint(1);
    let zero = f.cint(0);
    f.binary(BinaryOp::ITrueDiv, &one, &zero);
    f.ret(None);
    module("int_true_div_by_zero", vec![f.finish()])
}

/// `int_min_true_div_by_minus_one.az`: the smallest int divided by -1 is the
/// double `9223372036854775808.0`, exactly representable.
fn int_min_true_div_by_minus_one() -> Module {
    let mut f = body();
    let small = smallest_int(&mut f);
    let neg_one = f.cint(-1);
    let quotient = f.binary(BinaryOp::ITrueDiv, &small, &neg_one);
    f.print_float(&quotient);
    f.ret(None);
    module("int_min_true_div_by_minus_one", vec![f.finish()])
}

/// The float operations of slice R1c: `x = 12 / 4` then `x %= 2` is an
/// `i2f` and an `fmod` (`3.0`, then `1.0`), and `7.5 / 2.5` is an `fdiv`
/// (`3.0`).
fn float_modulo() -> Module {
    let mut f = body();
    let twelve = f.cint(12);
    let four = f.cint(4);
    let quotient = f.binary(BinaryOp::ITrueDiv, &twelve, &four);
    f.print_float(&quotient);
    let two = f.cint(2);
    let two_float = f.unary(UnaryOp::I2F, &two);
    let remainder = f.binary(BinaryOp::FMod, &quotient, &two_float);
    f.print_float(&remainder);
    let l = f.cfloat(7.5);
    let r = f.cfloat(2.5);
    let divided = f.binary(BinaryOp::FDiv, &l, &r);
    f.print_float(&divided);
    f.ret(None);
    module("float_modulo", vec![f.finish()])
}

/// `bindings_assign.az`: a binding is one SSA value; a plain assignment
/// makes a new version (T16); `y = x` reads the same value.
fn bindings_assign() -> Module {
    let mut f = body();
    let x1 = f.cint(1);
    let y = x1.clone();
    let one = f.cint(1);
    let x2 = f.iadd(&x1, &one);
    f.print_int(&x2);
    f.print_int(&y);
    let total = f.cint(10);
    let five = f.cint(5);
    let total = f.iadd(&total, &five);
    let three = f.cint(3);
    let total = f.isub(&total, &three);
    let four = f.cint(4);
    let total = f.imul(&total, &four);
    f.print_int(&total);
    let a = f.cint(2);
    let b = f.cint(3);
    let product = f.imul(&a, &b);
    let c = f.iadd(&product, &a);
    f.print_int(&c);
    f.ret(None);
    module("bindings_assign", vec![f.finish()])
}

/// `fn_define_call.az`: two functions and direct calls of them.
fn fn_define_call() -> Module {
    let mut add = FnBuilder::new("add", &[("a", Type::Int), ("b", Type::Int)], Type::Int);
    let a = value_of("a");
    let b = value_of("b");
    let sum = add.iadd(&a, &b);
    add.ret(Some(&sum));
    let add = add.finish();

    let mut square = FnBuilder::new("square", &[("n", Type::Int)], Type::Int);
    let n = value_of("n");
    let product = square.imul(&n, &n);
    square.ret(Some(&product));
    let square = square.finish();

    let mut f = body();
    let two = f.cint(2);
    let three = f.cint(3);
    let sum = f.call("add", &[&two, &three], Type::Int);
    f.print_int(&sum);
    let seven = f.cint(7);
    let square_of_seven = f.call("square", &[&seven], Type::Int);
    f.print_int(&square_of_seven);
    let square_two = f.call("square", &[&two], Type::Int);
    let square_three = f.call("square", &[&three], Type::Int);
    let sum = f.call("add", &[&square_two, &square_three], Type::Int);
    f.print_int(&sum);
    let one = f.cint(1);
    let four = f.cint(4);
    let one_two = f.call("add", &[&one, &two], Type::Int);
    let three_four = f.call("add", &[&three, &four], Type::Int);
    let product = f.imul(&one_two, &three_four);
    f.print_int(&product);
    f.ret(None);
    module("fn_define_call", vec![add, square, f.finish()])
}

/// `fn_recursion_factorial.az`: `if` with a value through a block parameter.
fn fn_recursion_factorial() -> Module {
    let mut fact = FnBuilder::new("factorial", &[("n", Type::Int)], Type::Int);
    let n = value_of("n");
    let one = fact.cint(1);
    let condition = fact.binary(BinaryOp::ILe, &n, &one);
    fact.br(&condition, ("then", &[]), ("else", &[]));
    fact.block("then", &[]);
    fact.jump("end", &[&one]);
    fact.block("else", &[]);
    let one_again = fact.cint(1);
    let n_minus_one = fact.isub(&n, &one_again);
    let recursive = fact.call("factorial", &[&n_minus_one], Type::Int);
    let product = fact.imul(&n, &recursive);
    fact.jump("end", &[&product]);
    let end = fact.block("end", &[("v", Type::Int)]);
    fact.ret(Some(&end[0]));
    let fact = fact.finish();

    let mut f = body();
    for argument in [0, 1, 5, 10, 20] {
        let n = f.cint(argument);
        let factorial = f.call("factorial", &[&n], Type::Int);
        f.print_int(&factorial);
    }
    f.ret(None);
    module("fn_recursion_factorial", vec![fact, f.finish()])
}

/// `fn_recursion_depth_200.az`: direct and mutual recursion through `int`
/// and `bool` functions.
fn fn_recursion_depth_200() -> Module {
    let mut count_down = FnBuilder::new("count_down", &[("n", Type::Int)], Type::Int);
    let n = value_of("n");
    let zero = count_down.cint(0);
    let condition = count_down.binary(BinaryOp::IEq, &n, &zero);
    count_down.br(&condition, ("base", &[]), ("rec", &[]));
    count_down.block("base", &[]);
    count_down.ret(Some(&zero));
    count_down.block("rec", &[]);
    let one = count_down.cint(1);
    let n_minus_one = count_down.isub(&n, &one);
    let inner = count_down.call("count_down", &[&n_minus_one], Type::Int);
    let sum = count_down.iadd(&one, &inner);
    count_down.ret(Some(&sum));
    let count_down = count_down.finish();

    let mut is_even = FnBuilder::new("is_even", &[("n", Type::Int)], Type::Bool);
    let n = value_of("n");
    let zero = is_even.cint(0);
    let condition = is_even.binary(BinaryOp::IEq, &n, &zero);
    is_even.br(&condition, ("base", &[]), ("rec", &[]));
    is_even.block("base", &[]);
    let truth = is_even.cbool(true);
    is_even.ret(Some(&truth));
    is_even.block("rec", &[]);
    let one = is_even.cint(1);
    let n_minus_one = is_even.isub(&n, &one);
    let inner = is_even.call("is_odd", &[&n_minus_one], Type::Bool);
    is_even.ret(Some(&inner));
    let is_even = is_even.finish();

    let mut is_odd = FnBuilder::new("is_odd", &[("n", Type::Int)], Type::Bool);
    let n = value_of("n");
    let zero = is_odd.cint(0);
    let condition = is_odd.binary(BinaryOp::IEq, &n, &zero);
    is_odd.br(&condition, ("base", &[]), ("rec", &[]));
    is_odd.block("base", &[]);
    let falsehood = is_odd.cbool(false);
    is_odd.ret(Some(&falsehood));
    is_odd.block("rec", &[]);
    let one = is_odd.cint(1);
    let n_minus_one = is_odd.isub(&n, &one);
    let inner = is_odd.call("is_even", &[&n_minus_one], Type::Bool);
    is_odd.ret(Some(&inner));
    let is_odd = is_odd.finish();

    let mut f = body();
    let two_hundred = f.cint(200);
    let count = f.call("count_down", &[&two_hundred], Type::Int);
    f.print_int(&count);
    let two_hundred = f.cint(200);
    let even = f.call("is_even", &[&two_hundred], Type::Bool);
    f.print_bool(&even);
    let one_ninety_nine = f.cint(199);
    let odd = f.call("is_odd", &[&one_ninety_nine], Type::Bool);
    f.print_bool(&odd);
    f.ret(None);
    module(
        "fn_recursion_depth_200",
        vec![count_down, is_even, is_odd, f.finish()],
    )
}

/// `if_returns_from_function.az`: `if`, `elif`, `else` as a value; the
/// values of the branches are defined in the entry block.
fn if_returns_from_function() -> Module {
    let mut sign = FnBuilder::new("sign", &[("n", Type::Int)], Type::Int);
    let n = value_of("n");
    let zero = sign.cint(0);
    let one = sign.cint(1);
    let positive = sign.binary(BinaryOp::IGt, &n, &zero);
    sign.br(&positive, ("then", &[]), ("elif", &[]));
    sign.block("then", &[]);
    sign.jump("end", &[&one]);
    sign.block("elif", &[]);
    let negative = sign.binary(BinaryOp::ILt, &n, &zero);
    sign.br(&negative, ("negative", &[]), ("else", &[]));
    sign.block("negative", &[]);
    let neg_one = sign.ineg(&one);
    sign.jump("end", &[&neg_one]);
    sign.block("else", &[]);
    sign.jump("end", &[&zero]);
    let end = sign.block("end", &[("v", Type::Int)]);
    sign.ret(Some(&end[0]));
    let sign = sign.finish();

    let mut f = body();
    let five = f.cint(5);
    let sign_of = f.call("sign", &[&five], Type::Int);
    f.print_int(&sign_of);
    let neg_five = f.ineg(&five);
    let sign_of = f.call("sign", &[&neg_five], Type::Int);
    f.print_int(&sign_of);
    let zero = f.cint(0);
    let sign_of = f.call("sign", &[&zero], Type::Int);
    f.print_int(&sign_of);
    f.ret(None);
    module("if_returns_from_function", vec![sign, f.finish()])
}

/// `while_loop.az`: the loop head carries the loop's bindings as block
/// parameters.
fn while_loop() -> Module {
    let mut f = body();
    let zero = f.cint(0);
    f.jump("head", &[&zero, &zero]);
    let head = f.block("head", &[("i", Type::Int), ("total", Type::Int)]);
    let five = f.cint(5);
    let condition = f.binary(BinaryOp::ILt, &head[0], &five);
    f.br(&condition, ("body", &[]), ("exit", &[&head[0], &head[1]]));
    f.block("body", &[]);
    let one = f.cint(1);
    let total = f.iadd(&head[1], &head[0]);
    let i = f.iadd(&head[0], &one);
    f.jump("head", &[&i, &total]);
    let exit = f.block("exit", &[("i", Type::Int), ("total", Type::Int)]);
    f.print_int(&exit[0]);
    f.print_int(&exit[1]);
    f.ret(None);
    module("while_loop", vec![f.finish()])
}

/// `while_break_continue.az`: `continue` jumps to the head, `break` to the
/// exit, which receives `i` as a block parameter.
fn while_break_continue() -> Module {
    let mut f = body();
    let zero = f.cint(0);
    f.jump("head", &[&zero]);
    let head = f.block("head", &[("i", Type::Int)]);
    let one = f.cint(1);
    let i = f.iadd(&head[0], &one);
    let three = f.cint(3);
    let is_three = f.binary(BinaryOp::IEq, &i, &three);
    f.br(&is_three, ("head", &[&i]), ("after_continue", &[]));
    f.block("after_continue", &[]);
    let five = f.cint(5);
    let over = f.binary(BinaryOp::IGt, &i, &five);
    f.br(&over, ("exit", &[&i]), ("body", &[]));
    f.block("body", &[]);
    f.print_int(&i);
    f.jump("head", &[&i]);
    let exit = f.block("exit", &[("i", Type::Int)]);
    f.print_int(&exit[0]);
    f.ret(None);
    module("while_break_continue", vec![f.finish()])
}

/// `logic_short_circuit.az`: `and` and `or` as a truthiness test and a
/// branch; the result is the join of both sides, a `union(int, bool)` box,
/// passed to the end block as a parameter.
fn logic_short_circuit() -> Module {
    let mut f = body();
    let join = Type::Union(vec![Type::Int, Type::Bool]);
    let falsehood = f.cbool(false);
    let left = f.truthy(&falsehood);
    f.br(&left, ("right_and", &[]), ("short_and", &[]));
    f.block("short_and", &[]);
    let boxed_false = f.boxed(&falsehood, join.clone());
    f.jump("end_and", &[&boxed_false]);
    f.block("right_and", &[]);
    let one = f.cint(1);
    let zero = f.cint(0);
    let quotient = f.ifloor_div(&one, &zero);
    let boxed_quotient = f.boxed(&quotient, join.clone());
    f.jump("end_and", &[&boxed_quotient]);
    let end_and = f.block("end_and", &[("v_and", join.clone())]);
    f.print(&end_and[0]);
    f.jump("second", &[]);
    f.block("second", &[]);
    let truth = f.cbool(true);
    let one = f.cint(1);
    let zero = f.cint(0);
    let left = f.truthy(&truth);
    f.br(&left, ("short_or", &[]), ("right_or", &[]));
    f.block("short_or", &[]);
    let boxed_true = f.boxed(&truth, join.clone());
    f.jump("end_or", &[&boxed_true]);
    f.block("right_or", &[]);
    let quotient = f.ifloor_div(&one, &zero);
    let boxed_quotient = f.boxed(&quotient, join.clone());
    f.jump("end_or", &[&boxed_quotient]);
    let end_or = f.block("end_or", &[("v_or", join)]);
    f.print(&end_or[0]);
    f.ret(None);
    module("logic_short_circuit", vec![f.finish()])
}

/// `slice_str_literal.az`: a slice of a `str` literal with literal bounds is
/// one `const.str` once the frontend has folded it (LANG-10): `"héllo"[1:3]`
/// prints `él`, `"héllo"[-3:]` prints `llo`, `"héllo"[::-1]` prints `olléh`,
/// `"héllo"[:2:-1]` prints `ol` and `""[1:]` prints an empty line. The bytes
/// are in UTF-8: `él` is 3 bytes, `olléh` is 6 and the last literal is empty.
fn slice_str_literal() -> Module {
    let mut f = body();
    for text in ["él", "llo", "olléh", "ol", ""] {
        let value = f.cstr(text);
        f.print_str(&value);
    }
    f.ret(None);
    module("slice_str_literal", vec![f.finish()])
}

/// `print_value_kinds.az`: the print service of the ABI (`TYPED_IR.md`, 4.10;
/// `TYPE_MODEL.md`, T27 step 6) on a `str`, an int, a bool and a `float`.
/// `? "héllo"`, `? 42`, `? true`, `? 2.5` and `? 4.0` are each one `box` of
/// the value then one `print`, as the frontend emits them for a `?`
/// (`azro-verify-pipeline`, `translate.rs`). The two floats cover the rule
/// of the interpreter: `2.5` prints as it is written and a whole float gets
/// one fraction digit (`4.0`). The null value is the one value kind of the
/// slice (TYPE_MODEL T-1) the backend does not lower, so the fixture does
/// not print it. The bytes of `héllo` are in UTF-8: 6 bytes.
fn print_value_kinds() -> Module {
    let mut f = body();
    let text = f.cstr("héllo");
    f.print_str(&text);
    let number = f.cint(42);
    f.print_int(&number);
    let flag = f.cbool(true);
    f.print_bool(&flag);
    let fraction = f.cfloat(2.5);
    f.print_float(&fraction);
    let whole = f.cfloat(4.0);
    f.print_float(&whole);
    f.ret(None);
    module("print_value_kinds", vec![f.finish()])
}

/// `fn r(n) { r(n + 1) }; r(0)`: the call-depth bracket ends the program with
/// `stack overflow: max depth 1000` (RET-6; RUNTIME_ABI 10.3, X18).
fn stack_overflow() -> Module {
    let mut recurse = FnBuilder::new("r", &[("n", Type::Int)], Type::Int);
    let n = value_of("n");
    let one = recurse.cint(1);
    let n_plus_one = recurse.iadd(&n, &one);
    let inner = recurse.call("r", &[&n_plus_one], Type::Int);
    recurse.ret(Some(&inner));
    let recurse = recurse.finish();
    let mut f = body();
    let zero = f.cint(0);
    f.call("r", &[&zero], Type::Int);
    f.ret(None);
    module("stack_overflow", vec![recurse, f.finish()])
}

/// What a case expects, read from its `.status` file of the corpus.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Expectation {
    /// The program succeeds and prints exactly the `.out` file.
    Ok,
    /// The program fails: status 1 and its stderr contains the text.
    Error(String),
}

/// A corpus case of the subset.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Case {
    /// The base name of the case.
    pub name: String,
    /// The program, `<name>.az`.
    pub program: PathBuf,
    /// The exact standard output expected, without carriage returns.
    pub stdout: Vec<u8>,
    /// The outcome expected.
    pub expectation: Expectation,
}

/// A fixture whose case is not a file of the corpus (the corpus belongs to
/// `azro-cli`): the program the fixture stands for and its recorded standard
/// output, so that the differential tests compare the compiled program with
/// a recorded run as they do for a corpus case.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RecordedCase {
    /// The program, as `<name>.az` would hold it.
    pub program: &'static str,
    /// The exact standard output of `azroc run` on the program, which ends
    /// with status 0.
    pub stdout: &'static [u8],
}

/// `slice_str_literal.az`.
const SLICE_STR_LITERAL: &str = "# A slice of a `str` literal with literal bounds: one `const.str`.\n\
     ? \"héllo\"[1:3]\n\
     ? \"héllo\"[-3:]\n\
     ? \"héllo\"[::-1]\n\
     ? \"héllo\"[:2:-1]\n\
     ? \"\"[1:]\n";

/// `print_value_kinds.az`.
const PRINT_VALUE_KINDS: &str = "# The print service on a str, an int, a bool and a float.\n\
     ? \"héllo\"\n\
     ? 42\n\
     ? true\n\
     ? 2.5\n\
     ? 4.0\n";

/// `float_modulo.az` (slice R1c): the true division, the float modulo and the
/// float division, as the interpreter prints them.
const FLOAT_MODULO: &str = "# The float operations of the true division slice.\n\
     x = 12 / 4\n\
     ? x\n\
     x %= 2\n\
     ? x\n\
     ? 7.5 / 2.5\n";

/// The fixtures without a file in the corpus; `None` for every other name.
/// `stack_overflow` is not here: its program cannot be run live, and its
/// expectation is a constant of `differential.rs`.
pub fn recorded_case(name: &str) -> Option<RecordedCase> {
    match name {
        "print_value_kinds" => Some(RecordedCase {
            program: PRINT_VALUE_KINDS,
            stdout: b"h\xC3\xA9llo\n42\ntrue\n2.5\n4.0\n",
        }),
        "slice_str_literal" => Some(RecordedCase {
            program: SLICE_STR_LITERAL,
            stdout: b"\xC3\xA9l\nllo\noll\xC3\xA9h\nol\n\n",
        }),
        "float_modulo" => Some(RecordedCase {
            program: FLOAT_MODULO,
            stdout: b"3.0\n1.0\n3.0\n",
        }),
        _ => None,
    }
}

/// The recorded result of `fn r(n) { r(n + 1) }; r(0)` (SEMANTICS_SLICE0
/// RET-6; RUNTIME_ABI 10.3, X18): no corpus case exists. The runtime prints
/// it after `error: ` (R8) with the default maximum call depth
/// (`azro-runtime`, code 5).
pub const STACK_OVERFLOW_ERROR: &str = "stack overflow: max depth 1000";

/// The complete text of the error a `.status` file records, as the runtime
/// prints it after `error: ` (R8). A golden line is `error <text>`, and
/// `<text>` is the text of the error with the kind of its diagnostic, as the
/// retired interpreter printed it. The two overflows once left the kind out
/// (`integer division overflow`, `integer modulo overflow`); their golden
/// lines were corrected (the decision (266) of the Director), so every
/// arithmetic error is recorded as the runtime prints it. The stack overflow
/// is the recorded [`STACK_OVERFLOW_ERROR`]. A recorded text this function
/// does not know fails the test that meets it: its expectation is added
/// here, never guessed.
pub fn runtime_error_text(recorded: &str) -> &'static str {
    match recorded {
        "arithmetic error: division by zero" => "arithmetic error: division by zero",
        "arithmetic error: integer division overflow" => {
            "arithmetic error: integer division overflow"
        }
        "arithmetic error: modulo by zero" => "arithmetic error: modulo by zero",
        "arithmetic error: integer modulo overflow" => "arithmetic error: integer modulo overflow",
        STACK_OVERFLOW_ERROR => STACK_OVERFLOW_ERROR,
        other => panic!("no complete error text is recorded for {other:?}"),
    }
}

/// The corpus of AZ-0013: `crates/azro-cli/tests/compat/L0`.
pub fn corpus_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("azro-cli")
        .join("tests")
        .join("compat")
        .join("L0")
}

/// The limit [`run_program`] gives a native program: a program still running
/// after that many seconds is killed and fails its test.
pub const PROGRAM_LIMIT_SECONDS: u64 = 60;

/// Runs the native `program` with a limit of `seconds`, as `Command::output`
/// would run it without one: the exit status, stdout and stderr. The stdout
/// and the stderr are piped and read on two threads, so that a full pipe
/// cannot block the program, and the program is waited for by polling. When
/// it has not ended at the limit it is killed, waited for, and the test
/// fails with the program and the limit, instead of waiting forever (a
/// program whose condition never turns false ran the feature job of the
/// build to its timeout). The program prints without color: `NO_COLOR` is
/// set and `CLICOLOR_FORCE` removed. A program that cannot be started or
/// waited for is an error, as it is for `output`.
pub fn run_program(program: &Path, seconds: u64) -> std::io::Result<Output> {
    run_program_with_env(program, seconds, &[])
}

/// Runs the native `program` as [`run_program`] does, with `env` added to
/// its environment: the test hook of the managed heap, for one.
pub fn run_program_with_env(
    program: &Path,
    seconds: u64,
    env: &[(&str, &str)],
) -> std::io::Result<Output> {
    /// The time between two polls of the program.
    const POLL: Duration = Duration::from_millis(20);

    let mut command = Command::new(program);
    command
        .env("NO_COLOR", "1")
        .env_remove("CLICOLOR_FORCE")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    for (key, value) in env {
        command.env(key, value);
    }
    let mut child = command.spawn()?;
    let stdout = drain(
        child
            .stdout
            .take()
            .expect("the stdout of the program is piped"),
    );
    let stderr = drain(
        child
            .stderr
            .take()
            .expect("the stderr of the program is piped"),
    );
    let limit = Duration::from_secs(seconds);
    let start = Instant::now();
    let status = loop {
        match child.try_wait() {
            Ok(Some(status)) => break status,
            Ok(None) if start.elapsed() < limit => thread::sleep(POLL),
            Ok(None) => {
                let _ = child.kill();
                let _ = child.wait();
                panic!(
                    "{}: still running at the limit of {seconds} s, killed",
                    program.display()
                );
            }
            Err(error) => {
                let _ = child.kill();
                let _ = child.wait();
                return Err(error);
            }
        }
    };
    Ok(Output {
        status,
        stdout: stdout.join().expect("the thread reading stdout"),
        stderr: stderr.join().expect("the thread reading stderr"),
    })
}

/// Reads a pipe of a program to its end on a thread: the bytes the program
/// wrote, once the pipe closed.
fn drain(mut pipe: impl Read + Send + 'static) -> thread::JoinHandle<Vec<u8>> {
    thread::spawn(move || {
        let mut bytes = Vec::new();
        let _ = pipe.read_to_end(&mut bytes);
        bytes
    })
}

fn without_carriage_returns(bytes: &[u8]) -> Vec<u8> {
    let mut normalized = Vec::with_capacity(bytes.len());
    let mut index = 0;
    while index < bytes.len() {
        if bytes[index] == b'\r' && bytes.get(index + 1) == Some(&b'\n') {
            index += 1;
            continue;
        }
        normalized.push(bytes[index]);
        index += 1;
    }
    normalized
}

/// Reads `<name>.out` and `<name>.status` of the corpus.
pub fn read_case(dir: &Path, name: &str) -> Result<Case, String> {
    let program = dir.join(format!("{name}.az"));
    if !program.is_file() {
        return Err(format!("{}: the corpus case is missing", program.display()));
    }
    let stdout = fs::read(dir.join(format!("{name}.out")))
        .map_err(|error| format!("{name}.out: {error}"))
        .map(|bytes| without_carriage_returns(&bytes))?;
    let status = fs::read_to_string(dir.join(format!("{name}.status")))
        .map_err(|error| format!("{name}.status: {error}"))?;
    let first_line = status.lines().next().unwrap_or_default().to_owned();
    let expectation = match first_line
        .strip_prefix("error ")
        .filter(|text| !text.is_empty())
    {
        Some(text) => Expectation::Error(text.to_owned()),
        None if first_line == "ok" => Expectation::Ok,
        None => {
            return Err(format!(
                "{name}.status: the first line must be `ok` or `error <text>`"
            ));
        }
    };
    Ok(Case {
        name: name.to_owned(),
        program,
        stdout,
        expectation,
    })
}
pub mod source;
