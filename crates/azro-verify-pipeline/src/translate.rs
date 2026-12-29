//! The translation of a function of a verified file into the Typed IR and
//! the ownership facts of the fragment that `azro-analysis` decides.
//!
//! The fragment: parameters annotated `int`, or without annotation (decision
//! D0025: the body then treats the parameter as an integer and every call of
//! the file checks that the argument is one), without a default value; `let`
//! and the assignment of an integer to a local or to a parameter (decision
//! D0024: a parameter names its value at the exit in an `ensures` clause);
//! `if`
//! with and without `else`, and `elif`; `return` with a value in a function
//! that has an `ensures` clause; a call of a function by its name, with one
//! argument per parameter when the function is in the file; the integer
//! literals, `+`, `-`, `*`, `//`, `%`, the comparisons and the unary `-`;
//! a slice of a `str` literal whose written bounds and step are integer
//! literals, which is one `const.str` holding the bytes of the result (the
//! semantics are those of the interpreter: the unit is the Unicode scalar
//! value and no bound raises).
//! `? expr` and a call of `print` whose name no parameter, no local and no
//! function of the file binds are the print service of the ABI (T27, step 6
//! of `TYPE_MODEL.md`; the lowering rule under R3 of `RUNTIME_ABI.md`). The
//! Typed IR has an instruction for it and no function (`TYPED_IR.md`, 4.10):
//! the translation emits `box %v -> dynamic`, then `print`, at the `?` (or
//! `print`) token, and the function receives the `err` block that a raising
//! instruction requires. The value printed is a value of the fragment or a
//! literal of one of the five kinds of the slice (`int`, `float`, `bool`,
//! `str` and the null value). A call without an argument, with several or
//! with a keyword argument is outside the fragment: the instruction prints
//! one value. The value of `print(...)` is `none`, as the interpreter gives
//! (PRN-1).
//! Every other construct stops the translation: the caller receives its name
//! and its span, and the function receives a stub whose obligations stay
//! UNKNOWN. `/` is outside the fragment: it is the true division, whose
//! result is not an integer.
//!
//! The `const.str` of a folded slice is a value outside the integer
//! fragment: it moves as any value does, and an operation of the fragment
//! that reads it decides nothing, so that no obligation which depends on it
//! is proved.
//!
//! The Typed IR is typed where that value goes. A value has the type of its
//! operation: `int` for a parameter, an integer literal or an integer
//! operation, `bool` for a comparison, `str` for a `const.str` and
//! `dynamic` for the result of a call, which the frontend does not know. The
//! parameter of the block where an `if` merges its arms has the type of the
//! two values its arms pass when they agree, and `dynamic` otherwise. The
//! result of a function is the type of the values its `return` statements
//! return when they agree, and `dynamic` when they differ. A function that
//! returns a value on a path, or that declares a result, returns `none` on a
//! path that ends without a value, as the interpreter does (`call_function`,
//! interp:2335; a `return` without a value, interp:1311), and its result is
//! then `dynamic`.
//!
//! The statements that follow a `return` in the same list are dead code and
//! are not translated. The last expression of the body of a function is its
//! implicit return.
//!
//! # The native entry
//!
//! [`translate_entry`] translates a function of the file for the native
//! compiler, in the Typed IR the backend lowers (slice R1): `while` with
//! `break` and `continue` in the shape of the fixtures `while_loop` and
//! `while_break_continue`, and `and` and `or` as the short-circuit edge of
//! the fixture `logic_short_circuit`. Slice R1b adds the rules below; each
//! reuses a shape the backend lowers already, so that no new instruction of
//! the Typed IR is needed.
//!
//! - A `str` literal is a value: a `const.str` that is bound to a name,
//!   returned, passed to a function or chosen by a branch. Where it crosses
//!   a block edge or a function boundary the backend carries its box
//!   (`AZVK_STR_STATIC`, ABI 3.3), so a block parameter, a parameter, an
//!   argument or a returned value of type `str` is admitted by the verifier
//!   and lowered as a box. The truthiness of a `str` and its operations
//!   stay outside the subset (its comparisons arrived with slice R1e below):
//!   a condition still is an `int` or a `bool`.
//! - `not x` is the negation of the truthiness of `x`, a `bool`:
//!   `beq` of the condition of `x` and `false`, where the condition is `x`
//!   itself when it is a `bool` and its `truthy` when it is an `int` (the
//!   verifier admits `bnot` on an `int` only, so the negation of a bool is a
//!   comparison with `false`).
//! - `&`, `|` and `^` on two `int` operands are `band`, `bor` and `bxor`;
//!   `~x` on an `int` is `bnot`; `<<` and `>>` are `ishl` and `ishr`. The
//!   backend lowers a shift whose count is a constant in `0..=63`, the range
//!   the interpreter accepts (`shift count must be in 0..64`); a shift whose
//!   count the backend cannot decide is refused by the lowering, never
//!   miscompiled.
//! - `unless cond: body else: other` is the `if` chain with the two edges of
//!   its header swapped: the body is the `else` edge of the condition.
//! - `until cond: body` is the `while` shape with the two edges of the
//!   header swapped: the body runs while the condition is false.
//! - `repeat count: body` is the `while` shape over a counter. The count is
//!   evaluated once, before the loop, and must be an `int` (the interpreter
//!   refuses another type: `repeat count must be int`). The counter is the
//!   first parameter of the header; it starts at 0, the body runs while the
//!   counter is below the count (so a negative count runs nothing, as the
//!   interpreter's `0..n` does), and the first value the body computes is
//!   the counter of the next iteration: `continue` and the end of the body
//!   pass it back to the header. A name the body assigns is carried as for
//!   `while`.
//! - `a if cond else b` evaluates the condition, then one arm only, as the
//!   interpreter does. The value is the scalar of the common type of the
//!   arms when they have one, and a box of the union of their two types
//!   otherwise, as for `and` and `or`: each arm passes its value to the
//!   block that merges them.
//! - A call of a function whose result is `none` (`return` without a value,
//!   or a body that ends without a value) is written `call @f(..) -> none`
//!   and its value is the null value, which the backend boxes as
//!   `AZVK_NONE` and the print service prints as `null`, as the interpreter
//!   does. A function that returns a value on a path and none on another has
//!   the result `dynamic`: the path without a value returns the null box.
//!
//! Slice R1c (floats and the true division) adds the rules below.
//!
//! - `/` is the true division. On two `int` operands it is `itrue_div`, whose
//!   result is a `float`: the backend converts both operands as the
//!   interpreter's `as f64` does and divides the two doubles; a zero divisor
//!   raises `arithmetic error: division by zero`. On any other pair of an
//!   `int` and a `float` each `int` operand becomes a `float` through `i2f`
//!   and the operation is `fdiv`; the divisor zero raises the same error.
//! - `%` on a pair that has a `float` operand is `fmod` on the `i2f` of each
//!   `int` operand: the interpreter's modulo (`a - b * floor(a / b)`); a zero
//!   divisor raises `arithmetic error: modulo by zero`. `%` on two ints stays
//!   `imod`.
//! - An augmented assignment `x op= v` is the operation `x op v` on the value
//!   of `x`, so `+=`, `-=` and `*=` on an `int`, `/=` (whose new value is a
//!   `float`) and `%=` on a `float` follow the rules above. The concatenation
//!   of two strings with `+` or `+=` (slice 3, AZ-0099) is `dyn.binop
//!   AZOP_ADD` on the two operand boxes, which the backend lowers through
//!   the concatenation service of the managed heap (R18); its result is a
//!   `dynamic` value the translation knows to be a string, so it prints and
//!   concatenates again.
//! - The float arithmetic other than `/` and `%` (`+`, `-`, `*`, `**`), the
//!   comparisons of floats and the unary `-` of a float stayed outside the
//!   subset until slice R1d, whose rules follow.
//!
//! Slice R1d (the floats through the native entry) adds the rules below; the
//! recorded cases of the corpus decide every value.
//!
//! - A float literal is a value of the native entry: a `const.float` bound,
//!   returned, passed or chosen by a branch, as an `int` literal is. The
//!   unary `-` of a float literal is folded to its `const.float`, as the one
//!   of an `int` literal is; the unary `-` of a float value is `fneg`.
//! - `+`, `-`, `*`, `//` and `**` on two `int` operands are the integer
//!   operations (`ifloor_div` included); on a pair with a `float` operand
//!   each `int` operand becomes a `float` through `i2f` and the operation is
//!   `fadd`, `fsub`, `fmul`, `ffloor_div` or `fpow`. `ffloor_div` is the floor
//!   of the quotient, `(a / b).floor()`, and raises `division by zero` on a
//!   zero divisor like `fdiv`; `fpow` is the `powf` of the interpreter.
//! - `**` on two `int` operands follows the interpreter: a negative exponent
//!   gives a `float` (`fpow` on the converted operands); otherwise the result
//!   is an `int`, the wrapping power `wrapping_pow_i64`, which the verifier
//!   admits as `ipow -> int` only for a constant exponent of at least 0 (V10).
//!   So `a ** 10` is `ipow -> int`, `2 ** 10` and `2 ** 3 ** 2` fold to their
//!   `const.int`, and two ints whose exponent is not a constant are refused
//!   by name: their result is an `int` or a `float` at run time, a box.
//! - `<`, `<=`, `>`, `>=`, `==` and `!=` on two `float` operands, or a
//!   `float` and an `int` (converted), are `flt`, `fle`, `fgt`, `fge`, `feq`
//!   and `fne`: the IEEE comparisons, where `nan` differs from everything,
//!   itself included.
//! - `float(x)` is the conversion of the interpreter: of an `int` value its
//!   `i2f`, of a `float` the value itself, of a string literal the `const.float`
//!   of the number the literal names (parsed as the interpreter does, `nan`
//!   and `inf` included); a literal that names no number, a call without an
//!   argument or with several, and the conversion of any other value are
//!   refused by name. `int(x)`, `str(x)` and `type(x)` stay outside the
//!   subset: no service of the runtime composes their result or their error.
//! - The truthiness of a `float` (a condition, `not`) and the bitwise
//!   operators on a `float` stay outside the subset: a refusal names the
//!   `float`.
//!
//! Slice R1e (the comparison of strings) adds the rule below.
//!
//! - `==`, `!=`, `<`, `<=`, `>` and `>=` on two operands of type `str` (a
//!   literal, a binding, a value a branch chooses, a returned value) are
//!   `seq`, `sne`, `slt`, `sle`, `sgt` and `sge`: the lexicographic order of
//!   the UTF-8 bytes, which is the order of the code points, a prefix being
//!   less than its extension, as the interpreter compares two `str` values.
//!   A comparison of a `str` with a value of another type is refused by name.
//!   A string built at run time otherwise than by `+` (the repetition, the
//!   interpolation, an index, a slice) stays refused: each waits for its
//!   lowering (AZ-0140).
//!
//! The literal `none` written as the value printed by `?`, and the value of
//! `print(...)`, stay refused: the native entry has no source construct for
//! the null box other than a call of a function that returns nothing.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use azro_ast::{
    AssignTarget, BinOp, ContractKind, Expr, ExprKind, FnDef, Span, Stmt, StmtKind, TypeExpr,
    UnaryOp,
};
use azro_ir::{
    BinaryOp, Block, Edge, FnName, Function, Instruction, Label, Op, OperatorCode, Param,
    Terminator, Type, UnaryOp as IrUnaryOp, ValueId,
};
use azro_ownership::{Body, BodyBuilder, LocalId, LocalKind, Operand, Place, Position};

use crate::Outside;
use crate::lines::Lines;

/// The one built-in of the slice, the print service of the ABI (TYPE_MODEL,
/// T27 step 6): an instruction of the Typed IR, never a function of a module.
const PRINT: &str = "print";

/// Whether an instruction raises (`TYPED_IR.md`, common rule 2 of section 4):
/// its error edge goes to the `err` block of its function. These are the
/// raising instructions the fragment emits; the verifier counts the same.
fn raises(op: &Op) -> bool {
    match op {
        Op::Call { .. } | Op::Print { .. } => true,
        Op::Binary { op, .. } => matches!(
            op,
            BinaryOp::IShl
                | BinaryOp::IShr
                | BinaryOp::ITrueDiv
                | BinaryOp::IFloorDiv
                | BinaryOp::IMod
                | BinaryOp::FDiv
                | BinaryOp::FFloorDiv
                | BinaryOp::FMod
        ),
        _ => false,
    }
}

/// The conversion of the interpreter the native entry translates (slice
/// R1d): `float(x)` of an `int` value or of a string literal.
const FLOAT_CONVERSION: &str = "float";

/// The power of an `int` base by a constant exponent of at least 0, as the
/// interpreter computes it (`wrapping_pow_i64`): by squaring, every product
/// wrapping. The lowering of `ipow` emits the same loop.
fn wrapping_pow(base: i64, exponent: u64) -> i64 {
    let mut exponent = exponent;
    let mut factor = base;
    let mut result = 1i64;
    while exponent != 0 {
        if exponent & 1 == 1 {
            result = result.wrapping_mul(factor);
        }
        exponent >>= 1;
        if exponent != 0 {
            factor = factor.wrapping_mul(factor);
        }
    }
    result
}

/// The constant of a literal the print service accepts and the fragment
/// does not: a `float`, a `bool`, a `str` and the null value. An integer
/// literal and every expression of the fragment go through `Builder::expr`.
fn print_literal(expr: &Expr) -> Option<Op> {
    match &expr.node {
        ExprKind::Float(value) => Some(Op::ConstFloat(*value)),
        ExprKind::Bool(value) => Some(Op::ConstBool(*value)),
        ExprKind::Str(text) => Some(Op::ConstStr(text.clone())),
        ExprKind::None => Some(Op::ConstNone),
        _ => None,
    }
}

/// A function of the fragment: its Typed IR and its ownership facts.
pub struct Translated {
    pub function: Function,
    pub ownership: Body,
    /// For every block that returns, by its index in `function.blocks`, the
    /// IR value of every parameter at that return, in the order of the
    /// parameters (decision D0024).
    pub at_return: BTreeMap<usize, Vec<ValueId>>,
    /// The type of every parameter and every local of the function, by
    /// name: the type of the value the name holds where the body ends.
    pub locals: BTreeMap<String, Type>,
    /// Whether the result of the function is still open: a `return` gives a
    /// call of a function whose own result is not settled (the native entry
    /// [`translate_entry`]). The result is then provisional.
    pub result_open: bool,
}

/// Checks the signature of `def` and returns its parameters of the IR: every
/// parameter is annotated `int` or has no annotation (decision D0025), has
/// no default value, and the return type is `int` or absent. A parameter
/// annotated with another type takes the function out of the fragment.
pub fn check_signature(def: &FnDef, span: Span) -> Result<Vec<Param>, Outside> {
    let returns_int = match &def.return_ty {
        None => true,
        Some(TypeExpr::Name(name)) => name == "int",
        Some(_) => false,
    };
    if !returns_int {
        return Err(Outside::new("a return type other than `int`", span));
    }
    def.params
        .iter()
        .map(|param| {
            let typed = match &param.ty {
                None => true,
                Some(TypeExpr::Name(name)) => name == "int",
                Some(_) => false,
            };
            if !typed {
                return Err(Outside::new(
                    &format!(
                        "the parameter `{}`, which is annotated with a type other than `int`",
                        param.name
                    ),
                    span,
                ));
            }
            if param.default.is_some() {
                return Err(Outside::new(
                    &format!("the parameter `{}`, which has a default value", param.name),
                    span,
                ));
            }
            Ok(Param {
                name: ValueId::new(format!("{}.p", param.name)),
                ty: Type::Int,
            })
        })
        .collect()
}

/// The indexes of the parameters of `def` without annotation (decision
/// D0025): they carry the implicit precondition that the argument is an
/// integer.
pub fn implicit_parameters(def: &FnDef) -> Vec<usize> {
    def.params
        .iter()
        .enumerate()
        .filter(|(_, param)| param.ty.is_none())
        .map(|(index, _)| index)
        .collect()
}

/// The Typed IR of a function whose body (or signature) is outside the
/// fragment: one call to a function that exists nowhere, so that every
/// obligation that depends on the body stays UNKNOWN with the name of the
/// construct. The parameters stay, so that the `requires` of the function is
/// still checked at the call sites of the file.
pub fn stub(def: &FnDef, params: Vec<Param>, outside: &Outside, lines: &Lines) -> Function {
    let loc = lines.loc(outside.span.start);
    let value = ValueId::new("unknown".to_owned());
    Function {
        name: FnName::new(def.name.clone()),
        params,
        result: Type::Int,
        loc: None,
        slots: Vec::new(),
        blocks: vec![Block {
            label: Label::new("entry".to_owned()),
            params: Vec::new(),
            instrs: vec![Instruction {
                result: Some(value.clone()),
                ty: None,
                op: Op::Call {
                    callee: FnName::new(format!("<{}>", outside.construct)),
                    args: Vec::new(),
                },
                loc,
            }],
            term: Terminator::Ret {
                value: Some(value),
                loc,
            },
        }],
    }
}

/// Translates `def`, whose definition spans `span`. `callees` lists the
/// functions of the file with their number of parameters: a call of one of
/// them passes one argument per parameter.
pub fn translate_function(
    def: &FnDef,
    span: Span,
    params: Vec<Param>,
    callees: &[(String, usize)],
    lines: &Lines,
) -> Result<Translated, Outside> {
    translate_in(def, span, params, callees, None, false, lines)
}

/// Translates `def` for the native entry (slice R1): `callees` lists the
/// functions of the file, and `results` the result type of each one,
/// which every call writes. A `while` loop, `break`, `continue` and `and` and
/// `or` are translated; a construct outside the subset is refused. While
/// `provisional`, a call of a function whose result `results` does not hold
/// yet gives a value whose type is open ([`Translated::result_open`]).
pub fn translate_entry(
    def: &FnDef,
    span: Span,
    params: Vec<Param>,
    callees: &[(String, usize)],
    results: &HashMap<String, Type>,
    provisional: bool,
    lines: &Lines,
) -> Result<Translated, Outside> {
    translate_in(
        def,
        span,
        params,
        callees,
        Some(results),
        provisional,
        lines,
    )
}

fn translate_in(
    def: &FnDef,
    span: Span,
    params: Vec<Param>,
    callees: &[(String, usize)],
    results: Option<&HashMap<String, Type>>,
    provisional: bool,
    lines: &Lines,
) -> Result<Translated, Outside> {
    let mut script = Script::default();
    let at = lines.position(span.start);
    let mut builder = Builder::new(
        lines,
        def,
        &params,
        callees,
        results,
        provisional,
        &mut script,
        at,
    );
    builder.stmts(&def.body, &mut script)?;
    // Whether the body can end without a `return`.
    let falls_off = !builder.dead;
    if falls_off {
        if builder.result_required {
            return Err(Outside::new(
                "a path that reaches the end of the function without returning a value, in a function that has an `ensures` clause",
                span,
            ));
        }
        let loc = lines.loc(span.end);
        builder.record_return();
        builder.terminate(Terminator::Ret { value: None, loc });
        script.return_(None, lines.position(span.end));
    }
    let returned = std::mem::take(&mut builder.returned);
    let returned_none = builder.returned_none;
    let returned_unknown = builder.returned_unknown;
    let at_return = std::mem::take(&mut builder.at_return);
    let locals = builder.locals();
    let mut function = builder.finish(def, params);
    function.result = function_result(def, &returned, returned_none, falls_off);
    if function.result != Type::None {
        return_none(&mut function);
    } else {
        return_bare(&mut function);
    }
    // The ownership facts are those of the verification; the native entry
    // decides none.
    let empty = Script::default();
    let used_script = if results.is_some() { &empty } else { &script };
    let ownership = ownership_body(&def.name, used_script, lines.position(span.end));
    Ok(Translated {
        function,
        ownership,
        at_return,
        locals,
        result_open: returned.is_empty() && returned_unknown && !returned_none,
    })
}

/// The result type of a function whose `return` statements with a value
/// returned the types in `returned`, which met a `return` without a value
/// when `returned_none`, and whose body ends without a `return` when
/// `falls_off`: the one type of the values it returns when they agree, and
/// `dynamic` when they differ. A path that ends without a value returns
/// `none`; it makes the result `dynamic` in a function that returns a value
/// on another path. A function that declares a result and returns no value
/// is `dynamic` as well: its signature and its paths disagree. A function
/// that declares no result and returns no value, or the null value on every
/// path, is `none`.
fn function_result(def: &FnDef, returned: &[Type], returned_none: bool, falls_off: bool) -> Type {
    let Some(first) = returned.iter().find(|ty| **ty != Type::None).cloned() else {
        return if def.return_ty.is_some() {
            Type::Dynamic
        } else {
            Type::None
        };
    };
    let agrees = returned.iter().all(|ty| *ty == first);
    if returned_none || falls_off || !agrees {
        return Type::Dynamic;
    }
    first
}

/// In a function whose result is a value, a block that ends without one
/// returns `const.none`: the value the interpreter gives to a call whose
/// body ends without a `return` (interp:2335) and to a `return` without a
/// value (interp:1311).
fn return_none(function: &mut Function) {
    for block in &mut function.blocks {
        if !matches!(block.term, Terminator::Ret { value: None, .. }) {
            continue;
        }
        let Terminator::Ret { loc, .. } = &block.term else {
            unreachable!("the block ends with `ret` without a value");
        };
        let none = ValueId::new(format!("{}.none", block.label));
        block.instrs.push(Instruction {
            result: Some(none.clone()),
            ty: None,
            op: Op::ConstNone,
            loc: *loc,
        });
        let Terminator::Ret { value, .. } = &mut block.term else {
            unreachable!("the block ends with `ret` without a value");
        };
        *value = Some(none);
    }
}

/// In a function whose result is `none`, a block which returns the null
/// value (`return print(x)`, PRN-1) ends with `ret` alone: the null value is
/// the one such a function returns, and the verifier refuses a `ret` with a
/// value in it (V7). The `const.none` the block computed last for that
/// value, which nothing reads any more, goes with it.
fn return_bare(function: &mut Function) {
    for block in &mut function.blocks {
        let Terminator::Ret {
            value: Some(value), ..
        } = &block.term
        else {
            continue;
        };
        let computed_last = block
            .instrs
            .last()
            .is_some_and(|instr| instr.op == Op::ConstNone && instr.result.as_ref() == Some(value));
        if computed_last {
            block.instrs.pop();
        }
        let Terminator::Ret { value, .. } = &mut block.term else {
            unreachable!("the block ends with `ret` and a value");
        };
        *value = None;
    }
}

/// Names the construct of a statement outside the fragment.
pub fn describe_stmt(stmt: &Stmt) -> String {
    match &stmt.node {
        StmtKind::While { .. } => "a `while` loop",
        StmtKind::Until { .. } => "an `until` loop",
        StmtKind::For { .. } => "a `for` loop",
        StmtKind::Repeat { .. } => "a `repeat` loop",
        StmtKind::Unless { .. } => "an `unless` statement",
        StmtKind::Match { .. } => "a `match` statement",
        StmtKind::Try { .. } => "a `try` statement",
        StmtKind::Break => "a `break`",
        StmtKind::Continue => "a `continue`",
        StmtKind::Raise(_) => "a `raise` statement",
        StmtKind::Import { .. } | StmtKind::FromImport { .. } | StmtKind::Export { .. } => {
            "an import or an export inside a function"
        }
        StmtKind::ClassDef(_) => "a class definition inside a function",
        StmtKind::FnDef(_) => "a nested function definition",
        StmtKind::LetDestruct { .. } => "a destructuring `let`",
        StmtKind::Let { .. }
        | StmtKind::Assign { .. }
        | StmtKind::AugAssign { .. }
        | StmtKind::Return(_)
        | StmtKind::Expr(_)
        | StmtKind::If { .. }
        | StmtKind::Pass => "a statement outside the fragment",
    }
    .to_owned()
}

/// Names the construct of a statement of the top level of a file that the
/// native entry refuses before translating anything. `None` for a statement
/// the translation of the module body decides (`while` included) and for a
/// function definition, which is a function of the module.
pub fn describe_top_level(stmt: &Stmt) -> Option<String> {
    match &stmt.node {
        StmtKind::FnDef(_)
        | StmtKind::Let { .. }
        | StmtKind::Assign { .. }
        | StmtKind::AugAssign { .. }
        | StmtKind::Return(_)
        | StmtKind::Expr(_)
        | StmtKind::If { .. }
        | StmtKind::While { .. }
        | StmtKind::Pass => None,
        StmtKind::Until { .. } | StmtKind::Repeat { .. } | StmtKind::Unless { .. } => None,
        StmtKind::Import { .. } | StmtKind::FromImport { .. } | StmtKind::Export { .. } => {
            Some("an import or an export".to_owned())
        }
        StmtKind::ClassDef(_) => Some("a class definition".to_owned()),
        _ => Some(describe_stmt(stmt)),
    }
}

/// A type as a refusal names it.
fn describe_type(ty: &Type) -> String {
    match ty {
        Type::Int => "an `int`".to_owned(),
        Type::Float => "a `float`".to_owned(),
        Type::Bool => "a `bool`".to_owned(),
        Type::Str => "a `str`".to_owned(),
        Type::None => "the null value".to_owned(),
        Type::Function => "a function".to_owned(),
        Type::Dynamic => "a boxed value".to_owned(),
        Type::Union(_) => "a value of several possible types".to_owned(),
    }
}

/// The union of the operand types of `and` or `or`, in the table order of
/// R2. The operands are scalars of the slice; a box has no union.
fn union_of(types: &[Type]) -> Result<Type, Outside> {
    let mut members = Vec::new();
    for candidate in [
        Type::Int,
        Type::Float,
        Type::Bool,
        Type::Str,
        Type::None,
        Type::Function,
    ] {
        if types.contains(&candidate) {
            members.push(candidate);
        }
    }
    if members.len() != types.len() {
        return Err(Outside::new(
            "a logical operator on a boxed value",
            Span::new(0, 0),
        ));
    }
    Ok(Type::Union(members))
}

/// The names a list of statements assigns: the targets of `let`, of an
/// assignment and of an augmented assignment, in the arms of its `if`
/// statements and in the bodies of its loops. A `while` loop carries them
/// across its iterations.
fn assigned_in(list: &[Stmt]) -> BTreeSet<String> {
    fn walk(list: &[Stmt], names: &mut BTreeSet<String>) {
        for stmt in list {
            match &stmt.node {
                StmtKind::Let { name, .. } => {
                    names.insert(name.clone());
                }
                StmtKind::Assign {
                    target: AssignTarget::Name(name),
                    ..
                } => {
                    names.insert(name.clone());
                }
                StmtKind::AugAssign { target, .. } => {
                    names.insert(target.clone());
                }
                StmtKind::If {
                    then_body,
                    elif_clauses,
                    else_body,
                    ..
                } => {
                    walk(then_body, names);
                    for (_, body) in elif_clauses {
                        walk(body, names);
                    }
                    if let Some(body) = else_body {
                        walk(body, names);
                    }
                }
                StmtKind::While { body, .. }
                | StmtKind::Until { body, .. }
                | StmtKind::Repeat { body, .. } => walk(body, names),
                StmtKind::Unless {
                    body, else_body, ..
                } => {
                    walk(body, names);
                    if let Some(body) = else_body {
                        walk(body, names);
                    }
                }
                _ => {}
            }
        }
    }
    let mut names = BTreeSet::new();
    walk(list, &mut names);
    names
}

/// The statements a loop of the native entry is translating: its edges, the
/// locals it carries and, for a `repeat`, its counter.
struct Loop {
    head: Label,
    /// The parameters of the header; the counter of a `repeat` comes first.
    head_params: Vec<Param>,
    exit: Label,
    exit_params: Vec<Param>,
    carried: Vec<String>,
    /// `while`, `until` or `repeat`, as a refusal names the loop.
    keyword: &'static str,
    /// A `repeat`: the value the counter holds in the body, which `continue`
    /// and the end of the body pass back to the header.
    counter: Option<ValueId>,
}

/// What decides the iterations of a loop of the native entry.
enum Head<'e> {
    /// `while cond`, or `until cond` when `inverted`: the body then runs
    /// while the condition is false.
    Condition { condition: &'e Expr, inverted: bool },
    /// `repeat count`.
    Count(&'e Expr),
}

/// Names the construct of an expression outside the fragment.
pub fn describe_expr(expr: &Expr) -> String {
    match &expr.node {
        ExprKind::Float(_) => "a float literal",
        ExprKind::Bool(_) => "a boolean literal",
        ExprKind::Str(_) => "a string",
        ExprKind::None => "the value `none`",
        ExprKind::Name(_) => "a name that is neither a parameter nor a local of the function",
        ExprKind::BinOp { op, .. } => return format!("the operator `{}`", crate::op_name(*op)),
        ExprKind::UnaryOp { op, .. } => {
            return match op {
                UnaryOp::Not => "the operator `not`".to_owned(),
                UnaryOp::BitNot => "the operator `~`".to_owned(),
                UnaryOp::Neg => "the unary `-` of a boolean".to_owned(),
            };
        }
        ExprKind::Call { callee, kwargs, .. } => {
            return if !kwargs.is_empty() {
                "a call with keyword arguments".to_owned()
            } else if !matches!(callee.node, ExprKind::Name(_)) {
                "a call whose callee is not a name".to_owned()
            } else {
                "a call".to_owned()
            };
        }
        ExprKind::Attr { .. } => "a field access",
        ExprKind::Index { .. } => "an index",
        // A slice allocates: outside the fragment of slice 0, except a slice of
        // a `str` literal with literal bounds, which `Builder::expr` folds to
        // one `const.str` before it can fail closed here.
        ExprKind::Slice { .. } => "a slice",
        // A range allocates a list: it is outside the fragment of slice 0 and
        // fails closed here, where the construct is named before the file is refused.
        ExprKind::Range { .. } => "a range",
        ExprKind::List(_) => "a list",
        ExprKind::Dict(_) => "a dict",
        ExprKind::Tuple(_) => "a tuple",
        ExprKind::Lambda { .. } => "a lambda",
        ExprKind::IfExpr { .. } => "a conditional expression",
        ExprKind::Await(_) => "an `await`",
        ExprKind::InterpStr(_) => "an interpolated string",
        ExprKind::Pipeline { .. } => "a pipeline",
        ExprKind::NullCoalesce { .. } => "a null-coalescing expression",
        ExprKind::Int(_) => "an integer literal",
    }
    .to_owned()
}

/// The text of `expr` when it is a string literal.
fn str_literal(expr: &Expr) -> Option<&str> {
    match &expr.node {
        ExprKind::Str(text) => Some(text),
        _ => None,
    }
}

/// The value of `expr` when it is an integer literal, with the unary `-` of
/// the source (`"héllo"[-3:]`) when the negated value fits.
fn int_literal(expr: &Expr) -> Option<i64> {
    match &expr.node {
        ExprKind::Int(value) => Some(*value),
        ExprKind::UnaryOp {
            op: UnaryOp::Neg,
            operand,
        } => match &operand.node {
            ExprKind::Int(value) => value.checked_neg(),
            _ => None,
        },
        _ => None,
    }
}

/// The first index and the exclusive stop of a slice of `n` elements for a
/// step that is not 0, as the interpreter computes them (`slice_bounds`,
/// interp:777-795): an omitted start is 0 or `n - 1`, an omitted end is `n`
/// or `-1`; a negative bound counts from the end, then is clamped to `0..=n`
/// for a positive step and to `-1..=n - 1` for a negative one. No bound
/// raises.
fn slice_bounds(n: i64, start: Option<i64>, end: Option<i64>, step: i64) -> (i64, i64) {
    let (low, high) = if step > 0 { (0, n) } else { (-1, n - 1) };
    let clamp = |bound: i64| {
        // No overflow: `bound` is negative and `n` is a length.
        let bound = if bound < 0 { bound + n } else { bound };
        bound.clamp(low, high)
    };
    let first = match start {
        Some(bound) => clamp(bound),
        None if step > 0 => 0,
        None => n - 1,
    };
    let stop = match end {
        Some(bound) => clamp(bound),
        None if step > 0 => n,
        None => -1,
    };
    (first, stop)
}

/// Folds `object[start:end:step]` to the bytes of its result when `object`
/// is a `str` literal and the written bounds and the step are integer
/// literals: the unit is the Unicode scalar value. `None` when the
/// interpreter raises, which for such a slice is a step of 0 (`value error:
/// slice step cannot be zero`), and when the operand, a bound or the step is
/// not a literal: the slice then stays outside the fragment. The walk is
/// that of the string branch of `do_slice` (interp:2968-3024): `object[i]`,
/// `object[i + step]`, ... while `i` has not passed the stop, and it ends
/// when `i + step` overflows. The loop runs at most once per scalar value of
/// the literal.
fn fold_str_slice(
    object: &Expr,
    start: Option<&Expr>,
    end: Option<&Expr>,
    step: Option<&Expr>,
) -> Option<String> {
    let text = str_literal(object)?;
    let step = match step {
        Some(bound) => int_literal(bound)?,
        None => 1,
    };
    if step == 0 {
        return None;
    }
    let start = match start {
        Some(bound) => Some(int_literal(bound)?),
        None => None,
    };
    let end = match end {
        Some(bound) => Some(int_literal(bound)?),
        None => None,
    };
    let chars: Vec<char> = text.chars().collect();
    let (first, stop) = slice_bounds(chars.len() as i64, start, end, step);
    let mut text = String::new();
    let mut next = Some(first);
    while let Some(i) = next {
        if (step > 0 && i >= stop) || (step < 0 && i <= stop) {
            break;
        }
        // An index the walk yields is in `0..n`: below the stop (at most
        // `n`) for a positive step, above it (at least `-1`) otherwise.
        text.push(chars[i as usize]);
        next = i.checked_add(step);
    }
    Some(text)
}

fn binary_op(op: BinOp) -> Option<BinaryOp> {
    match op {
        BinOp::Add => Some(BinaryOp::IAdd),
        BinOp::Sub => Some(BinaryOp::ISub),
        BinOp::Mul => Some(BinaryOp::IMul),
        BinOp::FloorDiv => Some(BinaryOp::IFloorDiv),
        BinOp::Mod => Some(BinaryOp::IMod),
        BinOp::Eq => Some(BinaryOp::IEq),
        BinOp::Ne => Some(BinaryOp::INe),
        BinOp::Lt => Some(BinaryOp::ILt),
        BinOp::Le => Some(BinaryOp::ILe),
        BinOp::Gt => Some(BinaryOp::IGt),
        BinOp::Ge => Some(BinaryOp::IGe),
        _ => None,
    }
}

/// The six comparisons of two `str` operands (slice R1e): `seq`, `sne`, `slt`,
/// `sle`, `sgt` and `sge`, on the lexicographic order of the bytes.
fn string_comparison(op: BinOp) -> Option<BinaryOp> {
    match op {
        BinOp::Eq => Some(BinaryOp::SEq),
        BinOp::Ne => Some(BinaryOp::SNe),
        BinOp::Lt => Some(BinaryOp::SLt),
        BinOp::Le => Some(BinaryOp::SLe),
        BinOp::Gt => Some(BinaryOp::SGt),
        BinOp::Ge => Some(BinaryOp::SGe),
        _ => None,
    }
}

/// The bitwise operators and the shifts of the native entry, on `int`
/// operands only: `&`, `|`, `^`, `<<` and `>>`. The verification keeps to
/// the arithmetic fragment above.
fn bitwise_op(op: BinOp) -> Option<BinaryOp> {
    match op {
        BinOp::BitAnd => Some(BinaryOp::BAnd),
        BinOp::BitOr => Some(BinaryOp::BOr),
        BinOp::BitXor => Some(BinaryOp::BXor),
        BinOp::Shl => Some(BinaryOp::IShl),
        BinOp::Shr => Some(BinaryOp::IShr),
        _ => None,
    }
}

/// The type of the result of `op` in the fragment: `int` for an integer
/// literal or an integer operation (the unary `-` of the fragment), `bool`
/// for a comparison, `str` for a `const.str`, `none` for a `const.none` and
/// `dynamic` for the result of a call, which the frontend does not know.
fn value_type(op: &Op) -> Type {
    match op {
        Op::ConstInt(_) => Type::Int,
        Op::ConstFloat(_) => Type::Float,
        Op::ConstBool(_) => Type::Bool,
        Op::ConstStr(_) => Type::Str,
        Op::ConstNone => Type::None,
        Op::Unary { op, .. } => match op {
            IrUnaryOp::I2F | IrUnaryOp::FNeg => Type::Float,
            _ => Type::Int,
        },
        Op::Binary { op, .. } => match op {
            BinaryOp::IEq
            | BinaryOp::INe
            | BinaryOp::ILt
            | BinaryOp::ILe
            | BinaryOp::IGt
            | BinaryOp::IGe
            | BinaryOp::BEq
            | BinaryOp::BNe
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
            | BinaryOp::SGe => Type::Bool,
            // The rows whose result is a `float`: the true division of two
            // ints and the arithmetic on floats.
            BinaryOp::ITrueDiv
            | BinaryOp::FAdd
            | BinaryOp::FSub
            | BinaryOp::FMul
            | BinaryOp::FPow
            | BinaryOp::FDiv
            | BinaryOp::FFloorDiv
            | BinaryOp::FMod => Type::Float,
            _ => Type::Int,
        },
        Op::Call { .. } => Type::Dynamic,
        _ => Type::Dynamic,
    }
}

fn check_type(ty: &Option<TypeExpr>, span: Span) -> Result<(), Outside> {
    match ty {
        None => Ok(()),
        Some(TypeExpr::Name(name)) if name == "int" => Ok(()),
        Some(_) => Err(Outside::new("a type annotation other than `int`", span)),
    }
}

struct Pending {
    label: Label,
    params: Vec<Param>,
    instrs: Vec<Instruction>,
}

struct Builder<'a> {
    lines: &'a Lines,
    blocks: Vec<Block>,
    current: Pending,
    env: HashMap<String, ValueId>,
    /// The type of every value of the function, by value.
    types: HashMap<ValueId, Type>,
    fresh: usize,
    block_count: usize,
    /// The type of the value of every `return` with a value, in the order
    /// of the walk.
    returned: Vec<Type>,
    /// Whether a `return` without a value was met.
    returned_none: bool,
    dead: bool,
    /// The names of the parameters, in order: a `let` never shadows one.
    parameters: Vec<String>,
    /// The final value of every parameter at each return (decision D0024),
    /// by the index of the block that returns.
    at_return: BTreeMap<usize, Vec<ValueId>>,
    /// Whether the function has an `ensures` clause: it must return a value
    /// on every path.
    result_required: bool,
    /// The functions of the file and their number of parameters.
    callees: Vec<(String, usize)>,
    /// Whether a raising instruction was emitted: the function then has an
    /// `err` block.
    raising: bool,
    /// The native entry: the result type of every function defined before
    /// this one, which each call writes. `None` for the verification.
    results: Option<&'a HashMap<String, Type>>,
    /// The native entry, while the results of the file are being settled: a
    /// call of a function whose result is not known yet is open, not refused.
    provisional: bool,
    /// The values whose type is open (see `provisional`).
    unknown: HashSet<ValueId>,
    /// The values the translation knows to be strings at run time although
    /// their type is `dynamic`: the results of a concatenation (slice 3).
    built_strings: HashSet<ValueId>,
    /// The `while` loops being translated, innermost last.
    loops: Vec<Loop>,
    /// Whether a `return` gave a value whose type is open.
    returned_unknown: bool,
    /// The value of every `const.int` of the function, by value: the
    /// native entry decides the result type of `**` on two ints from the
    /// constant exponent (slice R1d).
    constants: HashMap<ValueId, i64>,
}

impl<'a> Builder<'a> {
    #[allow(clippy::too_many_arguments)]
    fn new(
        lines: &'a Lines,
        def: &FnDef,
        params: &[Param],
        callees: &[(String, usize)],
        results: Option<&'a HashMap<String, Type>>,
        provisional: bool,
        script: &mut Script,
        at: Position,
    ) -> Self {
        let mut env = HashMap::new();
        let mut types = HashMap::new();
        for (source, param) in def.params.iter().zip(params) {
            env.insert(source.name.clone(), param.name.clone());
            types.insert(param.name.clone(), param.ty.clone());
            script.parameter(&source.name, at);
        }
        Self {
            lines,
            blocks: Vec::new(),
            current: Pending {
                label: Label::new("entry".to_owned()),
                params: Vec::new(),
                instrs: Vec::new(),
            },
            env,
            types,
            fresh: 0,
            block_count: 0,
            returned: Vec::new(),
            returned_none: false,
            dead: false,
            parameters: def.params.iter().map(|param| param.name.clone()).collect(),
            at_return: BTreeMap::new(),
            result_required: def
                .contracts
                .iter()
                .any(|clause| matches!(clause.kind, ContractKind::Ensures)),
            callees: callees.to_vec(),
            raising: false,
            results,
            provisional,
            unknown: HashSet::new(),
            built_strings: HashSet::new(),
            loops: Vec::new(),
            returned_unknown: false,
            constants: HashMap::new(),
        }
    }

    /// Whether the function is translated for the native entry.
    fn executable(&self) -> bool {
        self.results.is_some()
    }

    /// `%v = op -> ty`: a value whose result type is written (R1).
    fn compute_typed(&mut self, prefix: &str, op: Op, ty: Type, span: Span) -> ValueId {
        let value = self.fresh_value(prefix);
        self.types.insert(value.clone(), ty.clone());
        self.emit(Some(value.clone()), Some(ty), op, span);
        value
    }

    /// A call of a function whose result is not settled: its type is open.
    fn compute_open(&mut self, prefix: &str, op: Op, span: Span) -> ValueId {
        let value = self.compute(prefix, op, span);
        self.unknown.insert(value.clone());
        value
    }

    /// Whether `value` is a box already.
    fn is_box(&self, value: &ValueId) -> bool {
        matches!(self.type_of(value), Type::Dynamic | Type::Union(_))
    }

    /// The condition of a control-flow construct of the native entry: a
    /// `bool` as is, an `int` through `truthy`, as the interpreter decides
    /// truthiness; a value of another type is outside the subset.
    fn condition(&mut self, expr: &Expr, script: &mut Script) -> Result<ValueId, Outside> {
        let value = self.expr(expr, script)?;
        // The verification keeps the value of the condition as it is.
        if self.results.is_none() {
            return Ok(value);
        }
        self.condition_of(value, expr.span)
    }

    /// The parameters that carry `carried` across a `while` loop, typed as
    /// the values they hold where the loop starts.
    fn carried_params(
        &mut self,
        carried: &[String],
        before: &HashMap<String, ValueId>,
    ) -> Result<Vec<Param>, Outside> {
        let mut params = Vec::new();
        for name in carried {
            let ty = match self.type_of(&before[name]) {
                Type::Int | Type::Bool => self.type_of(&before[name]),
                Type::Dynamic if self.provisional => Type::Int,
                ty => {
                    return Err(Outside::new(
                        &format!(
                            "the local `{name}`, which the loop assigns and which holds {}",
                            describe_type(&ty)
                        ),
                        Span::new(0, 0),
                    ));
                }
            };
            let value = self.fresh_value(&format!("{name}."));
            self.types.insert(value.clone(), ty.clone());
            params.push(Param { name: value, ty });
        }
        Ok(params)
    }

    /// The values of `carried` in `env`, as the arguments of an edge to a
    /// block whose parameters they are.
    fn carried_args(&mut self, carried: &[String], env: &HashMap<String, ValueId>) -> Vec<ValueId> {
        carried.iter().map(|name| env[name].clone()).collect()
    }

    /// The arguments of an edge to the block of a loop whose parameters are
    /// `params`: the values the carried names hold here, each of the type
    /// of its parameter.
    fn loop_args(
        &mut self,
        carried: &[String],
        params: &[Param],
        keyword: &str,
    ) -> Result<Vec<ValueId>, Outside> {
        let mut args = Vec::new();
        for (name, param) in carried.iter().zip(params) {
            let value = self.env[name].clone();
            if !self.unknown.contains(&value) && self.type_of(&value) != param.ty {
                return Err(Outside::new(
                    &format!(
                        "the local `{name}`, which the body of the `{keyword}` assigns a value of another type"
                    ),
                    Span::new(0, 0),
                ));
            }
            args.push(value);
        }
        Ok(args)
    }

    /// The arguments of the edge back to the header of the innermost loop:
    /// the values the carried names hold, and the counter of a `repeat` first.
    fn back_edge_args(&mut self) -> Result<Vec<ValueId>, Outside> {
        let Some(loopy) = self.loops.last() else {
            unreachable!("a loop is being translated");
        };
        let carried = loopy.carried.clone();
        let keyword = loopy.keyword;
        let counter = loopy.counter.clone();
        let skip = usize::from(counter.is_some());
        let params = loopy.head_params[skip..].to_vec();
        let mut args = self.loop_args(&carried, &params, keyword)?;
        if let Some(counter) = counter {
            args.insert(0, counter);
        }
        Ok(args)
    }

    /// The count of a `repeat`, evaluated once before the loop: an `int`. The
    /// interpreter refuses another type (`repeat count must be int`).
    fn repeat_count(&mut self, count: &Expr, script: &mut Script) -> Result<ValueId, Outside> {
        let total = self.expr(count, script)?;
        match self.type_of(&total) {
            Type::Int => Ok(total),
            // Open in a provisional pass; the final pass decides.
            Type::Dynamic if self.unknown.contains(&total) => Ok(total),
            ty => Err(Outside::new(
                &format!(
                    "a `repeat` count that is {}, where the count is an `int`",
                    describe_type(&ty)
                ),
                count.span,
            )),
        }
    }

    /// `while cond: body`, `until cond: body` and `repeat n: body`, with
    /// `break` and `continue` (the native entry), in the shape of the fixtures
    /// `while_loop` and `while_break_continue`: `head` receives the locals the
    /// body assigns, decides, and edges to `body` or to `exit` with the same
    /// locals; `continue` and the end of the body edge to `head`, `break` to
    /// `exit`. A local defined in the body lives in the body only. `until`
    /// swaps the two edges of the header. `repeat` counts: the counter is the
    /// first parameter of the header, starts at 0, and the body runs while it
    /// is below the count; the first value the body computes is the counter of
    /// the next iteration.
    fn loop_shape(
        &mut self,
        given: Head,
        body: &[Stmt],
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        let keyword = match &given {
            Head::Condition {
                inverted: false, ..
            } => "while",
            Head::Condition { inverted: true, .. } => "until",
            Head::Count(_) => "repeat",
        };
        let carried: Vec<String> = assigned_in(body)
            .into_iter()
            .filter(|name| self.env.contains_key(name))
            .collect();
        let before = self.env.clone();
        let loc = self.lines.loc(span.start);
        let head = self.fresh_label();
        let body_label = self.fresh_label();
        let exit = self.fresh_label();
        let carried_params = self.carried_params(&carried, &before)?;
        let exit_params = self.carried_params(&carried, &before)?;
        let mut args = self.carried_args(&carried, &before);
        let mut head_params = Vec::new();
        let total = match &given {
            Head::Count(count) => {
                let total = self.repeat_count(count, script)?;
                args.insert(0, self.compute("k", Op::ConstInt(0), span));
                let counter = self.fresh_value("k");
                self.types.insert(counter.clone(), Type::Int);
                head_params.push(Param {
                    name: counter,
                    ty: Type::Int,
                });
                Some(total)
            }
            Head::Condition { .. } => None,
        };
        head_params.extend(carried_params.iter().cloned());
        self.terminate(Terminator::Jump {
            target: head.clone(),
            args,
            loc,
        });
        self.start(head.clone());
        self.current.params = head_params.clone();
        // The header is a new block: each carried name refers to its
        // parameter of the header, as at the exit, so that the condition and
        // the body read the values of the current iteration and not the ones
        // the locals held where the loop starts.
        for (name, param) in carried.iter().zip(&carried_params) {
            self.env.insert(name.clone(), param.name.clone());
        }
        let cond = match &total {
            Some(total) => self.compute_typed(
                "t",
                Op::Binary {
                    op: BinaryOp::ILt,
                    lhs: head_params[0].name.clone(),
                    rhs: total.clone(),
                },
                Type::Bool,
                span,
            ),
            None => match &given {
                Head::Condition { condition, .. } => self.condition(condition, script)?,
                Head::Count(_) => unreachable!("a count was evaluated"),
            },
        };
        // The body is the `then` edge of the header, except for `until`.
        let exit_args = carried_params
            .iter()
            .map(|param| param.name.clone())
            .collect();
        let (then_edge, else_edge) = match &given {
            Head::Condition { inverted: true, .. } => (
                Edge {
                    target: exit.clone(),
                    args: exit_args,
                },
                Edge {
                    target: body_label.clone(),
                    args: Vec::new(),
                },
            ),
            _ => (
                Edge {
                    target: body_label.clone(),
                    args: Vec::new(),
                },
                Edge {
                    target: exit.clone(),
                    args: exit_args,
                },
            ),
        };
        self.terminate(Terminator::Br {
            cond,
            then_edge,
            else_edge,
            loc,
        });
        self.loops.push(Loop {
            head: head.clone(),
            head_params,
            exit: exit.clone(),
            exit_params,
            carried: carried.clone(),
            keyword,
            counter: None,
        });
        let exit_after = self
            .loops
            .last()
            .map(|loopy| loopy.exit_params.clone())
            .expect("the loop was pushed");
        self.start(body_label);
        if total.is_some() {
            let counter = self
                .loops
                .last()
                .map(|loopy| loopy.head_params[0].name.clone());
            let one = self.compute("k", Op::ConstInt(1), span);
            let next = self.compute(
                "t",
                Op::Binary {
                    op: BinaryOp::IAdd,
                    lhs: counter.expect("a `repeat` header has a counter"),
                    rhs: one,
                },
                span,
            );
            self.loops.last_mut().expect("the loop was pushed").counter = Some(next);
        }
        self.stmts(body, script)?;
        if !self.dead {
            let args = self.back_edge_args()?;
            self.terminate(Terminator::Jump {
                target: head.clone(),
                args,
                loc,
            });
        }
        self.loops.pop();
        self.start(exit);
        self.current.params = exit_after;
        self.env = before;
        for (index, name) in carried.iter().enumerate() {
            self.env
                .insert(name.clone(), self.current.params[index].name.clone());
        }
        Ok(())
    }

    /// `break` or `continue` of the innermost loop.
    fn leave_loop(&mut self, break_: bool, span: Span) -> Result<(), Outside> {
        let Some(loopy) = self.loops.last() else {
            return Err(Outside::new(
                if break_ {
                    "a `break` outside a loop"
                } else {
                    "a `continue` outside a loop"
                },
                span,
            ));
        };
        let (target, args) = if break_ {
            let carried = loopy.carried.clone();
            let params = loopy.exit_params.clone();
            let keyword = loopy.keyword;
            (
                loopy.exit.clone(),
                self.loop_args(&carried, &params, keyword)?,
            )
        } else {
            (loopy.head.clone(), self.back_edge_args()?)
        };
        self.terminate(Terminator::Jump {
            target,
            args,
            loc: self.lines.loc(span.start),
        });
        self.dead = true;
        Ok(())
    }

    /// `a and b` or `a or b` (the native entry): the left operand decides,
    /// and the right one is evaluated only when it gives the result, as the
    /// interpreter does. The value is one of the operands: the scalar of
    /// their common type when they have one, and a box of the union of
    /// their two types otherwise (the fixture `logic_short_circuit`).
    fn logical(
        &mut self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let lhs = self.expr(left, script)?;
        let cond = self.condition_of(lhs.clone(), left.span)?;
        let at = self.lines.position(span.start);
        let loc = self.lines.loc(span.start);
        let cond_local = self.fresh_name(".cond");
        script.local(&cond_local, at);
        let right_label = self.fresh_label();
        let short_label = self.fresh_label();
        let end = self.fresh_label();
        let (then_label, else_label) = if matches!(op, BinOp::And) {
            (right_label.clone(), short_label.clone())
        } else {
            (short_label.clone(), right_label.clone())
        };
        self.terminate(Terminator::Br {
            cond,
            then_edge: Edge {
                target: then_label,
                args: Vec::new(),
            },
            else_edge: Edge {
                target: else_label,
                args: Vec::new(),
            },
            loc,
        });
        let before = self.env.clone();
        let mark = script.mark();
        self.start(right_label);
        let rhs = self.expr(right, script)?;
        let lhs_unknown = self.unknown.contains(&lhs);
        let rhs_unknown = self.unknown.contains(&rhs);
        let lhs_ty = self.type_of(&lhs);
        let rhs_ty = self.type_of(&rhs);
        let same = !lhs_unknown && !rhs_unknown && lhs_ty == rhs_ty;
        let ty = if same {
            lhs_ty.clone()
        } else if lhs_unknown || rhs_unknown {
            Type::Dynamic
        } else {
            union_of(&[lhs_ty.clone(), rhs_ty.clone()]).map_err(|mut outside| {
                outside.span = span;
                outside
            })?
        };
        let right_arg = if same {
            rhs.clone()
        } else {
            self.boxed_as(&rhs, ty.clone(), right.span)
        };
        let after_right = self.fresh_label();
        let right_tail = self.take(after_right);
        let right_events = script.cut(mark);
        self.start(short_label);
        let short_arg = if same {
            lhs.clone()
        } else {
            self.boxed_as(&lhs, ty.clone(), left.span)
        };
        let after_short = self.fresh_label();
        let short_tail = self.take(after_short);
        let short_events = script.cut(mark);
        let value = self.fresh_value("v");
        self.types.insert(value.clone(), ty.clone());
        if lhs_unknown || rhs_unknown {
            self.unknown.insert(value.clone());
        }
        let jump = |args| Terminator::Jump {
            target: end.clone(),
            args,
            loc,
        };
        self.close(right_tail, jump(vec![right_arg]));
        self.close(short_tail, jump(vec![short_arg]));
        self.start(end);
        self.current.params = vec![Param {
            name: value.clone(),
            ty,
        }];
        self.env = before;
        script.branch(&cond_local, right_events, short_events, Vec::new(), at);
        Ok(value)
    }

    fn condition_of(&mut self, value: ValueId, span: Span) -> Result<ValueId, Outside> {
        match self.type_of(&value) {
            Type::Bool => Ok(value),
            Type::Int => {
                Ok(self.compute_typed("t", Op::Truthy { operand: value }, Type::Bool, span))
            }
            Type::Dynamic if self.unknown.contains(&value) => {
                // Open in a provisional pass; the final pass decides.
                Ok(self.compute_typed("t", Op::Truthy { operand: value }, Type::Bool, span))
            }
            ty => Err(Outside::new(
                &format!(
                    "a condition that is {}, where a condition is an `int` or a `bool`",
                    describe_type(&ty)
                ),
                span,
            )),
        }
    }

    fn boxed_as(&mut self, value: &ValueId, ty: Type, span: Span) -> ValueId {
        let boxed = self.fresh_value("t");
        self.types.insert(boxed.clone(), ty.clone());
        self.emit(
            Some(boxed.clone()),
            Some(ty),
            Op::Box {
                operand: value.clone(),
            },
            span,
        );
        boxed
    }

    fn is_parameter(&self, name: &str) -> bool {
        self.parameters.iter().any(|param| param == name)
    }

    /// Whether a function of the file is named `name`.
    fn is_function_of_file(&self, name: &str) -> bool {
        self.callees.iter().any(|(callee, _)| callee == name)
    }

    fn fresh_name(&mut self, prefix: &str) -> String {
        self.fresh += 1;
        format!("{prefix}{}", self.fresh)
    }

    fn fresh_value(&mut self, prefix: &str) -> ValueId {
        ValueId::new(self.fresh_name(prefix))
    }

    fn fresh_label(&mut self) -> Label {
        self.block_count += 1;
        Label::new(format!("b{}", self.block_count))
    }

    fn start(&mut self, label: Label) {
        self.current = Pending {
            label,
            params: Vec::new(),
            instrs: Vec::new(),
        };
        self.dead = false;
    }

    fn emit(&mut self, result: Option<ValueId>, ty: Option<Type>, op: Op, span: Span) {
        self.raising |= raises(&op);
        self.current.instrs.push(Instruction {
            result,
            ty,
            op,
            loc: self.lines.loc(span.start),
        });
    }

    fn compute(&mut self, prefix: &str, op: Op, span: Span) -> ValueId {
        let value = self.fresh_value(prefix);
        self.types.insert(value.clone(), value_type(&op));
        if let Op::ConstInt(number) = op {
            self.constants.insert(value.clone(), number);
        }
        self.emit(Some(value.clone()), None, op, span);
        value
    }

    /// `%b = box %v -> dynamic`: the box of a value which is not one. The
    /// written result type selects the lowering (R1).
    fn boxed(&mut self, value: &ValueId, span: Span) -> ValueId {
        let boxed = self.fresh_value("t");
        self.types.insert(boxed.clone(), Type::Dynamic);
        self.emit(
            Some(boxed.clone()),
            Some(Type::Dynamic),
            Op::Box {
                operand: value.clone(),
            },
            span,
        );
        boxed
    }

    /// The type of `value`: the one its operation gave it, and `dynamic`
    /// for a value the builder did not define.
    fn type_of(&self, value: &ValueId) -> Type {
        self.types.get(value).cloned().unwrap_or(Type::Dynamic)
    }

    /// The type of every parameter and every local, by name, as the name
    /// holds it where the body ends.
    fn locals(&self) -> BTreeMap<String, Type> {
        self.env
            .iter()
            .map(|(name, value)| (name.clone(), self.type_of(value)))
            .collect()
    }

    /// Takes the open block; the next statements go to a new block.
    fn take(&mut self, next: Label) -> Pending {
        std::mem::replace(
            &mut self.current,
            Pending {
                label: next,
                params: Vec::new(),
                instrs: Vec::new(),
            },
        )
    }

    fn close(&mut self, pending: Pending, term: Terminator) {
        self.blocks.push(Block {
            label: pending.label,
            params: pending.params,
            instrs: pending.instrs,
            term,
        });
    }

    /// Records the final value of every parameter at the return that ends
    /// the open block (decision D0024). The value of a parameter is the
    /// value its name has here, as for a local.
    fn record_return(&mut self) {
        let block = self.blocks.len();
        let values = self
            .parameters
            .iter()
            .map(|name| self.env[name].clone())
            .collect();
        self.at_return.insert(block, values);
    }

    /// Ends the open block with `term`; the next statements go to a block no
    /// edge reaches.
    fn terminate(&mut self, term: Terminator) {
        let next = self.fresh_label();
        let pending = self.take(next);
        self.close(pending, term);
    }

    /// Ends the function. The open block is the one `terminate` left after
    /// the last `return`: no edge reaches it and it holds nothing, so it is
    /// left out; a `ret` there would return no value in a function that
    /// returns one. A function with a raising instruction has one `err`
    /// block, which holds `ret_err` alone (`TYPED_IR.md`, section 5 and V6).
    /// The caller sets the result type.
    fn finish(mut self, def: &FnDef, params: Vec<Param>) -> Function {
        if self.raising {
            self.blocks.push(Block {
                label: Label::new("err".to_owned()),
                params: Vec::new(),
                instrs: Vec::new(),
                term: Terminator::RetErr,
            });
        }
        Function {
            name: FnName::new(def.name.clone()),
            params,
            result: Type::None,
            loc: None,
            slots: Vec::new(),
            blocks: self.blocks,
        }
    }

    fn name(&mut self, name: &str, span: Span, script: &mut Script) -> Result<ValueId, Outside> {
        let value = self.env.get(name).cloned().ok_or_else(|| {
            Outside::new(
                &format!("`{name}`, which is neither a parameter nor a local of the function"),
                span,
            )
        })?;
        script.read(name, self.lines.position(span.start));
        Ok(value)
    }

    fn stmts(&mut self, list: &[Stmt], script: &mut Script) -> Result<(), Outside> {
        for stmt in list {
            if self.dead {
                return Ok(());
            }
            match &stmt.node {
                StmtKind::Pass => {}
                // The parser turns the implicit return into a `return`; a bare
                // expression that remains is evaluated and its value dropped.
                StmtKind::Expr(expr) => {
                    // The print service whose value is dropped is the
                    // statement of the listings: the instruction alone.
                    if let Some(args) = self.print_call(expr) {
                        self.print(expr, args, script)?;
                    } else {
                        self.expr(expr, script)?;
                    }
                }
                _ => self.stmt(stmt, script)?,
            }
        }
        Ok(())
    }

    fn stmt(&mut self, stmt: &Stmt, script: &mut Script) -> Result<(), Outside> {
        let span = stmt.span;
        let at = self.lines.position(span.start);
        match &stmt.node {
            StmtKind::Let { name, ty, value } => {
                if self.is_parameter(name) {
                    return Err(Outside::new(
                        &format!("a `let` that shadows the parameter `{name}`"),
                        span,
                    ));
                }
                check_type(ty, span)?;
                let value = self.expr(value, script)?;
                self.env.insert(name.clone(), value);
                script.local(name, at);
                Ok(())
            }
            StmtKind::Assign { target, value } => {
                let AssignTarget::Name(name) = target else {
                    return Err(Outside::new("an assignment to an index or a field", span));
                };
                // The native entry defines a name nothing defined yet, as the
                // interpreter does (`x = 1` at the top level of a file).
                if !self.env.contains_key(name) && !self.executable() {
                    return Err(Outside::new(
                        &format!("an assignment to `{name}`, which is not a local of the function"),
                        span,
                    ));
                }
                // A parameter is assigned as a local is (decision D0024):
                // its name then names the new value on the paths that follow.
                if let ExprKind::Name(source) = &value.node {
                    let source_value = self.name(source, value.span, script)?;
                    self.env.insert(name.clone(), source_value);
                    script.copy(name, source, at);
                } else {
                    let value = self.expr(value, script)?;
                    self.env.insert(name.clone(), value);
                    script.write(name, at);
                }
                Ok(())
            }
            StmtKind::AugAssign { target, op, value } => {
                let Some(current) = self.env.get(target).cloned() else {
                    return Err(Outside::new(
                        &format!(
                            "an augmented assignment to `{target}`, which is not a local of the function"
                        ),
                        span,
                    ));
                };
                script.read(target, at);
                let rhs = self.expr(value, script)?;
                let result = self.binary(*op, current, rhs, span)?;
                self.env.insert(target.clone(), result);
                script.write(target, at);
                Ok(())
            }
            StmtKind::Return(value) => self.return_value(value.as_ref(), script, span),
            StmtKind::If {
                condition,
                then_body,
                elif_clauses,
                else_body,
            } => self.if_chain(
                condition,
                then_body,
                elif_clauses,
                else_body.as_deref(),
                span,
                script,
                false,
            ),
            StmtKind::While { condition, body } if self.executable() => self.loop_shape(
                Head::Condition {
                    condition,
                    inverted: false,
                },
                body,
                span,
                script,
            ),
            StmtKind::Until { condition, body } if self.executable() => self.loop_shape(
                Head::Condition {
                    condition,
                    inverted: true,
                },
                body,
                span,
                script,
            ),
            StmtKind::Repeat { count, body } if self.executable() => {
                self.loop_shape(Head::Count(count), body, span, script)
            }
            // `unless cond: body else: other` is an `if` whose edges are swapped.
            StmtKind::Unless {
                condition,
                body,
                else_body,
            } if self.executable() => self.if_chain(
                condition,
                body,
                &[],
                else_body.as_deref(),
                span,
                script,
                true,
            ),
            StmtKind::Break if self.executable() => self.leave_loop(true, span),
            StmtKind::Continue if self.executable() => self.leave_loop(false, span),
            _ => Err(Outside::new(&describe_stmt(stmt), span)),
        }
    }

    fn return_value(
        &mut self,
        expr: Option<&Expr>,
        script: &mut Script,
        span: Span,
    ) -> Result<(), Outside> {
        // A path that returns no value is not a path whose `result` an
        // `ensures` clause could state.
        if expr.is_none() && self.result_required {
            return Err(Outside::new(
                "a `return` without a value, in a function that has an `ensures` clause",
                span,
            ));
        }
        // `return print(x)` returns the null value (PRN-1): the print is
        // emitted, and the native entry has no constant for the value.
        let printed = match expr {
            Some(expr) if self.executable() && self.print_call(expr).is_some() => {
                let args = self.print_call(expr).expect("a call of `print`");
                self.print(expr, args, script)?;
                true
            }
            _ => false,
        };
        let value = match expr {
            Some(expr) if !printed => Some(self.expr(expr, script)?),
            _ => None,
        };
        let at = self.lines.position(span.start);
        match expr.filter(|_| !printed).map(|expr| &expr.node) {
            Some(ExprKind::Name(name)) => script.return_(Some(name), at),
            Some(_) => {
                let temp = self.fresh_name(".ret");
                script.local(&temp, at);
                script.return_(Some(&temp), at);
            }
            None => script.return_(None, at),
        }
        match &value {
            Some(value) if self.unknown.contains(value) => self.returned_unknown = true,
            Some(value) => self.returned.push(self.type_of(value)),
            None => self.returned_none = true,
        }
        self.record_return();
        self.terminate(Terminator::Ret {
            value,
            loc: self.lines.loc(span.start),
        });
        self.dead = true;
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn if_chain(
        &mut self,
        condition: &Expr,
        then_body: &[Stmt],
        elifs: &[(Expr, Vec<Stmt>)],
        else_body: Option<&[Stmt]>,
        span: Span,
        script: &mut Script,
        unless: bool,
    ) -> Result<(), Outside> {
        let cond = self.condition(condition, script)?;
        let at = self.lines.position(span.start);
        let loc = self.lines.loc(span.start);
        let cond_local = self.fresh_name(".cond");
        script.local(&cond_local, at);
        let then_label = self.fresh_label();
        let else_label = self.fresh_label();
        let merge = self.fresh_label();
        // `unless` runs its body when the condition is false: the two edges
        // are swapped.
        let (then_target, else_target) = if unless {
            (else_label.clone(), then_label.clone())
        } else {
            (then_label.clone(), else_label.clone())
        };
        self.terminate(Terminator::Br {
            cond,
            then_edge: Edge {
                target: then_target,
                args: Vec::new(),
            },
            else_edge: Edge {
                target: else_target,
                args: Vec::new(),
            },
            loc,
        });
        let before = self.env.clone();
        let mark = script.mark();

        self.start(then_label);
        let then_result = self.stmts(then_body, script);
        let env_then = std::mem::replace(&mut self.env, before.clone());
        let next = self.fresh_label();
        let then_tail = self.take(next);
        let then_events = script.cut(mark);
        let then_dead = self.dead;

        self.start(else_label);
        let else_result = match elifs.split_first() {
            Some((first, rest)) => {
                self.if_chain(&first.0, &first.1, rest, else_body, span, script, false)
            }
            None => match else_body {
                Some(body) => self.stmts(body, script),
                None => Ok(()),
            },
        };
        let env_else = std::mem::replace(&mut self.env, before.clone());
        let next = self.fresh_label();
        let else_tail = self.take(next);
        let else_events = script.cut(mark);
        let else_dead = self.dead;

        then_result?;
        else_result?;

        let mut names: Vec<String> = env_then.keys().chain(env_else.keys()).cloned().collect();
        names.sort();
        names.dedup();
        let mut params = Vec::new();
        let mut then_args = Vec::new();
        let mut else_args = Vec::new();
        let mut merged = Vec::new();
        for name in names {
            match (env_then.get(&name), env_else.get(&name)) {
                (Some(then_value), Some(else_value)) if then_value == else_value => {}
                (Some(then_value), Some(else_value)) => {
                    let value = self.fresh_value(&format!("{name}."));
                    // The parameter has the type of the two values when
                    // they agree, and `dynamic` otherwise.
                    let ty = self.type_of(then_value);
                    let ty = if ty == self.type_of(else_value) {
                        ty
                    } else {
                        Type::Dynamic
                    };
                    params.push(Param {
                        name: value.clone(),
                        ty: ty.clone(),
                    });
                    self.types.insert(value.clone(), ty);
                    then_args.push(then_value.clone());
                    else_args.push(else_value.clone());
                    merged.push((name, value));
                }
                _ => {
                    return Err(Outside::new(
                        &format!("the local `{name}`, defined in one arm of an `if` only"),
                        span,
                    ));
                }
            }
        }
        let jump = |args| Terminator::Jump {
            target: merge.clone(),
            args,
            loc,
        };
        // The native entry: when every arm returns, no edge reaches the
        // merge; the arms are left as they ended, and the function does not
        // end without a `return`.
        let all_dead = then_dead && else_dead && self.executable();
        if !all_dead {
            self.close(then_tail, jump(then_args));
            self.close(else_tail, jump(else_args));
        }
        self.start(merge);
        self.current.params = params;
        let merged_names: Vec<String> = merged.iter().map(|(name, _)| name.clone()).collect();
        for (name, value) in merged {
            self.env.insert(name, value);
        }
        if all_dead {
            self.dead = true;
        }
        script.branch(&cond_local, then_events, else_events, merged_names, at);
        Ok(())
    }

    /// `a if cond else b` (the native entry): the condition decides which arm
    /// is evaluated, and only that one is; the value is the scalar of the
    /// common type of the arms, and a box of the union of their two types
    /// otherwise, as for `and` and `or`.
    fn if_expr(
        &mut self,
        condition: &Expr,
        then_expr: &Expr,
        else_expr: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let cond = self.condition(condition, script)?;
        let at = self.lines.position(span.start);
        let loc = self.lines.loc(span.start);
        let cond_local = self.fresh_name(".cond");
        script.local(&cond_local, at);
        let then_label = self.fresh_label();
        let else_label = self.fresh_label();
        let end = self.fresh_label();
        self.terminate(Terminator::Br {
            cond,
            then_edge: Edge {
                target: then_label.clone(),
                args: Vec::new(),
            },
            else_edge: Edge {
                target: else_label.clone(),
                args: Vec::new(),
            },
            loc,
        });
        let before = self.env.clone();
        let mark = script.mark();
        self.start(then_label);
        let then_value = self.expr(then_expr, script)?;
        let next = self.fresh_label();
        let then_tail = self.take(next);
        let then_events = script.cut(mark);
        self.start(else_label);
        let else_value = self.expr(else_expr, script)?;
        let next = self.fresh_label();
        let else_tail = self.take(next);
        let else_events = script.cut(mark);
        let unknown = self.unknown.contains(&then_value) || self.unknown.contains(&else_value);
        let same = !unknown && self.type_of(&then_value) == self.type_of(&else_value);
        let ty = if same {
            self.type_of(&then_value)
        } else if unknown {
            Type::Dynamic
        } else {
            union_of(&[self.type_of(&then_value), self.type_of(&else_value)]).map_err(
                |mut outside| {
                    outside.span = span;
                    outside
                },
            )?
        };
        let arm = |builder: &mut Self, value: &ValueId, at: Span| {
            if same {
                value.clone()
            } else {
                builder.boxed_as(value, ty.clone(), at)
            }
        };
        let then_arg = arm(self, &then_value, then_expr.span);
        let else_arg = arm(self, &else_value, else_expr.span);
        let value = self.fresh_value("v");
        self.types.insert(value.clone(), ty.clone());
        if unknown {
            self.unknown.insert(value.clone());
        }
        let jump = |args| Terminator::Jump {
            target: end.clone(),
            args,
            loc,
        };
        self.close(then_tail, jump(vec![then_arg]));
        self.close(else_tail, jump(vec![else_arg]));
        self.start(end);
        self.current.params = vec![Param {
            name: value.clone(),
            ty,
        }];
        self.env = before;
        script.branch(&cond_local, then_events, else_events, Vec::new(), at);
        Ok(value)
    }

    /// An operand of an arithmetic operation or a comparison on floats: an
    /// `int` becomes one with `i2f` (the conversion `as f64` of the
    /// interpreter), a `float` stays.
    fn as_float(&mut self, operand: &ValueId, span: Span) -> Result<ValueId, Outside> {
        match self.type_of(operand) {
            Type::Float => Ok(operand.clone()),
            Type::Int => Ok(self.compute(
                "t",
                Op::Unary {
                    op: IrUnaryOp::I2F,
                    operand: operand.clone(),
                },
                span,
            )),
            ty => Err(Outside::new(
                &format!(
                    "an operand that is {}, where the operator takes an `int` or a `float`",
                    describe_type(&ty)
                ),
                span,
            )),
        }
    }

    /// `a ** b` on two `int` operands (slice R1d), as the interpreter decides
    /// it: a negative exponent gives the `float` `powf(a, b)`; otherwise the
    /// result is the wrapping power, an `int`. The verifier admits
    /// `ipow -> int` only for a constant exponent of at least 0 (V10), so two
    /// constants fold to their `const.int` and an exponent that is not a
    /// constant is refused by name.
    fn int_power(&mut self, lhs: ValueId, rhs: ValueId, span: Span) -> Result<ValueId, Outside> {
        let base = self.constants.get(&lhs).copied();
        let exponent = self.constants.get(&rhs).copied();
        match (base, exponent) {
            (Some(base), Some(exponent)) if exponent >= 0 => {
                Ok(self.compute("k", Op::ConstInt(wrapping_pow(base, exponent as u64)), span))
            }
            (_, Some(exponent)) if exponent < 0 => {
                let lhs = self.as_float(&lhs, span)?;
                let rhs = self.as_float(&rhs, span)?;
                Ok(self.compute(
                    "t",
                    Op::Binary {
                        op: BinaryOp::FPow,
                        lhs,
                        rhs,
                    },
                    span,
                ))
            }
            (_, Some(_)) => Ok(self.compute_typed(
                "t",
                Op::Binary {
                    op: BinaryOp::IPow,
                    lhs,
                    rhs,
                },
                Type::Int,
                span,
            )),
            _ => Err(Outside::new(
                "the operator `**` on two ints whose exponent is not a constant: its result is an `int` or a `float`",
                span,
            )),
        }
    }

    /// `float(x)`, the conversion of the interpreter (slice R1d): of a string
    /// literal the `const.float` of the number it names, parsed as the
    /// interpreter parses it; of an `int` value its `i2f`; of a `float` the
    /// value itself. Anything else is refused by name.
    fn float_conversion(
        &mut self,
        args: &[Expr],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let [arg] = args else {
            return Err(Outside::new(
                &format!(
                    "a call of `{FLOAT_CONVERSION}` with {} arguments, where the conversion takes one",
                    args.len()
                ),
                span,
            ));
        };
        if let ExprKind::Str(text) = &arg.node {
            return match text.trim().parse::<f64>() {
                Ok(value) => Ok(self.compute("k", Op::ConstFloat(value), span)),
                Err(_) => Err(Outside::new(
                    &format!(
                        "the conversion by `{FLOAT_CONVERSION}` of the string {text:?}, which names no number"
                    ),
                    span,
                )),
            };
        }
        let value = self.expr(arg, script)?;
        match self.type_of(&value) {
            Type::Float => Ok(value),
            Type::Int => Ok(self.compute(
                "t",
                Op::Unary {
                    op: IrUnaryOp::I2F,
                    operand: value,
                },
                span,
            )),
            ty => Err(Outside::new(
                &format!(
                    "the conversion by `{FLOAT_CONVERSION}` of {}",
                    describe_type(&ty)
                ),
                span,
            )),
        }
    }

    fn binary(
        &mut self,
        op: BinOp,
        lhs: ValueId,
        rhs: ValueId,
        span: Span,
    ) -> Result<ValueId, Outside> {
        let op_ast = op;
        // The native entry (slices R1c and R1d): `/` is the true division and
        // a float operand makes the arithmetic and the comparisons operations
        // on floats. Two ints divide through `itrue_div` and take their power
        // through `int_power`; otherwise each operand becomes a `float`. A
        // value whose type is open waits for the settled pass, like the
        // integer operators.
        if self.executable() && !self.unknown.contains(&lhs) && !self.unknown.contains(&rhs) {
            let lty = self.type_of(&lhs);
            let rty = self.type_of(&rhs);
            let numeric = |ty: &Type| matches!(ty, Type::Int | Type::Float);
            // Slice 3 (AZ-0099): `+` on two strings the translation knows
            // builds a string at run time on the managed heap: a `str`
            // value, or the result of an earlier concatenation.
            if matches!(op, BinOp::Add) && self.is_string(&lhs) && self.is_string(&rhs) {
                return self.string_concatenation(lhs, rhs, span);
            }
            // Slice R1e: the six comparisons on two `str` operands are the
            // string comparisons of the Typed IR; a `str` with a value of
            // another type falls through to the refusal by name.
            if lty == Type::Str
                && rty == Type::Str
                && let Some(row) = string_comparison(op)
            {
                return Ok(self.compute("t", Op::Binary { op: row, lhs, rhs }, span));
            }
            if matches!(op, BinOp::Pow) && lty == Type::Int && rty == Type::Int {
                return self.int_power(lhs, rhs, span);
            }
            let float_op = match op {
                BinOp::Add => Some(BinaryOp::FAdd),
                BinOp::Sub => Some(BinaryOp::FSub),
                BinOp::Mul => Some(BinaryOp::FMul),
                BinOp::Div => Some(BinaryOp::FDiv),
                BinOp::FloorDiv => Some(BinaryOp::FFloorDiv),
                BinOp::Mod => Some(BinaryOp::FMod),
                BinOp::Pow => Some(BinaryOp::FPow),
                BinOp::Eq => Some(BinaryOp::FEq),
                BinOp::Ne => Some(BinaryOp::FNe),
                BinOp::Lt => Some(BinaryOp::FLt),
                BinOp::Le => Some(BinaryOp::FLe),
                BinOp::Gt => Some(BinaryOp::FGt),
                BinOp::Ge => Some(BinaryOp::FGe),
                _ => None,
            };
            let both_ints = lty == Type::Int && rty == Type::Int;
            if let Some(ir_op) = float_op.filter(|_| numeric(&lty) && numeric(&rty) && !both_ints) {
                let lhs = self.as_float(&lhs, span)?;
                let rhs = self.as_float(&rhs, span)?;
                return Ok(self.compute(
                    "t",
                    Op::Binary {
                        op: ir_op,
                        lhs,
                        rhs,
                    },
                    span,
                ));
            }
            if matches!(op, BinOp::Div) && both_ints {
                return Ok(self.compute(
                    "t",
                    Op::Binary {
                        op: BinaryOp::ITrueDiv,
                        lhs,
                        rhs,
                    },
                    span,
                ));
            }
        }
        let op = match binary_op(op) {
            Some(op) => Some(op),
            // The native entry lowers the bitwise operators and the shifts too.
            None if self.executable() => bitwise_op(op),
            None => None,
        }
        .ok_or_else(|| Outside::new(&format!("the operator `{}`", crate::op_name(op)), span))?;
        // The native entry lowers the integer operators on ints only; the
        // operators on floats went through the rules above.
        if self.executable() {
            for operand in [&lhs, &rhs] {
                let ty = self.type_of(operand);
                if ty != Type::Int && !self.unknown.contains(operand) {
                    return Err(Outside::new(
                        &format!(
                            "the operator `{}` on {}",
                            crate::op_name(op_ast),
                            describe_type(&ty)
                        ),
                        span,
                    ));
                }
            }
        }
        Ok(self.compute("t", Op::Binary { op, lhs, rhs }, span))
    }

    /// Whether `value` is a string the translation knows: a `str` value, or
    /// the `dynamic` result of a concatenation.
    fn is_string(&self, value: &ValueId) -> bool {
        self.type_of(value) == Type::Str || self.built_strings.contains(value)
    }

    /// The concatenation of two strings (slice 3): each operand as a box,
    /// `box -> dynamic` for a `str` value and the box of a `dynamic` one,
    /// then `dyn.binop AZOP_ADD` on the two boxes (4.11), which the backend
    /// lowers through R18. The result has the type `dynamic` and is recorded
    /// as a string, so it prints as a box and concatenates again. It does
    /// not cross a function boundary: the backend refuses that.
    fn string_concatenation(
        &mut self,
        lhs: ValueId,
        rhs: ValueId,
        span: Span,
    ) -> Result<ValueId, Outside> {
        let lhs = if self.type_of(&lhs) == Type::Str {
            self.boxed_as(&lhs, Type::Dynamic, span)
        } else {
            lhs
        };
        let rhs = if self.type_of(&rhs) == Type::Str {
            self.boxed_as(&rhs, Type::Dynamic, span)
        } else {
            rhs
        };
        let result = self.compute_typed(
            "t",
            Op::DynBinop {
                op: OperatorCode::Add,
                lhs,
                rhs,
            },
            Type::Dynamic,
            span,
        );
        self.built_strings.insert(result.clone());
        Ok(result)
    }

    fn call(&mut self, expr: &Expr, script: &mut Script) -> Result<ValueId, Outside> {
        let ExprKind::Call {
            callee,
            args,
            kwargs,
        } = &expr.node
        else {
            return Err(Outside::new(&describe_expr(expr), expr.span));
        };
        let ExprKind::Name(name) = &callee.node else {
            return Err(Outside::new("a call whose callee is not a name", expr.span));
        };
        if !kwargs.is_empty() {
            return Err(Outside::new("a call with keyword arguments", expr.span));
        }
        if self.env.contains_key(name) {
            return Err(Outside::new(
                &format!("a call of `{name}`, which is a local of the function"),
                expr.span,
            ));
        }
        if let Some(args) = self.print_call(expr) {
            // The value of `print(...)` is the null value (PRN-1), which the
            // native entry has no constant for.
            if self.executable() {
                return Err(Outside::new(
                    &format!("the value of `{PRINT}(...)`, which is the null value"),
                    expr.span,
                ));
            }
            self.print(expr, args, script)?;
            return Ok(self.compute("k", Op::ConstNone, expr.span));
        }
        // `float(x)` is the conversion of the interpreter when no function of
        // the file is named `float` (slice R1d).
        if self.executable() && name == FLOAT_CONVERSION && !self.is_function_of_file(name) {
            return self.float_conversion(args, expr.span, script);
        }
        // A function of another file, or no function at all, stays in the
        // model as a call to an unknown callee: the analysis answers UNKNOWN.
        // The native entry calls the functions of the file only.
        match self.callees.iter().find(|(callee, _)| callee == name) {
            Some((_, arity)) if *arity == args.len() => {}
            Some((_, arity)) => {
                return Err(Outside::new(
                    &format!(
                        "a call of `{name}` with {} argument{}, which takes {arity}",
                        args.len(),
                        if args.len() == 1 { "" } else { "s" }
                    ),
                    expr.span,
                ));
            }
            None if self.executable() => {
                return Err(Outside::new(
                    &format!("a call of `{name}`, which is not a function of the file"),
                    expr.span,
                ));
            }
            None => {}
        }
        let mut values = Vec::new();
        for arg in args {
            values.push(self.expr(arg, script)?);
        }
        let call = Op::Call {
            callee: FnName::new(name.clone()),
            args: values,
        };
        Ok(match self.results {
            Some(results) => match results.get(name).cloned() {
                Some(ty) => self.compute_typed("t", call, ty, expr.span),
                None if self.provisional => self.compute_open("t", call, expr.span),
                None => {
                    return Err(Outside::new(
                        &format!("the result of `{name}`, which no `return` of the file states"),
                        expr.span,
                    ));
                }
            },
            None => self.compute("t", call, expr.span),
        })
    }

    /// The arguments of `expr` when it is a call of the built-in `print`
    /// (T27, step 6): the callee is the name, no keyword argument is given,
    /// and no parameter or local of the function and no function of the file
    /// binds the name. Such a call is the print service; a call that a
    /// binding of the name precedes is a call of that binding, which the
    /// fragment decides elsewhere.
    fn print_call<'e>(&self, expr: &'e Expr) -> Option<&'e [Expr]> {
        let ExprKind::Call {
            callee,
            args,
            kwargs,
        } = &expr.node
        else {
            return None;
        };
        let ExprKind::Name(name) = &callee.node else {
            return None;
        };
        (kwargs.is_empty()
            && name == PRINT
            && !self.env.contains_key(name)
            && !self.is_function_of_file(name))
        .then_some(args.as_slice())
    }

    /// Emits the print service for the call `expr` of `print` with `args`
    /// (`TYPED_IR.md`, 4.10): the value of the one argument, boxed unless it
    /// is a box already (a `dynamic` value, TYPE_MODEL section 12, step 8),
    /// then `print`, which defines no value. The box carries the location of
    /// the expression boxed and the instruction the `?` (or `print`) token
    /// (`TYPED_IR.md`, 4.13).
    fn print(&mut self, expr: &Expr, args: &[Expr], script: &mut Script) -> Result<(), Outside> {
        let [arg] = args else {
            return Err(Outside::new(
                &format!(
                    "a call of `{PRINT}` with {} arguments, where the Typed IR prints one value per instruction",
                    args.len()
                ),
                expr.span,
            ));
        };
        let value = match print_literal(arg) {
            Some(Op::ConstNone) if self.executable() => {
                return Err(Outside::new(
                    "the value `none` written as a literal, which the native entry does not translate",
                    arg.span,
                ));
            }
            Some(op) => self.compute("k", op, arg.span),
            None => self.expr(arg, script)?,
        };
        let boxed = if self.is_box(&value) {
            value
        } else {
            self.boxed(&value, arg.span)
        };
        self.emit(None, None, Op::Print { operand: boxed }, expr.span);
        Ok(())
    }

    fn expr(&mut self, expr: &Expr, script: &mut Script) -> Result<ValueId, Outside> {
        let span = expr.span;
        match &expr.node {
            ExprKind::Int(value) => Ok(self.compute("k", Op::ConstInt(*value), span)),
            // A float literal is a value of the native entry (slice R1d), as
            // an int literal is; the verification keeps to its fragment.
            ExprKind::Float(value) if self.executable() => {
                Ok(self.compute("k", Op::ConstFloat(*value), span))
            }
            ExprKind::Bool(value) if self.executable() => {
                Ok(self.compute("k", Op::ConstBool(*value), span))
            }
            // A string literal is a value of the native entry (ABI 3.3): it
            // is returned, bound, or chosen by a branch.
            ExprKind::Str(text) if self.executable() => {
                Ok(self.compute("k", Op::ConstStr(text.clone()), span))
            }
            // `not x` is the negation of the truthiness of `x`: `beq` of the
            // condition and `false` (the verifier gives `bnot` an `int`
            // operand only, so the negation of a bool is a comparison).
            ExprKind::UnaryOp {
                op: UnaryOp::Not,
                operand,
            } if self.executable() => {
                let value = self.expr(operand, script)?;
                let truth = self.condition_of(value, operand.span)?;
                let no = self.compute("k", Op::ConstBool(false), span);
                Ok(self.compute(
                    "t",
                    Op::Binary {
                        op: BinaryOp::BEq,
                        lhs: truth,
                        rhs: no,
                    },
                    span,
                ))
            }
            ExprKind::UnaryOp {
                op: UnaryOp::BitNot,
                operand,
            } if self.executable() => {
                let value = self.expr(operand, script)?;
                let ty = self.type_of(&value);
                if ty != Type::Int && !self.unknown.contains(&value) {
                    return Err(Outside::new(
                        &format!("the operator `~` on {}", describe_type(&ty)),
                        span,
                    ));
                }
                Ok(self.compute(
                    "t",
                    Op::Unary {
                        op: IrUnaryOp::BNot,
                        operand: value,
                    },
                    span,
                ))
            }
            ExprKind::IfExpr {
                condition,
                then_expr,
                else_expr,
            } if self.executable() => self.if_expr(condition, then_expr, else_expr, span, script),
            ExprKind::Name(name) => self.name(name, span, script),
            ExprKind::UnaryOp {
                op: UnaryOp::Neg,
                operand,
            } => {
                // The negation of a literal is a literal, when it fits: an
                // int of the fragment, a float of the native entry.
                let literal = match (&operand.node, self.executable()) {
                    (ExprKind::Int(value), _) => value.checked_neg().map(Op::ConstInt),
                    (ExprKind::Float(value), true) => Some(Op::ConstFloat(-*value)),
                    _ => None,
                };
                if let Some(literal) = literal {
                    return Ok(self.compute("k", literal, span));
                }
                let operand = self.expr(operand, script)?;
                // The unary `-` of a float value is `fneg` (slice R1d).
                let op = if self.executable() && self.type_of(&operand) == Type::Float {
                    IrUnaryOp::FNeg
                } else {
                    IrUnaryOp::INeg
                };
                Ok(self.compute("t", Op::Unary { op, operand }, span))
            }
            ExprKind::BinOp { left, op, right }
                if self.executable() && matches!(op, BinOp::And | BinOp::Or) =>
            {
                self.logical(*op, left, right, span, script)
            }
            ExprKind::BinOp { left, op, right } => {
                let lhs = self.expr(left, script)?;
                let rhs = self.expr(right, script)?;
                self.binary(*op, lhs, rhs, span)
            }
            ExprKind::Call { .. } => self.call(expr, script),
            ExprKind::Slice {
                object,
                start,
                end,
                step,
            } => {
                // A slice of a `str` literal with literal bounds cannot fail
                // and costs one `const.str` (LANGUAGE_TRANSFORM, section 3);
                // every other slice allocates and stays outside the fragment
                // of slice 0, with the refusal of today.
                match fold_str_slice(object, start.as_deref(), end.as_deref(), step.as_deref()) {
                    Some(text) => Ok(self.compute("k", Op::ConstStr(text), span)),
                    None => Err(Outside::new(&describe_expr(expr), span)),
                }
            }
            _ => Err(Outside::new(&describe_expr(expr), span)),
        }
    }
}

/// An ownership fact of the fragment, before its position in the body is
/// known to the builder.
#[derive(Debug)]
enum Event {
    Parameter {
        name: String,
        at: Position,
    },
    Local {
        name: String,
        at: Position,
    },
    Write {
        name: String,
        at: Position,
    },
    Copy {
        target: String,
        source: String,
        at: Position,
    },
    Read {
        name: String,
        at: Position,
    },
    Branch {
        condition: String,
        then: Vec<Event>,
        otherwise: Vec<Event>,
        merged: Vec<String>,
        at: Position,
    },
    Return {
        value: Option<String>,
        at: Position,
    },
}

/// The ownership facts of a function, in the order of the walk of its body.
#[derive(Debug, Default)]
struct Script {
    events: Vec<Event>,
}

impl Script {
    fn mark(&self) -> usize {
        self.events.len()
    }

    fn cut(&mut self, mark: usize) -> Vec<Event> {
        self.events.split_off(mark)
    }

    fn parameter(&mut self, name: &str, at: Position) {
        self.events.push(Event::Parameter {
            name: name.to_owned(),
            at,
        });
    }

    fn local(&mut self, name: &str, at: Position) {
        self.events.push(Event::Local {
            name: name.to_owned(),
            at,
        });
    }

    fn write(&mut self, name: &str, at: Position) {
        self.events.push(Event::Write {
            name: name.to_owned(),
            at,
        });
    }

    fn copy(&mut self, target: &str, source: &str, at: Position) {
        self.events.push(Event::Copy {
            target: target.to_owned(),
            source: source.to_owned(),
            at,
        });
    }

    fn read(&mut self, name: &str, at: Position) {
        self.events.push(Event::Read {
            name: name.to_owned(),
            at,
        });
    }

    fn return_(&mut self, value: Option<&str>, at: Position) {
        self.events.push(Event::Return {
            value: value.map(str::to_owned),
            at,
        });
    }

    fn branch(
        &mut self,
        condition: &str,
        then: Vec<Event>,
        otherwise: Vec<Event>,
        merged: Vec<String>,
        at: Position,
    ) {
        self.events.push(Event::Branch {
            condition: condition.to_owned(),
            then,
            otherwise,
            merged,
            at,
        });
    }
}

fn place(local: LocalId) -> Place {
    BodyBuilder::place(local)
}

fn local_id(locals: &RefCell<HashMap<String, LocalId>>, name: &str) -> LocalId {
    *locals
        .borrow()
        .get(name)
        .expect("a local the translation defined")
}

/// Builds the ownership facts of the integer fragment: every local is a
/// `Copy` local of the automatic memory.
fn replay(builder: &mut BodyBuilder, locals: &RefCell<HashMap<String, LocalId>>, events: &[Event]) {
    for event in events {
        match event {
            Event::Parameter { name, at } => {
                let id = builder.parameter(name, LocalKind::Copy, *at);
                locals.borrow_mut().insert(name.clone(), id);
            }
            Event::Local { name, at } => {
                let id = builder.local(name, LocalKind::Copy, *at);
                builder.init(place(id), *at);
                locals.borrow_mut().insert(name.clone(), id);
            }
            Event::Write { name, at } => {
                let id = local_id(locals, name);
                builder.write(place(id), *at);
            }
            Event::Copy { target, source, at } => {
                let target = local_id(locals, target);
                let source = local_id(locals, source);
                builder.copy(place(target), place(source), *at);
            }
            Event::Read { name, at } => {
                let id = local_id(locals, name);
                builder.read(place(id), *at);
            }
            Event::Return { value, at } => {
                let operand = value.as_ref().map_or(Operand::None, |name| {
                    Operand::Place(place(local_id(locals, name)))
                });
                builder.return_(operand, *at);
            }
            Event::Branch {
                condition,
                then,
                otherwise,
                merged,
                at,
            } => {
                let condition = local_id(locals, condition);
                let saved = locals.borrow().clone();
                builder.if_else(
                    condition,
                    *at,
                    |builder| replay(builder, locals, then),
                    |builder| replay(builder, locals, otherwise),
                );
                *locals.borrow_mut() = saved;
                for name in merged {
                    match locals.borrow().get(name).copied() {
                        Some(id) => builder.write(place(id), *at),
                        None => {
                            let id = builder.local(name, LocalKind::Copy, *at);
                            builder.init(place(id), *at);
                            locals.borrow_mut().insert(name.clone(), id);
                        }
                    }
                }
            }
        }
    }
}

fn ownership_body(name: &str, script: &Script, end: Position) -> Body {
    let mut builder = BodyBuilder::new(name, "verified file");
    let locals = RefCell::new(HashMap::new());
    replay(&mut builder, &locals, &script.events);
    builder.finish(end)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `fn f(x: int) -> int:\n    return <expr>\n`: `x` is a name a bound can
    /// name.
    fn source(expr: &str) -> String {
        format!("fn f(x: int) -> int:\n    return {expr}\n")
    }

    /// The text the fold gives to the slice that the one function of `source`
    /// returns.
    fn folded(source: &str) -> Option<String> {
        let module = azro_parser::parse(source).expect("the source parses");
        let def = &module.functions()[0].def;
        let Some(stmt) = def.body.first() else {
            panic!("the body of the function is one statement: {source}");
        };
        let StmtKind::Return(Some(expr)) = &stmt.node else {
            panic!("the statement is a `return` with a value: {source}");
        };
        let ExprKind::Slice {
            object,
            start,
            end,
            step,
        } = &expr.node
        else {
            panic!("the value returned is a slice: {source}");
        };
        fold_str_slice(object, start.as_deref(), end.as_deref(), step.as_deref())
    }

    #[test]
    fn a_slice_of_a_str_literal_follows_the_interpreter() {
        // The three first cases are the corpus case `slice_string` of the
        // interpreter (its recorded output); the unit is the scalar value.
        let cases = [
            ("\"héllo\"[1:3]", Some("él")),
            ("\"héllo\"[-3:]", Some("llo")),
            ("\"héllo\"[::-1]", Some("olléh")),
            ("\"\"[1:]", Some("")),
            ("\"héllo\"[:]", Some("héllo")),
            ("\"héllo\"[::2]", Some("hlo")),
            ("\"héllo\"[4:1:-1]", Some("oll")),
            ("\"héllo\"[3:1]", Some("")),
            ("\"héllo\"[10:20]", Some("")),
            ("\"a😀b\"[::-1]", Some("b😀a")),
        ];
        for (expr, expected) in cases {
            assert_eq!(folded(&source(expr)), expected.map(str::to_owned), "{expr}");
        }
    }

    #[test]
    fn a_slice_the_interpreter_refuses_is_not_folded() {
        // A step of 0 raises `value error: slice step cannot be zero`.
        for expr in ["\"héllo\"[::0]", "\"héllo\"[1:3:0]"] {
            assert_eq!(folded(&source(expr)), None, "{expr}");
        }
    }

    #[test]
    fn a_slice_that_is_not_all_literal_is_not_folded() {
        for expr in [
            "\"héllo\"[x:3]",
            "\"héllo\"[1:x]",
            "\"héllo\"[::x]",
            "\"héllo\"[1 + 1:3]",
            "\"héllo\"[x * 2:]",
            "\"héllo\"[true:2]",
            "\"héllo\"[1.0:2]",
            "x[1:2]",
            "[1, 2][0:1]",
            "5[0:1]",
            "(\"a\" + \"b\")[0:1]",
        ] {
            assert_eq!(folded(&source(expr)), None, "{expr}");
        }
    }

    #[test]
    fn the_walk_stops_when_the_next_index_overflows() {
        // `1 + step` does not fit in the 64-bit signed integer: the walk
        // gives the index 1 and stops.
        let source = source("\"héllo\"[1:3:9223372036854775807]");
        assert_eq!(folded(&source), Some("é".to_owned()));
    }

    #[test]
    fn a_negation_that_does_not_fit_is_not_a_literal() {
        let span = Span::new(0, 0);
        let text = Expr::new(ExprKind::Str("abc".to_owned()), span);
        let negated = |value| {
            Expr::new(
                ExprKind::UnaryOp {
                    op: UnaryOp::Neg,
                    operand: Box::new(Expr::new(ExprKind::Int(value), span)),
                },
                span,
            )
        };
        // The negation that fits is the literal: the string is reversed.
        assert_eq!(
            fold_str_slice(&text, None, None, Some(&negated(1))),
            Some("cba".to_owned())
        );
        // `-(-9223372036854775808)` does not fit: the step is not a literal,
        // and the slice is not folded.
        assert_eq!(int_literal(&negated(i64::MIN)), None);
        assert_eq!(
            fold_str_slice(&text, None, None, Some(&negated(i64::MIN))),
            None
        );
    }
}
