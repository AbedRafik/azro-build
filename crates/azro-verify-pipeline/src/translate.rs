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
//!   and lowered as a box. The truthiness of a `str` is in the subset
//!   (AZ-0213): a condition is an `int`, a `bool` or a `str`.
//! - `not x` is the negation of the truthiness of `x`, a `bool`:
//!   `beq` of the condition of `x` and `false`, where the condition is `x`
//!   itself when it is a `bool`; its `truthy` when it is an `int` or a `str`
//!   constant; and the length `str.len` reads against zero when it is any
//!   other `str` (the verifier admits `bnot` on an `int` only, so the
//!   negation of a bool is a comparison with `false`).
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
//!   concatenates again. Inside a `mem explicit` function it is refused by
//!   name (E-MEM-MANAGED): the function creates no managed object.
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
//!   The same six operators on two strings of which one is built at run time
//!   (the result of a concatenation, a `dynamic`) are the same rows on the
//!   two boxes, a `str` operand boxed first: the backend lowers them through
//!   R22, the comparison of two string boxes (AZ-0140).
//!   A comparison of a `str` with a value of another type is refused by name.
//!   A string built at run time otherwise than by `+` (the repetition, the
//!   interpolation, an index, a slice) stays refused: each waits for its
//!   lowering (AZ-0140).
//!
//! The literal `none` written as the value printed by `?`, and the value of
//! `print(...)`, stay refused: the native entry has no source construct for
//! the null box other than a call of a function that returns nothing.
//!
//! # The explicit memory domain (AZ-0145, slice 1)
//!
//! A function declared `fn f(..) mem explicit` translates with the forms of
//! the domain (`docs/architecture/EXPLICIT_DOMAIN_WIRING_PLAN.md`, sections 2
//! and 4.1): `own o = alloc int(21)` and `o = alloc int(2)` are
//! `mem.block.alloc`, `own o` declares an owner local, `&o` is
//! `mem.block.borrow`, `*o` and `*r` are `mem.block.read`, and `release(o)`
//! is `mem.block.release`; the types `own<T, A>` and `ref<T>` are written on
//! their values (V11) and never cross a function boundary (V12). The body
//! also becomes the ownership facts of `azro-ownership`: the analysis runs
//! in [`translate_entry_with`], a function it refuses is a
//! [`Refusal::Ownership`] with the positions of its diagnostics, and a
//! function it accepts is published as an [`ExplicitFunction`]
//! (crate::ExplicitFunction): the analysis, the span of every statement with
//! its two points in the Typed IR (A1), and the owner locals with the values
//! bound to each (A2), which the backend needs to lower the releases.
//!
//! The forms outside an explicit function are refused by name (E-MEM-EXIT),
//! and inside one: the `mem explicit` block, a managed allocation, a move
//! between owners (A4), a loop (the facts of the slice are straight-line,
//! and a release site inside a loop would not be sound), an alignment other
//! than the default of 8, an element other than `int` or `float`, and every
//! use of a value of the domain outside the forms above (an argument, a
//! returned value, a printed value, a condition). A construct that creates
//! or uses a managed object is refused by name too (E-MEM-MANAGED): the
//! concatenation of two strings, which the lowering builds on the managed
//! heap, and the four constructs of a list, the literal `[a, b, ...]`, the
//! index `xs[i]`, the store `xs[i] = v` and the append `xs.append(v)`, each
//! //! refused under the name of its form; the call path of an explicit program
//! does no work of the collector (the decision (226) of the Director).
//!
//! # The import of a module (AZ-0121, slice 1)
//!
//! An import statement at the top level of the file is a binding of the
//! translation, never an instruction: nothing of it reaches the Typed IR.
//! The four forms of a module the native path knows bind a name for the
//! whole file, as every function of the file is a callee for the whole file:
//! `import math` and `import math as m` bind the name of the module, or its
//! alias, to the module; `from math import sqrt` and
//! `from math import sqrt as root` bind the imported name, or its alias, to
//! the function. A call of a bound name is decided by the function it names:
//! `math.sqrt(x)`, `m.sqrt(x)`, `sqrt(x)` and `root(x)` are `i2f` then
//! `fsqrt` on an `int` `x`, and `fsqrt` on a `float`; `math.pi()`, `m.pi()`
//! and `pi()` are the `const.float` of the constant. A parameter or a local
//! that carries a bound name hides the import, and a function of the file
//! that carries the name of an imported function is the callee. A bound
//! name as a value, a name the module does not hold, another number of
//! arguments and an operand of another type are refused by name. An import
//! of a module the native path does not know, or of a name the module does
//! not hold, is refused by name with the list of what is known. An import
//! inside a function, or inside a block of the top level, stays refused. The
//! verification binds nothing: an import statement of the module body is
//! read as a statement without an effect.
//!
//! The module `list` (slice 2) binds `map`, `filter` and `sum` the same way:
//! `list.map(xs, f)` and `map(xs, f)` are the forms `list.map` and
//! `list.filter` of the method calls `xs.map(f)` and `xs.filter(f)`, with
//! the same lowering, the same service R38 and the same refusals;
//! `list.sum(xs)` is a loop over the list (the count through R24, each
//! element through R25) on a list the translation knows to hold numbers
//! alone: an `int` list gives an `int`, a list with a `float` element a
//! `float`, an empty list `0`. A list with an element that is not a number,
//! or whose elements the translation does not know, is refused by name.
//!
//! The pipeline `x |> f(args)` (slice 2) is one rule: the left operand
//! becomes the first argument of the call, `xs |> list.map(f)` being
//! `list.map(xs, f)`. The rule translates the call as it stands, after its
//! left operand, so a call it refuses is refused as `f(x, args)` is; the bare
//! right side (AZ-0166) is that call with the left value as its only
//! argument, `x |> f` being `f(x)` and `xs |> list.sum` being `list.sum(xs)`.
//!
//! The slice of a list (AZ-0066), `xs[a:b]` and `xs[a:b:step]`, is a new
//! list, never a view, built at run time: `list.new` of no element, the
//! bounds settled on the length of the list read through R24 (a negative
//! bound counts from the end, an omitted bound is the start or the end, a
//! bound out of range is clamped), then a walk that reads each element
//! through R25 and appends it through R27. The step is a non-zero integer
//! literal. A bound is an `int` value, 0 or 1 for a `bool`, and a value of
//! another kind is unboxed through R16, which raises the recorded type
//! error. A step of zero raises at run time, after the bounds, with the code
//! 9 and `value error: slice step cannot be zero` (AZ-0155, the decision
//! (500)): for a list through the `raise.err` the translation emits, for a
//! string through R53 once the bounds were evaluated (AZ-0180, the decision
//! (537)): the slice of a string follows the slice of a list, and the step
//! of zero is refused by name for neither.
//! A slice of a value the translation does not know to be a list and a step
//! that is not an integer literal are refused by name. The index, the slice,
//! the repetition with `*` and `len` of a string the translation knows build
//! the forms of R52 to R55 (AZ-0164, `translate/strings.rs`); a slice of a
//! `str` literal with literal bounds stays one constant.
//!
//! The destructuring assignment (AZ-0156), `let [a, b] = xs`, `[a, b] = xs`
//! and `let {k: v} = d`, is a sequence of bindings read from the collection
//! at run time, in source order: the value is evaluated once, then `a` is
//! bound to `xs[0]` through R25, `b` to `xs[1]`, and `v` to `d["k"]` through
//! R30, whose absent key raises the recorded `key not found`. A rest,
//! `[a, *rest]`, binds a new list of the remaining elements, built as a slice
//! is (`list.new` of no element, then a walk of `list.get` and `list.append`
//! from the index after the last name to the length read through R24). On a
//! list or a tuple literal the count is settled before run time and a
//! mismatch is refused by name; on a value whose length is known at run time
//! alone the length is read once through R24 and a count that differs ends
//! the path with `raise.err` of the code 9 and the text of the retired
//! interpreter, `list destructuring expected N value(s), got M` (AZ-0155,
//! the decision (502)). A dict pattern takes a dict the
//! translation knows, or a box of an unknown kind that R30 refuses at run
//! time when it is no dict. A pattern inside an arm of an `if` or of a
//! `match`, a pattern of the other kind than its value and a value of
//! another kind are refused by name.
//!
//! # The error text (AZ-0157, the design D-A)
//!
//! `try`, `catch`, `finally` and `raise` translate for the native entry
//! alone. The body of a `try` is lifted into a function `@<try L:C>` of
//! result `none`, named by the position of the `try`, built as a lambda is:
//! a parameter or a local of the enclosing function that the body reads is
//! captured by value, through the environment a `fn.closure` builds where
//! the `try` stands. The statement is a guarded call,
//! `call @<try L:C>(%env) -> none catch c`: an error of the body reaches
//! the block `c` with the error left pending. The normal path runs
//! `finally` and jumps to the merge. The block `c` reads the code
//! (`err.code`), takes the error (`err.take`, a built string) and binds the
//! name of the `catch` clause to its text when the clause names one, runs
//! `catch` then `finally`, and jumps to the merge; without a `catch`
//! clause, `c` reads the code, takes the error, runs `finally` and ends
//! with `raise.err`: the original error continues outward with its text.
//! `raise v` is `box %v` then `raise.value`; an uncaught `raise` ends the
//! program with `error: type error: <v>` and the status 1. The `catch` and
//! `finally` bodies stay inline in the enclosing function, so their own
//! errors propagate; the name of the clause lives in the clause alone.
//! A `try` or a lambda written in a `finally` is translated on both paths
//! of the `try` of the `finally` and lifted once: the two paths call, or
//! close over, the function the first path lifted (AZ-0175, AZ-0182), as long
//! as they give its body the same names of the same types.
//!
//! Refused by name: a `try` or a `raise` inside a `mem explicit` function
//! (E-MEM-MANAGED: the take builds a managed string); an assignment inside
//! the body to a local of the enclosing function, which the lifted function
//! receives by value; a `return`, `break` or `continue` that crosses a
//! `try` (from its body, or from its `catch` clause, whose `finally` the
//! signal would skip); a `raise`, `return`, `break` or `continue` written in
//! the body of a `finally`, which runs on the two paths of the `try` (the
//! merge of the two paths when both die is outside this slice); a `try` or a
//! lambda in a `finally` whose body the two paths do not give the same names
//! of the same types (the module `lifted`).

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use azro_ast::{
    AssignTarget, BinOp, ClassDef, ContractKind, DestructPattern, Expr, ExprKind, FnDef, MatchArm,
    Param as AstParam, Span, Spanned, Stmt, StmtKind, TryCatch, TypeExpr, UnaryOp,
};
use azro_ir::{
    BLOCK_ALIGN, BinaryOp, Block, ClassDesc, ClassName, Edge, FnName, Function, Instruction, Kind,
    Label, Op, OperatorCode, Param, SlotId, Terminator, Type, UnaryOp as IrUnaryOp, ValueId,
};
use azro_ownership::{Argument, Body, BodyBuilder, LocalId, LocalKind, Operand, Place, Position};

use crate::Outside;
use crate::lines::Lines;
use file_imports::FileImports;
pub use file_imports::mangle_function;

mod conversions;
mod defaults;
mod destructure_count;
pub(crate) mod file_imports;
mod interpolation;
mod leaving;
mod lifted;
mod match_statement;
mod nested_function;
mod nullable;
mod pipeline;
mod raise_text;
mod slice_step;
mod string_paths;
mod strings;

/// Why the translation of a function stops: a construct outside the subset,
/// or, for a `mem explicit` function only, a diagnostic of the ownership
/// analysis (AZ-0145, A3).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Refusal {
    /// A construct the translation does not decide.
    Outside(Outside),
    /// The ownership analysis refused the body of the function.
    Ownership(crate::OwnershipRefusal),
}

impl From<Outside> for Refusal {
    fn from(outside: Outside) -> Self {
        Self::Outside(outside)
    }
}

impl From<crate::OwnershipRefusal> for Refusal {
    fn from(refusal: crate::OwnershipRefusal) -> Self {
        Self::Ownership(refusal)
    }
}

/// The identifier of the refusal of an explicit form outside a `mem explicit`
/// function (proposal, line 37).
const MEM_EXIT: &str = "E-MEM-EXIT";

/// The name of the release of the explicit domain: a call of that name
/// inside a `mem explicit` function, recognised as `print` is (AZ-0145,
/// section 1.4, item 1).
const RELEASE: &str = "release";

/// The refusal of an explicit form outside a `mem explicit` function.
fn mem_exit(construct: &str, span: Span) -> Outside {
    Outside::new(
        &format!("{construct} outside a `mem explicit` function ({MEM_EXIT})"),
        span,
    )
}

/// The identifier of the refusal of a construct that creates a managed
/// object inside a `mem explicit` function (AZ-0145, the decision (226) of
/// the Director, on the mandate of the owner: the call path of an explicit
/// program does no work of the collector).
pub(crate) const MEM_MANAGED: &str = "E-MEM-MANAGED";

/// The refusal of a construct that creates a managed object inside a
/// `mem explicit` function: the message names the construct and the rule.
fn mem_managed(construct: &str, span: Span) -> Outside {
    Outside::new(
        &format!(
            "{construct}, which creates a managed object on the managed heap: a `mem explicit` function \
             creates no managed object, so that its call path does no work of the collector \
             ({MEM_MANAGED})"
        ),
        span,
    )
}

/// The one built-in of the slice, the print service of the ABI (TYPE_MODEL,
/// T27 step 6): an instruction of the Typed IR, never a function of a module.
const PRINT: &str = "print";

/// Whether an instruction raises (`TYPED_IR.md`, common rule 2 of section 4):
/// its error edge goes to the `err` block of its function. These are the
/// raising instructions the fragment emits; the verifier counts the same.
fn raises(op: &Op) -> bool {
    match op {
        // A guarded call sends its error to its catch target (AZ-0157).
        Op::Call { catch: None, .. } => true,
        // R42 builds a managed string: a failed allocation takes the error
        // edge, so a function with a `catch` block has its `err` block.
        Op::ErrTake => true,
        Op::Print { .. } => true,
        // R20 returns a status: a failed allocation takes the error edge.
        Op::MemBlockAlloc { .. } => true,
        // A module-level binding read inside a function (AZ-0149): R14 on a
        // slot nothing stored yet, and R16 for the unbox of its box.
        Op::LoadGlobal { .. } | Op::Unbox { .. } => true,
        // The concatenation (AZ-0140, slice (c)): R18 returns a status, its
        // lowering takes the error edge, and the verifier counts `dyn.binop`
        // as raising (V6); a function that holds one has its `err` block.
        Op::DynBinop { .. } | Op::DynUnop { .. } => true,
        // The list services return a status (R23 to R27; AZ-0099, slice 4b),
        // and R45 returns one for a tuple (AZ-0159).
        Op::ListNew { .. }
        | Op::TupleNew { .. }
        | Op::ListLen { .. }
        | Op::StrGet { .. }
        | Op::StrSlice { .. }
        | Op::StrLen { .. }
        | Op::StrRepeat { .. }
        // R60 to R62 return a status too (AZ-0171).
        | Op::StrUpper { .. }
        | Op::StrSplit { .. }
        | Op::StrFind { .. }
        | Op::ListGet { .. }
        | Op::ListSet { .. }
        | Op::ListAppend { .. } => true,
        // The dict services return a status (R28 to R32; AZ-0099, slice 4d).
        Op::DictNew { .. }
        | Op::DictLen { .. }
        | Op::DictGet { .. }
        | Op::DictSet { .. }
        | Op::DictHas { .. } => true,
        // R46 to R50 return a status (AZ-0158): the class forms take the
        // error edge on a failure, as the collection forms do.
        Op::ClassNew { .. }
        | Op::InstanceNew { .. }
        | Op::InstanceGet { .. }
        | Op::InstanceSet { .. }
        | Op::InstanceCall { .. } => true,
        // R13 and R38 return a status (AZ-0066, slice 1): a call through a
        // value and the callback forms take the error edge on a failure.
        Op::DynCall { .. }
        | Op::ListMap { .. }
        | Op::ListFilter { .. }
        | Op::FnClosure { .. }
        | Op::ClosureGet { .. } => true,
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
const DICT_BINDING: bool = true;

/// The built-in `int` (AZ-0165): `int(x)` of a number is the conversion of
/// today; of a string the parse of R58.
const INT_CONVERSION: &str = "int";

/// The built-in `str` (AZ-0165): `str(x)` is the text of the value (R51).
const STR_CONVERSION: &str = "str";

/// The built-in `type` (AZ-0165): `type(x)` is the name of the kind of the
/// value (R57).
const TYPE_NAME: &str = "type";

/// The built-in `len` (AZ-0099, slice 4b): the length of a list the
/// translation knows is the service R24; of any other value it stays a call
/// of a built-in function, which no service answers.
const LEN: &str = "len";

/// The built-in `range` (AZ-0066): `range(n)`, `range(a, b)` and
/// `range(a, b, step)` build the list of their integers at run time, as the
/// literal `a..b` does.
const RANGE: &str = "range";

/// The refusal of a class declared inside a block of the top level of a file
/// (AZ-0158): a class is declared at the top level alone, where the pre-scan
/// of the file reads it before anything translates.
const CLASS_IN_A_BLOCK: &str = "a class definition inside a block of the top level: a class is \
                                declared at the top level of the file alone";

/// The cause that the refusal of a store to a name which is not a local of the
/// function names (AZ-0190; the decision (547)): the verified fragment
/// declares a local by `let` alone, where the native entry defines a name
/// nothing defined yet. Both refusals read it, inside the parenthesis that
/// follows their noun phrase.
const NOT_A_LOCAL_OF_A_VERIFIED_FILE: &str =
    "a name of a verified file is declared by `let` before its first assignment";

/// The built-ins the translation recognises by the name of a call: an import
/// never binds one of their names (AZ-0121; one name, one binding), since the
/// statement `print(1)` and the expression `print(1)` would otherwise resolve
/// two ways, the built-in and the import.
const BUILTINS: &[&str] = &[
    PRINT,
    LEN,
    FLOAT_CONVERSION,
    INT_CONVERSION,
    STR_CONVERSION,
    TYPE_NAME,
    RELEASE,
    RANGE,
];

/// The modules the native path knows and the names an import of them binds
/// (AZ-0121): `math` holds `pi` and `sqrt` (slice 1); `list` holds `filter`,
/// `map` and `sum` (slice 2). A module outside this table is refused by name,
/// with the table.
const KNOWN_MODULES: &[(&str, &[&str])] = &[
    ("math", &["pi", "sqrt"]),
    ("list", &["filter", "map", "sum"]),
];

/// The module `math`: its two names the native path lowers, `sqrt` and `pi`.
const MATH: &str = "math";
const SQRT: &str = "sqrt";
const PI: &str = "pi";

/// The module `list` (AZ-0121, slice 2): its three names the native path
/// lowers. `map` and `filter` take a list and a function; `sum` a list.
const LIST: &str = "list";
const MAP: &str = "map";
const FILTER: &str = "filter";
const SUM: &str = "sum";

/// What an import statement of the top level of a file binds a name to
/// (AZ-0121): a binding of the translation, never an instruction of the
/// Typed IR.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Imported {
    /// `import math` or `import math as m`: the name is bound to the module.
    Module(&'static str),
    /// `from math import sqrt` or `from math import sqrt as root`: the name
    /// is bound to the function `name` of the module `module`.
    Function {
        module: &'static str,
        name: &'static str,
    },
}

/// The names the import statements of the top level of a file bind to the
/// built-in modules, by name: the table the native entry hands to every
/// function of the file and to its module body. A name bound twice keeps its
/// last binding. The bindings of the units of the program are apart, in the
/// table `file_imports::FileImports` the native entry builds beside this one.
pub type BoundImports = BTreeMap<String, Imported>;

/// Whether `module` is a built-in module the native path knows, one of
/// `math` and `list`. A built-in module is not a unit of a program: the
/// discovery of the units reads no file for an import of one (AZ-0306).
#[must_use]
pub fn is_known_module(module: &str) -> bool {
    KNOWN_MODULES.iter().any(|(known, _)| *known == module)
}

/// The names an import of the module `module` binds.
fn names_of(module: &str) -> &'static [&'static str] {
    match KNOWN_MODULES.iter().find(|(known, _)| *known == module) {
        Some((_, names)) => names,
        None => &[],
    }
}

/// `` `a`, `b` and `c` ``: the names a refusal lists.
fn quoted_list(names: &[&str]) -> String {
    prose_list(
        &names
            .iter()
            .map(|name| format!("`{name}`"))
            .collect::<Vec<_>>(),
    )
}

/// `` `a`, `b` and `c` `` of parts already written: the list of a refusal.
fn prose_list(parts: &[String]) -> String {
    match parts {
        [] => String::new(),
        [one] => one.clone(),
        [head @ .., last] => format!("{} and {last}", head.join(", ")),
    }
}

/// The calls of the functions of `module` a refusal names, through the name
/// `name` an import bound to it, in the order of [`KNOWN_MODULES`]:
/// `math.sqrt(x)` and `math.pi()` under `math`; `list.filter(xs, f)`,
/// `list.map(xs, f)` and `list.sum(xs)` under `list`.
fn module_calls(module: &str, name: &str) -> String {
    let calls: Vec<String> = names_of(module)
        .iter()
        .map(|function| {
            let args = match (module, *function) {
                (MATH, SQRT) => "x",
                (MATH, PI) => "",
                (LIST, FILTER | MAP) => "xs, f",
                (LIST, SUM) => "xs",
                _ => "...",
            };
            format!("`{name}.{function}({args})`")
        })
        .collect();
    prose_list(&calls)
}

/// `is` for one name, `are` for more: the verb of the list of a refusal.
fn verb_of(count: usize) -> &'static str {
    if count == 1 { "is" } else { "are" }
}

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

/// The collection a `dynamic` module-level binding holds, as the translation
/// of the module body knows it (AZ-0149): every value the body binds to the
/// name is a list, or every one is a dict. A function that reads the binding
/// then knows the collection it indexes, stores into or appends to, as the
/// body knows its own value. A name the body binds to values of two kinds,
/// or to a value that is no collection, is no collection for a function.
/// A class box or an instance a binding holds is published the same way
/// (AZ-0158): a function then constructs through the class, and reads,
/// stores or calls on the instance.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Collection {
    List,
    Dict,
    Class,
    Instance,
}

/// A module-level binding a function may read (AZ-0149).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ModuleBinding {
    /// The type of its value.
    pub ty: Type,
    /// The collection its value is, for a `dynamic` binding the module body
    /// knows one for ([`Collection`]); `None` for every other binding.
    pub collection: Option<Collection>,
    /// The class a [`Collection::Class`] binding holds, or the class an
    /// [`Collection::Instance`] binding instantiates (AZ-0158); `None` for
    /// every other binding.
    pub class: Option<String>,
    /// Whether the module body built the value the binding holds as a string
    /// (a concatenation, a repetition, an interpolation): a string box the
    /// Typed IR types `dynamic` (the decision (561)). The module body
    /// publishes the strings it built in [`Translated::built_strings`].
    pub built_string: bool,
}

impl ModuleBinding {
    /// Whether the binding holds a string: typed `str`, or a string the
    /// module body built. The one place the kind of a binding is stated for
    /// the strings (the decisions (556) and (561)): a function reads it as a
    /// string, the services of a string alone, the forms the string plan of
    /// the Typed IR decides staying refused on its box as on any box read
    /// from a slot.
    pub fn holds_string(&self) -> bool {
        self.ty == Type::Str || self.built_string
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
    /// The locals every value bound to which is the same collection (AZ-0149),
    /// by name: a `dynamic` local the body only ever bound to lists, or only
    /// ever to dicts. The module body publishes the collection of each
    /// module-level binding here, so that a function knows what it mutates.
    pub collections: BTreeMap<String, Collection>,
    /// The class of each local the module body binds to a class box or to an
    /// instance alone, by name (AZ-0158): the module body publishes the class
    /// of a binding here, so that a function knows the shape of an instance
    /// it stores an attribute into.
    pub classes_of: BTreeMap<String, String>,
    /// The names whose value where the body ends is a string the translation
    /// built although its type is `dynamic` (a concatenation, a repetition, an
    /// interpolation). The module body publishes the strings it built here
    /// (the decision (561)): [`crate::module_binding_types`] gives them to the
    /// functions as bindings that hold a string.
    pub built_strings: BTreeSet<String>,
    /// Whether the result of the function is still open: a `return` gives a
    /// call of a function whose own result is not settled (the native entry
    /// [`translate_entry`]). The result is then provisional.
    pub result_open: bool,
    /// For a `mem explicit` function translated for the native entry: the
    /// side tables of the ownership analysis of its body and the
    /// correspondence the lowering reads (AZ-0145, slice 1); `None` for every
    /// other function and for the verification.
    pub explicit: Option<crate::ExplicitFunction>,
    /// The functions lifted from the lambdas without captures of the body and
    /// from the bodies of its `try` statements (AZ-0066, slice 1; AZ-0157),
    /// in source order: a lambda is a function of the module, named by its
    /// position, that the body names through `fn.ref` or `fn.closure`; the
    /// body of a `try` is one that the statement calls.
    pub lambdas: Vec<Function>,
    /// The declarations of the functions of other units the body calls, one
    /// per call (AZ-0306, R-IMP1): the native entry keeps one per symbol and
    /// appends them to the Typed IR of the unit. Empty for the verification
    /// and for a function translated alone.
    pub declarations: Vec<Function>,
}

/// Whether a written type is a type of the explicit domain, `own<T, A>` or
/// `ref<T>`, and how a refusal names it.
fn explicit_type(ty: &TypeExpr) -> Option<&'static str> {
    match ty {
        TypeExpr::Generic { base, .. } if base == "own" => Some("an owner `own<T, A>`"),
        TypeExpr::Generic { base, .. } if base == "ref" => Some("a reference `ref<T>`"),
        _ => None,
    }
}

/// A written type as the source shows it, for a diagnostic.
fn type_text(ty: &TypeExpr) -> String {
    match ty {
        TypeExpr::Name(name) => name.clone(),
        TypeExpr::Generic { base, args } => format!(
            "{base}<{}>",
            args.iter().map(type_text).collect::<Vec<_>>().join(", ")
        ),
        TypeExpr::Optional(inner) => format!("{}?", type_text(inner)),
        TypeExpr::Fn { params, ret } => format!(
            "({}) -> {}",
            params.iter().map(type_text).collect::<Vec<_>>().join(", "),
            type_text(ret)
        ),
    }
}

/// The message of the refusal of a construct that puts a managed object on
/// the call path of a `mem explicit` function: the `form` of the construct
/// (a call, a parameter), the rule and E-MEM-MANAGED (AZ-0145; VERIFY-49,
/// F3). The refusals of the list forms, which share the rule, are written by
/// [`Builder::list_domain`].
fn managed_refusal(form: &str, kind: &str) -> String {
    managed_path_refusal(
        form,
        &format!("a {kind} is a managed object on the managed heap"),
    )
}

/// The message of the refusal of a call whose result is a box of a kind the
/// translation does not know (VERIFY-63, R4): whatever the callee builds — a
/// list, or values its `return` statements do not agree on — it puts a
/// managed object on the call path of its caller, and the refusal names that
/// alone, not a kind.
fn managed_boxed_call(form: &str) -> String {
    managed_path_refusal(
        form,
        "the result is a box, a managed object the callee puts on the call path of its caller",
    )
}

/// The refusal of `form` with `what` naming the managed object of the call
/// path.
fn managed_path_refusal(form: &str, what: &str) -> String {
    format!(
        "{form} inside a `mem explicit` function, which holds owners and references of the explicit \
         memory domain alone: {what}, and a `mem explicit` function creates no managed object, so \
         that its call path does no work of the collector ({MEM_MANAGED})"
    )
}

/// The message of the refusal of a read of the module-level binding `name`,
/// whose value is of type `ty`, inside a `mem explicit` function (AZ-0149;
/// C-3 of the review VERIFY-70): `load.global` is no managed instruction,
/// but the value the function reads may be a managed object of the heap. A
/// scalar binding is not refused: its box is unboxed through R16, which
/// allocates nothing and never collects.
fn managed_binding_refusal(name: &str, ty: &Type) -> String {
    managed_path_refusal(
        &format!("a read of the module-level binding `{name}`"),
        &format!(
            "{} may be a managed object on the managed heap (a list, a dict or a built string), \
             which the call path would read",
            describe_type(ty)
        ),
    )
}

/// Checks the signature of `def` and returns its parameters of the IR: every
/// parameter is annotated `int`, `str`, `list` or `dict`, or has no
/// annotation (decision D0025, extended to `list` by AZ-0099, slice 4c, to
/// `dict` by slice 4d and to `str` by AZ-0140), and the return type is `int`,
/// `list`, `dict` or absent. A parameter with a default value is admitted by
/// the native entry (AZ-0167: a call binds its arguments by the signature,
/// the pre-scan of `Classes` keeps); the verification refuses it by name in
/// [`translate_in`] (D0025, condition 3). A parameter annotated
/// `list` or `dict` is a box of `dynamic` type that the translation knows to
/// be a list or a dict: the handle of the collection stays the caller's
/// (D-C10). A parameter annotated `str` is of type `str`: its argument
/// crosses as a box, a static string or a built string the caller owns (the
/// contract of a built string across a function boundary), and the verifier
/// and the lowering admit a `dynamic` argument there only when the string
/// analysis of the caller proves it a string box on every edge; the
/// verification refuses it in [`translate_in`], which keeps the parameters
/// of its fragment. A parameter annotated with another type takes the
/// function out of the fragment; an owner or a reference of the explicit
/// domain never crosses a function boundary (AZ-0145, section 3.6, rule 3).
/// A parameter annotated `str`, `list` or `dict` is refused in a `mem
/// explicit` function: the function holds owners and references alone
/// (AZ-0145; VERIFY-49, F3).
pub fn check_signature(def: &FnDef, span: Span) -> Result<Vec<Param>, Outside> {
    // A parameter the body calls is a function (AZ-0066, slice 1): the
    // arguments decide nothing about its type, and a call of it is a call
    // through a value, which the runtime checks. An explicit function holds
    // no function value, so its parameters stay as they were.
    let called = if def.mem_explicit.is_none() {
        uses_of(&def.body).1
    } else {
        BTreeSet::new()
    };
    let returns = match &def.return_ty {
        None => true,
        // `-> str` returns a string box the caller owns (AZ-0191, the
        // decision (544)); `float`, `bool` and every other stay outside.
        Some(TypeExpr::Name(name)) => {
            matches!(name.as_str(), "int" | "list" | "dict" | "str")
        }
        // A nullable result `int?` returns the null on purpose (AZ-0208).
        Some(written @ TypeExpr::Optional(_)) => {
            nullable::declared_result(&Some(written.clone())).is_some()
        }
        Some(_) => false,
    };
    if !returns {
        let explicit = def.return_ty.as_ref().and_then(explicit_type);
        return Err(Outside::new(
            &match explicit {
                Some(what) => format!(
                    "a return type other than `int`, `list`, `dict` and `str`: {what} of the explicit memory domain, which does not cross a function boundary"
                ),
                None => "a return type other than `int`, `list`, `dict` and `str`".to_owned(),
            },
            span,
        ));
    }
    def.params
        .iter()
        .map(|param| {
            let typed = match &param.ty {
                None => true,
                Some(TypeExpr::Name(name)) => {
                    name == "int" || name == "list" || name == "dict" || name == "str"
                }
                // A parameter annotated `T?` takes `T` or the null (AZ-0208).
                Some(written @ TypeExpr::Optional(_)) => nullable::annotation(written).is_some(),
                Some(_) => false,
            };
            if !typed {
                let explicit = param.ty.as_ref().and_then(explicit_type);
                return Err(Outside::new(
                    &match explicit {
                        Some(what) => format!(
                            "the parameter `{}`, annotated with {what} of the explicit memory domain, \
                             which does not cross a function boundary",
                            param.name
                        ),
                        None => format!(
                            "the parameter `{}`, which is annotated with a type other than `int`, `str`, `list` and `dict`",
                            param.name
                        ),
                    },
                    span,
                ));
            }
            // A parameter annotated `list` or `dict` is a box: the handle of
            // the collection is the caller's (D-C10, AZ-0099 slices 4c and 4d).
            let collection = match &param.ty {
                Some(TypeExpr::Name(name)) if name == "list" || name == "dict" => Some(name.as_str()),
                _ => None,
            };
            let boxed = collection.is_some();
            // A parameter annotated `str` (AZ-0140, the contract of a built
            // string across a function boundary): a value of type `str` whose
            // box may be a built string. The native entry admits it; the
            // verification refuses it in `translate_in`, where its mode is
            // known.
            let string = matches!(&param.ty, Some(TypeExpr::Name(name)) if name == "str");
            // A `mem explicit` function holds owners and references alone:
            // its frame holds no handle of a managed object. A list and a dict
            // are both managed objects (AZ-0145; VERIFY-49, F3); the argument
            // of a `str` parameter may be a built string, a managed object
            // the function would then read.
            if let Some(name) = collection
                && def.mem_explicit.is_some()
            {
                return Err(Outside::new(
                    &managed_refusal(&format!("a parameter annotated `{name}`"), name),
                    span,
                ));
            }
            if string && def.mem_explicit.is_some() {
                return Err(Outside::new(
                    &format!(
                        "a parameter annotated `str` inside a `mem explicit` function: its argument may be a \
                         built string, a managed object on the managed heap, and a `mem explicit` function \
                         holds owners and references of the explicit memory domain alone ({MEM_MANAGED})"
                    ),
                    span,
                ));
            }
            Ok(Param {
                name: ValueId::new(format!("{}.p", param.name)),
                ty: if boxed {
                    Type::Dynamic
                } else if string {
                    Type::Str
                } else if called.contains(&param.name) {
                    Type::Function
                } else if let Some(declared) = param.ty.as_ref().and_then(nullable::annotation) {
                    declared
                } else {
                    Type::Int
                },
            })
        })
        .collect()
}

/// A method of a class of the file, lifted as a function of the module
/// (AZ-0158): `self` stays the first parameter of the definition and is the
/// first parameter of the function as a box of `dynamic` type, the rule the
/// lambdas received in AZ-0066.
#[derive(Debug, Clone)]
pub struct LiftedMethod {
    /// The class the method belongs to.
    pub class: String,
    /// The name of the method.
    pub method: String,
    /// The parameters of the function, `self.p` first.
    pub params: Vec<Param>,
    /// The definition, named as its function `@<class K>.m`.
    pub def: FnDef,
    /// The span of the definition in the file.
    pub span: Span,
}

/// The classes of a file (AZ-0158): the pre-scan of the native entry
/// ([`crate::translate_module_with_ownership`]) builds it from the
/// declarations of the top level before anything translates. A class the
/// scan refuses is absent here and its refusal is a diagnostic of the file; a
/// class declared inside a function or inside a block of the top level is no
/// class of the file, and the translation of the body refuses it by name.
#[derive(Debug, Default)]
pub struct Classes {
    /// The descriptor of each class, in source order: its shape, and its
    /// table of methods, which is the table of its base with the methods of
    /// the class replacing those of the same name.
    pub descriptors: Vec<ClassDesc>,
    /// The methods of the classes, in source order.
    pub methods: Vec<LiftedMethod>,
    /// The span of every declaration of the top level, admitted or refused.
    pub declared: Vec<Span>,
    /// The signature of each function of the top level whose parameters
    /// [`check_signature`] admits (AZ-0167): what a call binds its arguments
    /// by, the keyword arguments by name and a missing argument to its
    /// default.
    signatures: BTreeMap<String, defaults::Signature>,
    /// The functions of the file annotated `-> str`: their call is typed `str`
    /// where the result of the callee is not known (AZ-0191).
    string_results: BTreeSet<String>,
    /// The signature of each lambda of the file, by the name of its lifted
    /// function, which the translation that creates the lambda registers
    /// when it translates: the module body translates before the functions in
    /// each pass, so a function finds there the lambdas a module-level
    /// binding holds.
    lambdas: RefCell<BTreeMap<String, defaults::Signature>>,
}

impl Classes {
    /// The classes of the declarations of the top level of `module`, and the
    /// refusal of each class the scan does not admit with its span: a base
    /// that is no class of the file declared before it, a statement of the
    /// body that is neither a method nor `pass`, a method whose first
    /// parameter is not `self`, a method under `mem explicit`, and what
    /// [`check_signature`] refuses in the parameters of a method. The scan
    /// also keeps the signature of each function of the top level.
    pub fn scan(module: &azro_ast::Module) -> (Self, Vec<(String, Span)>) {
        let mut classes = Classes::default();
        let mut refusals = Vec::new();
        for (index, stmt) in module.stmts.iter().enumerate() {
            match &stmt.node {
                StmtKind::ClassDef(class) => {
                    classes.declared.push(stmt.span);
                    if let Err(refusal) = classes.admit(class, stmt.span) {
                        refusals.push(refusal);
                    }
                }
                StmtKind::FnDef(def) => {
                    // A definition written after a binding of its name (AZ-0192,
                    // the decision (548)): the binding shadows the function from
                    // the binding on. The retired interpreter rebound the scope
                    // at the definition and the translation reads the binding,
                    // so the two would disagree: refused by name, at the
                    // definition, by the bindings the top level made before it
                    // in the text (not by the functions the scan records, which
                    // stay callable before their text).
                    if bindings_of(&module.stmts[..index])
                        .iter()
                        .any(|(name, _)| *name == def.name)
                    {
                        refusals.push((
                            format!(
                                "the function `{}` is defined after a binding of `{}` at the top level of the file: \
                                 the binding shadows the function from the binding on; declare the function \
                                 under another name, or bind the name after its definition",
                                def.name, def.name
                            ),
                            stmt.span,
                        ));
                    }
                    if let Ok(params) = check_signature(def, stmt.span) {
                        classes.signatures.insert(
                            def.name.clone(),
                            defaults::Signature::new(
                                &def.params,
                                params.iter().map(|param| param.ty.clone()),
                                Vec::new(),
                            ),
                        );
                        if matches!(&def.return_ty, Some(TypeExpr::Name(kind)) if kind == "str") {
                            classes.string_results.insert(def.name.clone());
                        }
                    }
                }
                _ => {}
            }
        }
        (classes, refusals)
    }

    /// The signature of the function `function` of the top level.
    fn signature(&self, function: &str) -> Option<&defaults::Signature> {
        self.signatures.get(function)
    }

    /// The signature of the method lifted as the function `function`, or of
    /// the constructor of the class `class`.
    fn method_signature(&self, function: &FnName) -> Option<defaults::Signature> {
        let method = self
            .methods
            .iter()
            .find(|method| method.def.name.as_str() == function.as_str())?;
        Some(defaults::Signature::new(
            &method.def.params,
            method.params.iter().map(|param| param.ty.clone()),
            Vec::new(),
        ))
    }

    /// The signature of the lambda lifted as the function `lambda`, which the
    /// translation that creates it registered ([`Self::note_lambda`]).
    fn lambda(&self, lambda: &str) -> Option<defaults::Signature> {
        self.lambdas.borrow().get(lambda).cloned()
    }

    /// Registers the signature of the lambda `lambda`, a function of the
    /// module named by the position of its arrow.
    fn note_lambda(&self, lambda: &str, signature: defaults::Signature) {
        self.lambdas
            .borrow_mut()
            .insert(lambda.to_owned(), signature);
    }

    /// The descriptor of the class `name`, when the scan admitted it.
    pub fn class(&self, name: &str) -> Option<&ClassDesc> {
        self.descriptors
            .iter()
            .find(|class| class.name.as_str() == name)
    }

    /// The function of the method `name` of the class `class` or of one of
    /// its bases: the flat table of the class names it.
    pub fn method(&self, class: &str, name: &str) -> Option<&FnName> {
        self.class(class)?
            .methods
            .iter()
            .find(|(method, _)| method == name)
            .map(|(_, function)| function)
    }

    /// Whether `field` is in the shape of the class `class`: a method of the
    /// class or of one of its bases assigns it through `self`.
    pub fn holds(&self, class: &str, field: &str) -> bool {
        self.class(class)
            .is_some_and(|class| class.fields.iter().any(|f| f == field))
    }

    /// The class whose method is lifted as the function `function`.
    fn method_class(&self, function: &str) -> Option<&ClassDesc> {
        self.methods
            .iter()
            .find(|method| method.def.name == function)
            .and_then(|method| self.class(&method.class))
    }

    /// Whether a class is declared at `span` of the top level of the file.
    pub fn declares_at(&self, span: Span) -> bool {
        self.declared.contains(&span)
    }

    /// Admits the class declared at `span`: its base is a class admitted
    /// before it, its body holds methods and `pass` alone, and each method
    /// has `self` first. The table of its methods starts as the one of its
    /// base, and the method of the class replaces that of the base of the
    /// same name; its shape starts as the shape of its base.
    fn admit(&mut self, class: &ClassDef, span: Span) -> Result<(), (String, Span)> {
        if self.class(&class.name).is_some() {
            return Err((
                format!("a class `{}`, declared twice in the file", class.name),
                span,
            ));
        }
        let mut methods: Vec<(String, FnName)> = Vec::new();
        let mut shape: Vec<String> = Vec::new();
        if let Some(base) = &class.base {
            let Some(base) = self.class(base) else {
                return Err((
                    format!("a base class `{base}`, which is not a class of the file"),
                    span,
                ));
            };
            methods = base.methods.clone();
            shape = base.fields.clone();
        }
        let mut own: BTreeSet<String> = BTreeSet::new();
        for stmt in &class.body {
            match &stmt.node {
                StmtKind::Pass => {}
                StmtKind::FnDef(def) => {
                    self.admit_method(class, def, stmt.span, &mut own, &mut methods, &mut shape)?;
                }
                _ => {
                    return Err((
                        "a statement of the body of a class other than a method definition or \
                         `pass`: a class attribute waits for a later slice"
                            .to_owned(),
                        stmt.span,
                    ));
                }
            }
        }
        self.descriptors.push(ClassDesc {
            name: ClassName::from(class.name.as_str()),
            base: class.base.as_deref().map(ClassName::from),
            fields: shape,
            methods,
        });
        Ok(())
    }

    /// Admits the method `def` of `class`: its first parameter is `self`, and
    /// its other parameters and its result are those [`check_signature`]
    /// admits. The names it assigns through `self` join the shape.
    fn admit_method(
        &mut self,
        class: &ClassDef,
        def: &FnDef,
        span: Span,
        own: &mut BTreeSet<String>,
        methods: &mut Vec<(String, FnName)>,
        shape: &mut Vec<String>,
    ) -> Result<(), (String, Span)> {
        let Some(first) = def.params.first() else {
            return Err((
                format!(
                    "the method `{}` of the class `{}`, which has no parameter: its first \
                     parameter is `self`",
                    def.name, class.name
                ),
                span,
            ));
        };
        if first.name != "self" {
            return Err((
                format!(
                    "the method `{}` of the class `{}`, whose first parameter is not `self`: a \
                     static method waits for a later slice",
                    def.name, class.name
                ),
                span,
            ));
        }
        if def.is_async {
            return Err(("an `async` function".to_owned(), span));
        }
        if def.mem_explicit.is_some() {
            return Err((
                format!(
                    "the method `{}` of a class under `mem explicit`: the method receives an \
                     instance as `self`, a managed object on the managed heap, and a `mem \
                     explicit` function creates no managed object, so that its call path does \
                     no work of the collector ({MEM_MANAGED})",
                    def.name
                ),
                span,
            ));
        }
        if !def.contracts.is_empty() {
            return Err((
                "a contract clause without the directive `@verify` (the error E-VFY-DIRECTIVE)"
                    .to_owned(),
                span,
            ));
        }
        if !own.insert(def.name.clone()) {
            return Err((
                format!(
                    "the method `{}` of the class `{}`, declared twice",
                    def.name, class.name
                ),
                span,
            ));
        }
        // The parameters after `self` are those of a function of the file.
        let mut reduced = def.clone();
        reduced.params.remove(0);
        let mut params = vec![Param {
            name: ValueId::new("self.p".to_owned()),
            ty: Type::Dynamic,
        }];
        params
            .extend(check_signature(&reduced, span).map_err(|outside| (outside.construct, span))?);
        // The constructor receives its arguments as boxes and stores them
        // into fields, which hold boxes: a parameter of `__init__` without
        // annotation is a box of any kind (TYPES-23), as a lambda's is. The
        // arguments of `instance.new` reach it at run time, where no call
        // site compares them to the signature, so `Point(1, 2)` and
        // `Dog("Rex")` both store what they receive.
        if def.name == "__init__" {
            for (param, declared) in params.iter_mut().skip(1).zip(&reduced.params) {
                if declared.ty.is_none() && param.ty == Type::Int {
                    param.ty = Type::Dynamic;
                }
            }
        }
        assigned_through_self(&def.body, shape);
        let function = FnName::new(format!("<class {}>.{}", class.name, def.name));
        methods.retain(|(name, _)| name != &def.name);
        methods.push((def.name.clone(), function.clone()));
        let method = def.name.clone();
        let def = FnDef {
            name: function.as_str().to_owned(),
            ..def.clone()
        };
        self.methods.push(LiftedMethod {
            class: class.name.clone(),
            method,
            params,
            def,
            span,
        });
        Ok(())
    }
}

/// The names assigned through `self.f = ...` in `stmts`, in source order,
/// each once: what the methods of a class assign through `self` is the shape
/// of the class (AZ-0158). The bodies of the conditionals and of the loops
/// are walked; a nested function definition is refused by its own
/// translation.
fn assigned_through_self(stmts: &[Stmt], shape: &mut Vec<String>) {
    for stmt in stmts {
        match &stmt.node {
            StmtKind::Assign {
                target: AssignTarget::Attr { object, field },
                ..
            } if matches!(&object.node, ExprKind::Name(name) if name == "self") => {
                if !shape.contains(field) {
                    shape.push(field.clone());
                }
            }
            StmtKind::If {
                then_body,
                elif_clauses,
                else_body,
                ..
            } => {
                assigned_through_self(then_body, shape);
                for (_, body) in elif_clauses {
                    assigned_through_self(body, shape);
                }
                if let Some(body) = else_body {
                    assigned_through_self(body, shape);
                }
            }
            StmtKind::Unless {
                body, else_body, ..
            } => {
                assigned_through_self(body, shape);
                if let Some(body) = else_body {
                    assigned_through_self(body, shape);
                }
            }
            // The arms and the `else` of a `match` (AZ-0169) are walked as
            // the arms of an `if` are.
            StmtKind::Match {
                arms, else_body, ..
            } => {
                for arm in arms {
                    assigned_through_self(&arm.body, shape);
                }
                if let Some(body) = else_body {
                    assigned_through_self(body, shape);
                }
            }
            StmtKind::While { body, .. }
            | StmtKind::Until { body, .. }
            | StmtKind::For { body, .. }
            | StmtKind::Repeat { body, .. } => assigned_through_self(body, shape),
            StmtKind::Try {
                body,
                catch_clause,
                finally_body,
            } => {
                assigned_through_self(body, shape);
                if let Some(catch) = catch_clause {
                    assigned_through_self(&catch.body, shape);
                }
                if let Some(body) = finally_body {
                    assigned_through_self(body, shape);
                }
            }
            _ => {}
        }
    }
}

/// The type of a parameter of a lambda annotated `ty` (AZ-0066, TYPES-23):
/// the type of the kind the annotation names, when the translation admits
/// that kind; `None` for any other annotation, which [`Builder::lambda`]
/// refuses by name, and for a parameter without annotation, which is a box of
/// any kind (`dynamic`). A parameter annotated `list` or `dict` is a box of
/// `dynamic` type that the translation knows to be a list or a dict, as a
/// parameter of a named function is ([`check_signature`]).
fn lambda_parameter(ty: &TypeExpr) -> Option<Type> {
    match ty {
        TypeExpr::Name(name) => match name.as_str() {
            "int" => Some(Type::Int),
            "float" => Some(Type::Float),
            "bool" => Some(Type::Bool),
            "str" => Some(Type::Str),
            "list" | "dict" => Some(Type::Dynamic),
            "function" => Some(Type::Function),
            _ => None,
        },
        // A lambda parameter annotated `T?` (AZ-0208).
        written @ TypeExpr::Optional(_) => nullable::annotation(written),
        _ => None,
    }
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
                    catch: None,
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
    translate_in(
        def,
        span,
        params,
        callees,
        None,
        false,
        lines,
        false,
        &HashSet::new(),
        &HashMap::new(),
        &BoundImports::new(),
        None,
        None,
        None,
        None,
    )
    .map_err(|refusal| match refusal {
        Refusal::Outside(outside) => outside,
        Refusal::Ownership(_) => unreachable!("the verification runs no ownership analysis"),
    })
}

/// [`translate_function`] with the units of the program the file imports
/// (AZ-0313): `units` is the table of the names its `import` statements bind
/// to the units ([`file_imports::FileImports`]), as the native entry builds
/// it; `None` for the verification of a file alone, which calls no function
/// of another unit. The mode is that of the verification in both cases.
pub(crate) fn translate_function_with_units(
    def: &FnDef,
    span: Span,
    params: Vec<Param>,
    callees: &[(String, usize)],
    lines: &Lines,
    units: Option<&FileImports>,
) -> Result<Translated, Outside> {
    translate_in(
        def,
        span,
        params,
        callees,
        None,
        false,
        lines,
        false,
        &HashSet::new(),
        &HashMap::new(),
        &BoundImports::new(),
        units,
        None,
        None,
        None,
    )
    .map_err(|refusal| match refusal {
        Refusal::Outside(outside) => outside,
        Refusal::Ownership(_) => unreachable!("the verification runs no ownership analysis"),
    })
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
    translate_entry_with(
        def,
        span,
        params,
        callees,
        results,
        provisional,
        lines,
        false,
    )
    .map_err(|refusal| match refusal {
        Refusal::Outside(outside) => outside,
        Refusal::Ownership(_) => unreachable!("an ordinary function runs no ownership analysis"),
    })
}

/// [`translate_entry`] with the memory policy of the function decided by the
/// caller: `explicit` is `def.mem_explicit.is_some()`. A `mem explicit`
/// function keeps its body, is translated with the forms of the explicit
/// domain (AZ-0145, slice 1) and has its ownership analysed at the end of the
/// translation; the analysis refusing it is [`Refusal::Ownership`].
#[allow(clippy::too_many_arguments)]
pub fn translate_entry_with(
    def: &FnDef,
    span: Span,
    params: Vec<Param>,
    callees: &[(String, usize)],
    results: &HashMap<String, Type>,
    provisional: bool,
    lines: &Lines,
    explicit: bool,
) -> Result<Translated, Refusal> {
    translate_in(
        def,
        span,
        params,
        callees,
        Some(results),
        provisional,
        lines,
        explicit,
        &HashSet::new(),
        &HashMap::new(),
        &BoundImports::new(),
        None,
        None,
        None,
        None,
    )
}

/// [`translate_entry_with`] with the functions of the file whose return
/// annotation is `dict` (AZ-0099, slice 4d; the decision (291)):
/// the result of a call of one of them is a value the translation
/// knows to be a dict, as a parameter annotated `dict` is, without a new
/// shape in the type model.
///
/// `imports` is the table of the names the import statements of the top
/// level bind to the built-in modules (AZ-0121): the native entry alone
/// builds it. `units` is the table of the names they bind to the units of
/// the program (AZ-0306; [`file_imports::FileImports`]): the native entry
/// alone builds it; without it a function of another unit is not called.
/// `classes` is the pre-scan of the classes of the file (AZ-0158): the
/// native entry alone builds it; a function translated alone knows no class.
#[allow(clippy::too_many_arguments)]
pub(crate) fn translate_entry_annotated(
    def: &FnDef,
    span: Span,
    params: Vec<Param>,
    callees: &[(String, usize)],
    results: &HashMap<String, Type>,
    provisional: bool,
    lines: &Lines,
    explicit: bool,
    dict_callees: &HashSet<String>,
    dict_params: &HashMap<String, Vec<bool>>,
    imports: &BoundImports,
    units: Option<&FileImports>,
    module_bindings: &HashMap<String, ModuleBinding>,
    classes: Option<&Classes>,
) -> Result<Translated, Refusal> {
    translate_in(
        def,
        span,
        params,
        callees,
        Some(results),
        provisional,
        lines,
        explicit,
        dict_callees,
        dict_params,
        imports,
        units,
        Some(module_bindings),
        None,
        classes,
    )
}

#[allow(clippy::too_many_arguments)]
fn translate_in(
    def: &FnDef,
    span: Span,
    params: Vec<Param>,
    callees: &[(String, usize)],
    results: Option<&HashMap<String, Type>>,
    provisional: bool,
    lines: &Lines,
    explicit: bool,
    dict_callees: &HashSet<String>,
    dict_params: &HashMap<String, Vec<bool>>,
    imports: &BoundImports,
    units: Option<&FileImports>,
    module_bindings: Option<&HashMap<String, ModuleBinding>>,
    environment: Option<(Param, Vec<(String, Type)>)>,
    classes: Option<&Classes>,
) -> Result<Translated, Refusal> {
    if explicit && results.is_none() {
        return Err(Refusal::Outside(Outside::new(
            "a `mem explicit` function: the verification of a file that holds one waits for a later slice",
            span,
        )));
    }
    // A parameter with a default value is admitted by the native entry alone
    // (AZ-0167): a parameter without annotation enters the verified fragment
    // without one (D0025, condition 3), so the verification refuses it.
    if results.is_none()
        && let Some(param) = def.params.iter().find(|param| param.default.is_some())
    {
        return Err(Refusal::Outside(Outside::new(
            &format!("the parameter `{}`, which has a default value", param.name),
            span,
        )));
    }
    // A parameter annotated `str` is admitted by the native entry alone
    // (AZ-0140): the verification keeps the parameters of its fragment.
    if results.is_none() && params.iter().any(|param| param.ty == Type::Str) {
        return Err(Refusal::Outside(Outside::new(
            "a parameter annotated `str`: a parameter annotated with a type other than `int`, `list` \
             and `dict` is outside the fragment of the verification; the native entry admits `str`",
            span,
        )));
    }
    // The default of a parameter (AZ-0167; `translate/defaults.rs`): one
    // function of the module per defaulted parameter, which returns the
    // default expression in the scope of the parameters before it the
    // default reads, and of the names a lambda captures that it reads. The
    // native entry alone: the verification refused a defaulted parameter above.
    // A helper the translation refuses is left out: a call that needs it is
    // refused there by name, and a default no call needs stops nothing, as in
    // the interpreter.
    let mut helpers = Vec::new();
    let mut helper_declarations = Vec::new();
    if results.is_some() && def.params.iter().any(|param| param.default.is_some()) {
        let captures = environment
            .as_ref()
            .map_or_else(Vec::new, |(_, names)| names.clone());
        let signature = defaults::Signature::new(
            &def.params,
            params.iter().map(|param| param.ty.clone()),
            captures,
        );
        for index in (0..def.params.len()).filter(|index| def.params[*index].default.is_some()) {
            let (helper, helper_params, at) = signature.helper(&def.name, index);
            if let Ok(translated) = translate_in(
                &helper,
                at,
                helper_params,
                callees,
                results,
                provisional,
                lines,
                false,
                dict_callees,
                &HashMap::new(),
                imports,
                units,
                module_bindings,
                None,
                classes,
            ) {
                helpers.push(translated.function);
                helpers.extend(translated.lambdas);
                helper_declarations.extend(translated.declarations);
            }
        }
    }
    let mut script = Script::default();
    let at = lines.position(span.start);
    let mut params = params;
    // A lambda that captures (AZ-0066, slice 2): its environment is the
    // first parameter of the lifted function, and every captured name is
    // bound at the entry to the value the environment holds, before the
    // body reads it.
    let mut builder = Builder::new(
        lines,
        def,
        &params,
        callees,
        results,
        provisional,
        &mut script,
        at,
        explicit,
        dict_callees,
        dict_params,
        imports,
        units,
        module_bindings,
        classes,
    );
    builder.lambdas.extend(helpers);
    builder.declarations.extend(helper_declarations);
    if let Some((env, names)) = &environment {
        builder.bind_captures(env, names, span);
        // The environment is the first parameter of the lifted function; the
        // builder bound the parameters of the lambda alone.
        params.insert(0, env.clone());
    }
    builder
        .stmts(&def.body, &mut script)
        .map_err(Refusal::Outside)?;
    // A function whose result is annotated `list` or `dict` returns a value
    // of that kind on some path (VERIFY-49, F2; VERIFY-52, P3; the decision
    // (293), L20-7): a scalar returned where no path returns one is a type
    // error by name. A scalar
    // returned beside a list is boxed at its `ret` (RTMEM-29), as the case
    // `list_return_element` of the corpus freezes it.
    if let Some((span, ty)) = &builder.scalar_return
        && !builder.list_returned
    {
        let kind = builder.result_kind;
        return Err(Refusal::Outside(Outside::new(
            &format!(
                "`return` of {ty} in a function whose result is `{kind}`, which returns no {kind}: \
                 expected {kind}, got {ty}"
            ),
            *span,
        )));
    }
    // Whether the body can end without a `return`.
    let falls_off = !builder.dead;
    let end = builder.point();
    if falls_off {
        if builder.str_result {
            return Err(Refusal::Outside(Outside::new(
                &format!(
                    "a path that reaches the end of `{}` without a `return`, in a function annotated \
                     `-> str`: every `return` of the function gives a `str`",
                    builder.function
                ),
                span,
            )));
        }
        if builder.result_required {
            return Err(Refusal::Outside(Outside::new(
                "a path that reaches the end of the function without returning a value, in a function that has an `ensures` clause",
                span,
            )));
        }
        let loc = lines.loc(span.end);
        builder.record_return();
        builder.terminate(Terminator::Ret { value: None, loc });
        script.return_(None, lines.position(span.end));
    }
    // The proof of the parameters of every loop of the function is settled
    // now that the function is built; a use of one that waited is answered
    // (AZ-0200).
    builder
        .refuse_unproven_string_uses()
        .map_err(Refusal::Outside)?;
    let returned = std::mem::take(&mut builder.returned);
    let returned_none = builder.returned_none;
    let returned_unknown = builder.returned_unknown;
    let at_return = std::mem::take(&mut builder.at_return);
    let locals = builder.locals();
    // The strings the module body built (the decision (561)): the names whose
    // value where the body ends is a built string.
    let built_strings = builder.built_string_bindings();
    // The collection of each module-level binding (AZ-0149): the names whose
    // every value is the same collection.
    let collections: BTreeMap<String, Collection> = builder
        .collections
        .iter()
        .filter_map(|(name, collection)| collection.map(|collection| (name.clone(), collection)))
        .collect();
    // The class of each binding that holds a class box or an instance alone
    // (AZ-0158).
    let classes_of: BTreeMap<String, String> = builder
        .classes_of
        .iter()
        .filter_map(|(name, class)| class.clone().map(|class| (name.clone(), class)))
        .collect();
    // What an explicit function publishes is taken before the builder ends
    // (A1 and A2).
    let mut statements = std::mem::take(&mut builder.statements);
    // A7: the headers of the conditionals are statements too, the outer
    // statement before the header it holds.
    statements.append(&mut builder.headers);
    statements.sort_by_key(|statement| (statement.start, std::cmp::Reverse(statement.end)));
    let owners = std::mem::take(&mut builder.owners);
    let lambdas = std::mem::take(&mut builder.lambdas);
    let declarations = std::mem::take(&mut builder.declarations);
    let mut function = builder.finish(def, params);
    // What the function returns (AZ-0208): decided by `Returned`, never read
    // from a value of type `none`; the declared result decides a `T?`.
    let what = nullable::returned(def, &returned, returned_none, falls_off);
    function.result = what.ir_type();
    if what.is_value() {
        return_none(&mut function);
    } else {
        return_bare(&mut function);
    }
    // The ownership facts are those of the verification; the native entry
    // decides none, except for a `mem explicit` function, whose body is kept
    // and analysed (AZ-0145, section 1.4, item 3).
    let empty = Script::default();
    let used_script = if results.is_some() && !explicit {
        &empty
    } else {
        &script
    };
    let end_position = lines.position(span.end);
    let ownership = ownership_body(&def.name, used_script, end_position);
    let published = if explicit {
        let analysis = azro_ownership::analyze(&ownership);
        if !analysis.is_accepted() {
            return Err(Refusal::Ownership(crate::OwnershipRefusal {
                function: def.name.clone(),
                diagnostics: analysis.diagnostics,
            }));
        }
        Some(crate::ExplicitFunction {
            name: def.name.clone(),
            analysis,
            statements,
            end,
            end_position,
            owners,
        })
    } else {
        None
    };
    Ok(Translated {
        function,
        ownership,
        at_return,
        locals,
        collections,
        classes_of,
        built_strings,
        result_open: returned.is_empty() && returned_unknown && !returned_none,
        explicit: published,
        lambdas,
        declarations,
    })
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

/// The name of a statement that declares or initializes an owner of the
/// explicit domain, as a refusal of the verification names it.
fn explicit_statement(stmt: &Stmt) -> &'static str {
    match &stmt.node {
        StmtKind::OwnAlloc { .. } => {
            "`own name = alloc T(v)`, an owner of the explicit memory domain"
        }
        StmtKind::OwnDecl { .. } => "`own name`, an owner declared and not initialized",
        _ => unreachable!("an owner declaration"),
    }
}

/// What the import statement `stmt` binds: the name and what it names. The
/// path of the module is one name (`math`); a path of several names
/// (`a.b`) is a module the native path does not know. `Err` is the construct
/// of the refusal of the statement: the module, with the list of what is
/// known; a name the module does not hold, with the names it holds; or the
/// bound name, when a built-in carries it ([`BUILTINS`]).
pub fn imported(stmt: &Stmt) -> Result<(String, Imported), String> {
    let (path, name, alias) = match &stmt.node {
        StmtKind::Import { path, alias } => (path, None, alias),
        StmtKind::FromImport { path, name, alias } => (path, Some(name), alias),
        _ => unreachable!("an import statement"),
    };
    let written = path.join(".");
    let (module, names): (&'static str, &'static [&'static str]) = KNOWN_MODULES
        .iter()
        .find(|(known, _)| *known == written)
        .copied()
        .ok_or_else(|| {
            let known: Vec<&str> = KNOWN_MODULES.iter().map(|(known, _)| *known).collect();
            format!(
                "an import: the module `{written}` is not known to the native path; {} {}",
                quoted_list(&known),
                verb_of(known.len())
            )
        })?;
    let Some(name) = name else {
        let bound = alias.clone().unwrap_or_else(|| module.to_owned());
        return bound_import(bound, Imported::Module(module));
    };
    let function = names
        .iter()
        .copied()
        .find(|known| *known == name.as_str())
        .ok_or_else(|| {
            format!(
                "an import: `{name}` is not a name of the module `{module}`; {} {}",
                quoted_list(names),
                verb_of(names.len())
            )
        })?;
    let bound = alias.clone().unwrap_or_else(|| name.clone());
    bound_import(
        bound,
        Imported::Function {
            module,
            name: function,
        },
    )
}

/// The binding of an import under the name `bound`: refused when a built-in
/// carries the name ([`BUILTINS`]), with `Err` the construct of the refusal.
fn bound_import(bound: String, imported: Imported) -> Result<(String, Imported), String> {
    if BUILTINS.contains(&bound.as_str()) {
        return Err(format!(
            "an import: `{bound}` is a name of the built-ins; the native path does not re-bind it"
        ));
    }
    Ok((bound, imported))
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
        // The owners of the explicit domain (AZ-0145): the verification of a
        // function that holds one waits for a later slice.
        StmtKind::OwnAlloc { .. } | StmtKind::OwnDecl { .. } => explicit_statement(stmt),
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

/// Whether a call of the name `name`, with `arity` arguments and no keyword
/// argument, has the shape of the built-in `range` (AZ-0066).
fn is_range(name: &str, arity: usize, no_keyword: bool) -> bool {
    name == RANGE && no_keyword && (1..=3).contains(&arity)
}

/// The identifier of the refusal of the export of a name that is neither a
/// function of the file nor a binding, a class or a name an import of the
/// file bound (AZ-0304).
pub const EXPORT_UNKNOWN: &str = "E-EXPORT-UNKNOWN";

/// The identifier of the refusal of the export of a binding or of a class
/// (AZ-0304): the signature of neither is defined, so a module exports its
/// functions alone.
pub const EXPORT_KIND: &str = "E-EXPORT-KIND";

/// The identifier of the refusal of the export of a name an import bound
/// (AZ-0304): a re-export.
pub const EXPORT_OF_IMPORT: &str = "E-EXPORT-OF-IMPORT";

/// The names of the top level of a file as its `export` statements read them
/// (AZ-0304; the rules R-INT and R-V4 of the multi-file build): the
/// functions of the file, its bindings, its classes and the names its
/// imports bound. The native entry and the gate build it once, before they
/// decide the `export` statements of the file.
#[derive(Debug, Default)]
pub struct ExportNames {
    /// The functions of the file: the `fn` definitions of the top level,
    /// wherever they stand in the text. A method or a lambda lifted into a
    /// function of the module is not one: `export` names a top-level `fn`.
    functions: BTreeSet<String>,
    /// The bindings of the top level, at any depth of its blocks.
    bindings: BTreeSet<String>,
    /// The classes declared at the top level, admitted by the scan or not.
    classes: BTreeSet<String>,
    /// The names the import statements of the top level bind.
    imports: BTreeSet<String>,
}

impl ExportNames {
    /// The names of the top level of `module`.
    pub fn of(module: &azro_ast::Module) -> Self {
        let mut names = Self::default();
        for stmt in &module.stmts {
            match &stmt.node {
                StmtKind::FnDef(def) => {
                    names.functions.insert(def.name.clone());
                }
                StmtKind::ClassDef(class) => {
                    names.classes.insert(class.name.clone());
                }
                StmtKind::Import { .. } | StmtKind::FromImport { .. } => {
                    if let Ok((bound, _)) = imported(stmt) {
                        names.imports.insert(bound);
                    }
                }
                _ => {}
            }
        }
        names.bindings = bindings_of(&module.stmts)
            .into_iter()
            .map(|(name, _)| name)
            .collect();
        names
    }

    /// Records `name` as bound by an import statement of the file: the
    /// bindings of the units of the program are decided by the caller
    /// (AZ-0306; [`file_imports::binding`]), which hands them here.
    pub fn bind_import(&mut self, name: &str) {
        self.imports.insert(name.to_owned());
    }

    /// The decision on `export name` at the top level of the file: `Ok(())`
    /// when `name` is a function of the file; otherwise `Err` is the
    /// construct of the refusal, which names the rule and its identifier.
    /// A name that is both a binding and bound by an import is refused as a
    /// binding, and one that is both a class and bound by an import as a
    /// class: the file declares it.
    pub fn export(&self, name: &str) -> Result<(), String> {
        if self.functions.contains(name) {
            return Ok(());
        }
        let (which, rule, code) = if self.bindings.contains(name) {
            (
                "which is a binding",
                "a module exports its functions alone",
                EXPORT_KIND,
            )
        } else if self.classes.contains(name) {
            (
                "which is a class",
                "a module exports its functions alone",
                EXPORT_KIND,
            )
        } else if self.imports.contains(name) {
            (
                "which an import bound",
                "a module exports the functions it defines",
                EXPORT_OF_IMPORT,
            )
        } else {
            (
                "which is not a function of the file",
                "a module exports its functions alone",
                EXPORT_UNKNOWN,
            )
        };
        Err(format!("the export of `{name}`, {which}: {rule} ({code})"))
    }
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
        // A `try` statement and a `raise` (AZ-0157): the translation of the
        // module body decides them, as it decides a `while`.
        StmtKind::Try { .. } | StmtKind::Raise(_) => None,
        // A destructuring assignment (AZ-0156): the translation of the body
        // decides it, as it decides a `let`.
        StmtKind::LetDestruct { .. } => None,
        // A `for` loop over a list literal (AZ-0099, slice 4c): the translation
        // of the module body decides. Over anything else the statement is
        // refused here, before the body translates, so that the refusal names
        // the loop where it stands.
        StmtKind::For { iter, .. } => match &iter.node {
            ExprKind::List(_) | ExprKind::Tuple(_) | ExprKind::Range { .. } => None,
            // A loop over `range(..)` (AZ-0066): the translation of the body
            // decides, as for the literal.
            ExprKind::Call {
                callee,
                args,
                kwargs,
            } => match &callee.node {
                ExprKind::Name(name) if is_range(name, args.len(), kwargs.is_empty()) => None,
                _ => Some(describe_stmt(stmt)),
            },
            // A dict: the loop over the snapshot of its keys, as the body
            // decides it (AZ-0165).
            ExprKind::Dict(_) => None,
            // A string literal (AZ-0178, the decision (533)): as for a dict,
            // the translation of the body decides, and decides as it does
            // inside a function (AZ-0164): an index loop over `str.len` whose
            // body reads its scalar value through `str.get`, never a list
            // built from the characters. A string that is not a literal (a
            // concatenation, an interpolated string) is refused here as any
            // other iterable.
            ExprKind::Str(_) => None,
            // A name: the translation of the body decides (a list, a tuple
            // or a dict it knows, AZ-0165 for the dict) and refuses it there
            // as ``a `for` loop``.
            ExprKind::Name(_) => None,
            _ => Some(describe_stmt(stmt)),
        },
        // An import of a module the native path knows binds its name for the
        // file (AZ-0121): the pre-scan of the file records the binding and
        // never asks here. Inside a block of the top level the statement is
        // refused, named as one of the top level since the gate asks here
        // for it; an import the native path refuses keeps the name of its
        // refusal.
        StmtKind::Import { .. } | StmtKind::FromImport { .. } => Some(match imported(stmt) {
            Ok(_) => "an import inside a block of the top level: an import binds at the top \
                      level of the file alone"
                .to_owned(),
            Err(construct) => construct,
        }),
        // An export statement of the top level is decided by the names of the
        // file ([`ExportNames`]), never here: the native entry and the gate
        // record the functions it exports and refuse the others by name, and
        // the module body holds no export statement. The statement reaches
        // the body of the gate inside a block of the top level alone, which
        // is refused there: an export marks a function of the file at the
        // top level alone (AZ-0304).
        StmtKind::Export { .. } => Some(
            "an export inside a block of the top level: an export marks a function of the \
                  file at the top level alone"
                .to_owned(),
        ),
        // A class declared at the top level of the file (AZ-0158): the
        // pre-scan of the file decides it, and the translation of the body
        // declares it; the verification refuses it there by name.
        StmtKind::ClassDef(_) => None,
        // An owner at the top level of the file: outside a `mem explicit`
        // function, as in any ordinary function (E-MEM-EXIT).
        StmtKind::OwnAlloc { .. } | StmtKind::OwnDecl { .. } => Some(format!(
            "{}, outside a `mem explicit` function ({MEM_EXIT})",
            explicit_statement(stmt)
        )),
        _ => Some(describe_stmt(stmt)),
    }
}

/// Names the construct that the translation of the module body refused at
/// `span`: the statement of `body`, the statements of the top level of a file,
/// that spans `span`, or the one nested in a block of a statement of `body`,
/// named as [`describe_top_level`] names it: a construct of the top level is
/// not inside a function. `None` when no statement spans `span`, or when the
/// top level has no name of its own for the statement: the name of the
/// translation of a function body is then right at the top level too (a
/// `while` loop).
pub fn describe_top_level_at(body: &[Stmt], span: Span) -> Option<String> {
    statement_at(body, span).and_then(describe_top_level)
}

/// Names the import statement that the translation of the module body
/// refused at `span`, as [`describe_top_level`] names it: an import inside a
/// block of the top level, with the text of the gate, or the refusal of the
/// import itself when the native path refuses it. `None` for any other
/// statement: the name of the translation of a function body stands for it.
pub fn describe_import_at(body: &[Stmt], span: Span) -> Option<String> {
    statement_at(body, span)
        .filter(|stmt| {
            matches!(
                stmt.node,
                StmtKind::Import { .. } | StmtKind::FromImport { .. }
            )
        })
        .and_then(describe_top_level)
}

/// Names the import statement that the translation of the module body
/// refused at `span` when it names a unit of the program (AZ-0306;
/// [`file_imports::binding`]): an import inside a block of the top level
/// binds no unit, as it binds no built-in module, and is named as one; an
/// import whose binding the units refuse keeps the name of that refusal.
/// `None` for any other statement, which [`describe_import_at`] names.
pub fn describe_unit_import_at(
    body: &[Stmt],
    span: Span,
    imports: &file_imports::Imports,
) -> Option<String> {
    let stmt = statement_at(body, span)?;
    if !matches!(
        stmt.node,
        StmtKind::Import { .. } | StmtKind::FromImport { .. }
    ) {
        return None;
    }
    match file_imports::binding(stmt, imports)? {
        Ok(_) => Some(
            "an import inside a block of the top level: an import binds at the top \
             level of the file alone"
                .to_owned(),
        ),
        Err(construct) => Some(construct),
    }
}

/// The refusal of the export statement that spans `span` in `body`, decided
/// by the names of the top level of `module` ([`ExportNames`]): the
/// construct of its refusal, or `None` when the statement is not an export
/// or names a function of the file (AZ-0304).
pub fn describe_export_at(exported: &ExportNames, body: &[Stmt], span: Span) -> Option<String> {
    match &statement_at(body, span)?.node {
        StmtKind::Export { name } => exported.export(name).err(),
        _ => None,
    }
}

/// The statement of `stmts` that spans `span`, or the one nested in a block
/// of a statement of `stmts`, at any depth.
fn statement_at(stmts: &[Stmt], span: Span) -> Option<&Stmt> {
    if let Some(found) = stmts.iter().find(|stmt| stmt.span == span) {
        return Some(found);
    }
    stmts.iter().find_map(|stmt| {
        blocks_of(stmt)
            .into_iter()
            .find_map(|block| statement_at(block, span))
    })
}

/// The blocks of statements that `stmt` holds directly.
fn blocks_of(stmt: &Stmt) -> Vec<&[Stmt]> {
    match &stmt.node {
        StmtKind::If {
            then_body,
            elif_clauses,
            else_body,
            ..
        } => {
            let mut blocks = vec![then_body.as_slice()];
            blocks.extend(elif_clauses.iter().map(|(_, body)| body.as_slice()));
            blocks.extend(else_body.iter().map(Vec::as_slice));
            blocks
        }
        StmtKind::Unless {
            body, else_body, ..
        } => {
            let mut blocks = vec![body.as_slice()];
            blocks.extend(else_body.iter().map(Vec::as_slice));
            blocks
        }
        StmtKind::While { body, .. }
        | StmtKind::Until { body, .. }
        | StmtKind::For { body, .. }
        | StmtKind::Repeat { body, .. } => vec![body.as_slice()],
        StmtKind::Match {
            arms, else_body, ..
        } => {
            let mut blocks: Vec<&[Stmt]> = arms.iter().map(|arm| arm.body.as_slice()).collect();
            blocks.extend(else_body.iter().map(Vec::as_slice));
            blocks
        }
        StmtKind::Try {
            body,
            catch_clause,
            finally_body,
        } => {
            let mut blocks = vec![body.as_slice()];
            blocks.extend(catch_clause.iter().map(|catch| catch.body.as_slice()));
            blocks.extend(finally_body.iter().map(Vec::as_slice));
            blocks
        }
        StmtKind::FnDef(def) => vec![def.body.as_slice()],
        StmtKind::ClassDef(def) => vec![def.body.as_slice()],
        _ => Vec::new(),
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
        Type::Union(_) => nullable::nullable_name(ty)
            .map(|name| format!("an `{name}`"))
            .unwrap_or_else(|| "a value of several possible types".to_owned()),
        Type::Own { element, .. } => {
            format!("an owner `{ty}` of the explicit memory domain, which holds a `{element}`")
        }
        Type::Ref { element } => {
            format!(
                "a reference `{ty}` into an owner of the explicit memory domain, which holds a `{element}`"
            )
        }
    }
}

/// The name of an expression of the explicit domain, as a refusal names it.
fn describe_explicit_expr(expr: &Expr) -> &'static str {
    match &expr.node {
        ExprKind::Alloc { .. } => "`alloc T(v)`, an allocation of the explicit memory domain",
        ExprKind::Borrow { .. } => "`&p`, a borrow of the explicit memory domain",
        ExprKind::Deref(_) => "`*p`, a read of the explicit memory domain",
        _ => unreachable!("an expression of the explicit domain"),
    }
}

/// The refusal of the arms of a conditional expression that have no common
/// type (AZ-0140; F3 of VERIFY-55): the arms are neither two scalars nor a
/// string beside a value of another kind.
const ARMS_WITHOUT_A_COMMON_TYPE: &str = "a conditional expression whose arms have no common type: one arm is a boxed value (`union` or `dynamic`) and the other is not a string, so the arms are neither two scalars nor a string beside a value of another kind";

/// The union of the operand types of `and` or `or`, in the table order of
/// R2, and of the arms of a conditional expression. The operands are scalars
/// of the slice; a box has no union, and the refusal `boxed` names the
/// construct.
fn union_of(types: &[Type], boxed: &'static str) -> Result<Type, Outside> {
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
        return Err(Outside::new(boxed, Span::new(0, 0)));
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
                // A destructuring assignment binds each name of its pattern
                // (AZ-0156), as an assignment binds its target.
                StmtKind::LetDestruct { pattern, .. } => match pattern {
                    DestructPattern::List { names: bound, rest } => {
                        names.extend(bound.iter().cloned());
                        names.extend(rest.iter().cloned());
                    }
                    DestructPattern::Dict { entries, rest } => {
                        names.extend(entries.iter().map(|(_, alias)| alias.clone()));
                        names.extend(rest.iter().cloned());
                    }
                },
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
                | StmtKind::Repeat { body, .. }
                | StmtKind::For { body, .. } => walk(body, names),
                StmtKind::Unless {
                    body, else_body, ..
                } => {
                    walk(body, names);
                    if let Some(body) = else_body {
                        walk(body, names);
                    }
                }
                // The arms and the `else` of a `match` (AZ-0169): a loop
                // around one carries what its arms assign.
                StmtKind::Match {
                    arms, else_body, ..
                } => {
                    for arm in arms {
                        walk(&arm.body, names);
                    }
                    if let Some(body) = else_body {
                        walk(body, names);
                    }
                }
                // The `catch` and `finally` clauses of a `try` stay inline in
                // the function (AZ-0157): a loop around the `try` carries what
                // they assign. The body of the `try` is lifted into a function
                // of its own and assigns no local of the enclosing function.
                StmtKind::Try {
                    catch_clause,
                    finally_body,
                    ..
                } => {
                    if let Some(catch) = catch_clause {
                        walk(&catch.body, names);
                    }
                    if let Some(body) = finally_body {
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

/// The names the statements `list` bind, at any depth, with the span of the
/// statement that binds each: the targets of every assignment form, the
/// variable of a `for` loop and the bodies of a nested `try` (AZ-0157). The
/// body of a `try` is lifted into a function of its own, so a name it binds
/// that is a local of the enclosing function is refused by name.
fn bindings_of(list: &[Stmt]) -> Vec<(String, Span)> {
    fn walk(list: &[Stmt], names: &mut Vec<(String, Span)>) {
        for stmt in list {
            let span = stmt.span;
            match &stmt.node {
                StmtKind::Let { name, .. } => names.push((name.clone(), span)),
                StmtKind::Assign {
                    target: AssignTarget::Name(name),
                    ..
                }
                | StmtKind::AugAssign { target: name, .. } => names.push((name.clone(), span)),
                StmtKind::LetDestruct { pattern, .. } => match pattern {
                    DestructPattern::List { names: bound, rest } => {
                        names.extend(bound.iter().map(|name| (name.clone(), span)));
                        names.extend(rest.iter().map(|name| (name.clone(), span)));
                    }
                    DestructPattern::Dict { entries, rest } => {
                        names.extend(entries.iter().map(|(_, alias)| (alias.clone(), span)));
                        names.extend(rest.iter().map(|name| (name.clone(), span)));
                    }
                },
                StmtKind::For { name, body, .. } => {
                    names.push((name.clone(), span));
                    walk(body, names);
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
                StmtKind::Unless {
                    body, else_body, ..
                } => {
                    walk(body, names);
                    if let Some(body) = else_body {
                        walk(body, names);
                    }
                }
                StmtKind::While { body, .. }
                | StmtKind::Until { body, .. }
                | StmtKind::Repeat { body, .. } => walk(body, names),
                StmtKind::Match {
                    arms, else_body, ..
                } => {
                    for arm in arms {
                        walk(&arm.body, names);
                    }
                    if let Some(body) = else_body {
                        walk(body, names);
                    }
                }
                StmtKind::Try {
                    body,
                    catch_clause,
                    finally_body,
                } => {
                    walk(body, names);
                    if let Some(catch) = catch_clause {
                        walk(&catch.body, names);
                    }
                    if let Some(body) = finally_body {
                        walk(body, names);
                    }
                }
                _ => {}
            }
        }
    }
    let mut names = Vec::new();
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
    /// `while`, `until`, `repeat` or `for`, as a refusal names the loop.
    keyword: &'static str,
    /// A `repeat` or a `for`: the value the counter holds in the body, which
    /// `continue` and the end of the body pass back to the header.
    counter: Option<ValueId>,
}

/// What decides the iterations of a loop of the native entry.
enum Head<'e> {
    /// `while cond`, or `until cond` when `inverted`: the body then runs
    /// while the condition is false.
    Condition { condition: &'e Expr, inverted: bool },
    /// `repeat count`.
    Count(&'e Expr),
    /// `for name in list` (AZ-0099, slice 4c): the list is evaluated once
    /// before the header and its count read once through R24 (A10); the body
    /// reads its element through R25 at its start and binds it to `name`.
    List { list: ValueId, name: String },
    /// `for name in <string>` (AZ-0164): the string is evaluated once before
    /// the header and its count read once through R54 (A10); the body reads
    /// its scalar value through R52 at its start and binds it to `name`.
    String { string: ValueId, name: String },
}

/// Whether the right side of the pipeline `expr` was written as a call
/// (`x |> f(args)`), as the parser stores it (`parse_pipeline`): the callee
/// of a call keeps its own span, which ends before its parentheses, while a
/// bare right side (`x |> f`) is stored as the callee with the span of the
/// whole right side, which ends where the pipeline ends.
fn pipeline_called(expr: &Expr) -> bool {
    match &expr.node {
        ExprKind::Pipeline { callee, .. } => callee.span.end != expr.span.end,
        _ => unreachable!("a pipeline"),
    }
}

/// Names the construct of an expression outside the fragment.
pub fn describe_expr(expr: &Expr) -> String {
    match &expr.node {
        ExprKind::Float(_) => "a float literal",
        ExprKind::Bool(_) => "a boolean literal",
        ExprKind::Str(_) => "a string",
        ExprKind::None => "the value `null`",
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
        ExprKind::Pipeline { .. } => {
            if pipeline_called(expr) {
                "a pipeline"
            } else {
                "a pipeline whose right side is not a call"
            }
        }
        ExprKind::NullCoalesce { .. } => "a null-coalescing expression",
        ExprKind::Int(_) => "an integer literal",
        // The forms of the explicit domain (AZ-0145): the translation decides
        // them itself, with the identifier E-MEM-EXIT outside a `mem explicit`
        // function; a clause never holds one.
        ExprKind::Alloc { .. } | ExprKind::Borrow { .. } | ExprKind::Deref(_) => {
            return format!(
                "{}, outside a `mem explicit` function ({MEM_EXIT})",
                describe_explicit_expr(expr)
            );
        }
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
/// interpreter raises, which for such a slice is a step of 0, and when the
/// operand, a bound or the step is not a literal: the slice then stays
/// outside the fragment. The step of zero is the rule of both slices
/// (AZ-0180): on the native path the slice is translated and R53 raises the
/// error 9, `value error: slice step cannot be zero`, at run time, as the
/// slice of a list does. The walk is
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
/// The names the statements `list` read and the names they call, at any
/// depth (AZ-0066, slice 1): every name of an expression, and every name
/// that is the callee of a call. A lambda's body counts too: a name of the
/// enclosing function that a lambda reads is a capture, which the lambda
/// refuses by name.
fn uses_of(list: &[Stmt]) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut uses = (BTreeSet::new(), BTreeSet::new());
    for stmt in list {
        uses_of_statement(stmt, &mut uses);
    }
    uses
}

/// The names the expression `expr` reads and calls.
fn uses_of_expression(expr: &Expr) -> (BTreeSet<String>, BTreeSet<String>) {
    let mut uses = (BTreeSet::new(), BTreeSet::new());
    uses_of_expression_in(expr, &mut uses);
    uses
}

type Uses = (BTreeSet<String>, BTreeSet<String>);

fn uses_of_statements(list: &[Stmt], uses: &mut Uses) {
    for stmt in list {
        uses_of_statement(stmt, uses);
    }
}

fn uses_of_statement(stmt: &Stmt, uses: &mut Uses) {
    match &stmt.node {
        StmtKind::Let { value, .. } | StmtKind::LetDestruct { value, .. } => {
            uses_of_expression_in(value, uses);
        }
        StmtKind::Assign { target, value } => {
            match target {
                AssignTarget::Name(_) => {}
                AssignTarget::Index { object, index } => {
                    uses_of_expression_in(object, uses);
                    uses_of_expression_in(index, uses);
                }
                AssignTarget::Attr { object, .. } => uses_of_expression_in(object, uses),
            }
            uses_of_expression_in(value, uses);
        }
        StmtKind::AugAssign { value, .. } => uses_of_expression_in(value, uses),
        StmtKind::Return(value) => {
            if let Some(expr) = value {
                uses_of_expression_in(expr, uses);
            }
        }
        StmtKind::Expr(expr) => uses_of_expression_in(expr, uses),
        StmtKind::FnDef(def) => uses_of_statements(&def.body, uses),
        StmtKind::ClassDef(def) => uses_of_statements(&def.body, uses),
        StmtKind::If {
            condition,
            then_body,
            elif_clauses,
            else_body,
        } => {
            uses_of_expression_in(condition, uses);
            uses_of_statements(then_body, uses);
            for (clause, body) in elif_clauses {
                uses_of_expression_in(clause, uses);
                uses_of_statements(body, uses);
            }
            if let Some(body) = else_body {
                uses_of_statements(body, uses);
            }
        }
        StmtKind::Unless {
            condition,
            body,
            else_body,
        } => {
            uses_of_expression_in(condition, uses);
            uses_of_statements(body, uses);
            if let Some(body) = else_body {
                uses_of_statements(body, uses);
            }
        }
        StmtKind::While { condition, body } | StmtKind::Until { condition, body } => {
            uses_of_expression_in(condition, uses);
            uses_of_statements(body, uses);
        }
        StmtKind::For { iter, body, .. } => {
            uses_of_expression_in(iter, uses);
            uses_of_statements(body, uses);
        }
        StmtKind::Repeat { count, body } => {
            uses_of_expression_in(count, uses);
            uses_of_statements(body, uses);
        }
        StmtKind::Match {
            expr,
            arms,
            else_body,
        } => {
            uses_of_expression_in(expr, uses);
            for arm in arms {
                uses_of_expression_in(&arm.pattern, uses);
                // The guard is a condition of the function, as the condition
                // of an `if`: what it calls, the body calls (AZ-0217).
                if let Some(guard) = &arm.guard {
                    uses_of_expression_in(guard, uses);
                }
                uses_of_statements(&arm.body, uses);
            }
            if let Some(body) = else_body {
                uses_of_statements(body, uses);
            }
        }
        StmtKind::Try {
            body,
            catch_clause,
            finally_body,
        } => {
            uses_of_statements(body, uses);
            if let Some(catch) = catch_clause {
                uses_of_statements(&catch.body, uses);
            }
            if let Some(body) = finally_body {
                uses_of_statements(body, uses);
            }
        }
        StmtKind::Raise(expr) => uses_of_expression_in(expr, uses),
        StmtKind::OwnAlloc { value, .. } => uses_of_expression_in(value, uses),
        StmtKind::Break
        | StmtKind::Continue
        | StmtKind::Pass
        | StmtKind::Import { .. }
        | StmtKind::FromImport { .. }
        | StmtKind::Export { .. }
        | StmtKind::OwnDecl { .. } => {}
    }
}

fn uses_of_optional(expr: &Option<Box<Expr>>, uses: &mut Uses) {
    if let Some(expr) = expr {
        uses_of_expression_in(expr, uses);
    }
}

fn uses_of_expression_in(expr: &Expr, uses: &mut Uses) {
    match &expr.node {
        ExprKind::Int(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Str(_)
        | ExprKind::None => {}
        ExprKind::Name(name) => {
            uses.0.insert(name.clone());
        }
        ExprKind::BinOp { left, right, .. } => {
            uses_of_expression_in(left, uses);
            uses_of_expression_in(right, uses);
        }
        ExprKind::Range { start, end } => {
            uses_of_expression_in(start, uses);
            uses_of_expression_in(end, uses);
        }
        ExprKind::UnaryOp { operand, .. }
        | ExprKind::Await(operand)
        | ExprKind::Deref(operand)
        | ExprKind::Borrow { place: operand }
        | ExprKind::Alloc { value: operand, .. } => uses_of_expression_in(operand, uses),
        ExprKind::Call {
            callee,
            args,
            kwargs,
        } => {
            if let ExprKind::Name(name) = &callee.node {
                uses.1.insert(name.clone());
            }
            uses_of_expression_in(callee, uses);
            for arg in args {
                uses_of_expression_in(arg, uses);
            }
            for (_, value) in kwargs {
                uses_of_expression_in(value, uses);
            }
        }
        ExprKind::Attr { object, .. } => uses_of_expression_in(object, uses),
        ExprKind::Index { object, index } => {
            uses_of_expression_in(object, uses);
            uses_of_expression_in(index, uses);
        }
        ExprKind::Slice {
            object,
            start,
            end,
            step,
        } => {
            uses_of_expression_in(object, uses);
            uses_of_optional(start, uses);
            uses_of_optional(end, uses);
            uses_of_optional(step, uses);
        }
        ExprKind::List(items) | ExprKind::Tuple(items) => {
            for item in items {
                uses_of_expression_in(item, uses);
            }
        }
        ExprKind::Dict(entries) => {
            for (key, value) in entries {
                uses_of_expression_in(key, uses);
                uses_of_expression_in(value, uses);
            }
        }
        ExprKind::Lambda { body, .. } => uses_of_expression_in(body, uses),
        ExprKind::IfExpr {
            condition,
            then_expr,
            else_expr,
        } => {
            uses_of_expression_in(condition, uses);
            uses_of_expression_in(then_expr, uses);
            uses_of_expression_in(else_expr, uses);
        }
        // A part of an interpolated string is parsed as the expression it
        // spells (AZ-0161): its names are the ones the lambda reads.
        ExprKind::InterpStr(parts) => {
            for part in parts {
                if let azro_ast::InterpPart::Var(text) = part
                    && let Ok(expr) = interpolation::part_expression(text, expr.span)
                {
                    uses_of_expression_in(&expr, uses);
                }
            }
        }
        ExprKind::Pipeline {
            input,
            callee,
            extra_args,
            ..
        } => {
            uses_of_expression_in(input, uses);
            uses_of_expression_in(callee, uses);
            for arg in extra_args {
                uses_of_expression_in(arg, uses);
            }
        }
        ExprKind::NullCoalesce { left, right } => {
            uses_of_expression_in(left, uses);
            uses_of_expression_in(right, uses);
        }
    }
}

fn value_type(op: &Op) -> Type {
    match op {
        Op::ConstInt(_) => Type::Int,
        Op::ConstFloat(_) => Type::Float,
        Op::ConstBool(_) => Type::Bool,
        Op::ConstStr(_) => Type::Str,
        Op::ConstNone => Type::None,
        Op::Unary { op, .. } => match op {
            IrUnaryOp::I2F | IrUnaryOp::FNeg | IrUnaryOp::FSqrt => Type::Float,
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
        Op::FnRef { .. } | Op::FnClosure { .. } => Type::Function,
        Op::ClosureGet { .. } => Type::Dynamic,
        _ => Type::Dynamic,
    }
}

/// The module-level slot of the binding `name` (AZ-0149): the slot the module
/// body stores and a function loads.
pub fn module_slot(name: &str) -> SlotId {
    SlotId::new(format!("global.{name}"))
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
    /// The parameters written without an annotation, which the body treats as
    /// integers (D0025): the refusal of a `for` loop over one names the two
    /// annotations that translate (the decision (550)).
    unannotated: HashSet<String>,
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
    /// The proof that a value is a string box on every path reaching a use,
    /// which admits `len` and an index to the services of a string
    /// (AZ-0200; `translate/string_paths.rs`).
    string_paths: string_paths::StringPaths,
    /// The boxes of the module-level bindings that hold a string, typed `str`
    /// or built as strings, that a function reads (the decisions (556) and
    /// (561)): strings for the services of a string, which the
    /// string plan of the Typed IR proves nothing of, the read of a slot
    /// being no string box on its rules; the concatenation, the comparison
    /// and the interpolation join them never ([`Self::is_proven_string`]).
    loaded_strings: HashSet<ValueId>,
    /// The values the translation knows to be lists at run time although
    /// their type is `dynamic`: the results of a list literal (AZ-0099,
    /// slice 4b). A name bound to one of them is the same value.
    lists: HashSet<ValueId>,
    /// The values the translation knows to be tuples at run time although
    /// their type is `dynamic`: the results of a tuple literal (AZ-0159). The
    /// rules of the design refuse by name a construct that changes or slices
    /// a tuple the translation knows.
    tuples: HashSet<ValueId>,
    /// The values of the elements of each list literal, in order, with the
    /// values appended to it since (AZ-0121, slice 2): what `list.sum` reads
    /// to know that every element is a number. A list the translation knows
    /// without an entry here (a parameter annotated `list`, a list a callee
    /// returned, the result of `map` or `filter`) has elements it does not
    /// know. The table describes the list on every path that reaches a sum:
    /// a store by index replaces or joins an element
    /// ([`Builder::store_element`]), and a list a callee may change loses its
    /// entry ([`Builder::value_given_away`]).
    list_elements: HashMap<ValueId, Vec<ValueId>>,
    /// The values the translation knows to be dicts at run time although
    /// their type is `dynamic` (AZ-0099, slice 4d; the decision (291)): the
    /// results of a dict literal, of a call of a function annotated `-> dict`
    /// and a parameter annotated `dict`. A name bound to one of them is the
    /// same value.
    dicts: HashSet<ValueId>,
    /// The functions of the file whose return annotation is `dict`.
    dict_callees: HashSet<String>,
    /// The parameters of the file annotated `dict`, by function and by
    /// position (AZ-0099, TYPES-19; P11 of VERIFY-52).
    dict_params: HashMap<String, Vec<bool>>,
    /// The names the import statements of the top level of the file bind
    /// (AZ-0121): empty for the verification and for a function translated
    /// alone.
    imports: &'a BoundImports,
    /// The names the import statements of the top level bind to the units of
    /// the program (AZ-0306): `None` for the verification and for a function
    /// translated alone.
    units: Option<&'a FileImports>,
    /// The declarations of the functions of other units the body calls
    /// (AZ-0306, R-IMP1), one per call; the caller keeps one per symbol.
    declarations: Vec<Function>,
    /// The `while` loops being translated, innermost last.
    loops: Vec<Loop>,
    /// The depth of the conditional bodies being translated (an arm of an
    /// `if`, the body of a loop: [`Builder::conditional_body`]), which no
    /// path has to run. A store by index into a list there joins the element
    /// it stores with the one the list may still hold on another path, where
    /// a store outside any such body replaces the element
    /// ([`Builder::store_element`]).
    conditional: usize,
    /// Whether a `return` gave a value whose type is open.
    returned_unknown: bool,
    /// The value of every `const.int` of the function, by value: the
    /// native entry decides the result type of `**` on two ints from the
    /// constant exponent (slice R1d).
    constants: HashMap<ValueId, i64>,
    /// The function is under the `mem explicit` modifier (AZ-0145, slice 1):
    /// its forms translate, its body is kept as ownership facts and analysed.
    explicit: bool,
    /// The owner locals of an explicit function, in the order of their
    /// declaration (A2: one frame slot per owner local).
    owners: Vec<crate::OwnerLocal>,
    /// The reference locals of an explicit function, by name: the locals a
    /// `let r = &o` or a copy of a reference bound.
    references: HashSet<String>,
    /// The statements of an explicit function with their two points (A1).
    statements: Vec<crate::StatementPoint>,
    /// The headers of the conditionals of an explicit function (A7): a
    /// statement of its own whose `after` is the entry of the terminator of
    /// the block of its condition, published with the statements.
    headers: Vec<crate::StatementPoint>,
    /// The entry of the terminator of the block the last `terminate` closed:
    /// the `after` point of a statement that ends the flow.
    last_exit: Option<crate::IrPoint>,
    /// The result of the function is annotated `list` (VERIFY-49, F2): a
    /// scalar returned where no path returns a list is then a type error by
    /// name. A scalar returned beside a list keeps the boxing of RTMEM-29.
    list_result: bool,
    /// The function is annotated `-> str`: every `return` gives a `str`, a
    /// string box the caller owns (AZ-0191; the decision (544)).
    str_result: bool,
    /// The name of the function, for a refusal that names it.
    function: String,
    /// The annotation of that result, `list` or `dict`: the kind the
    /// function must return on some path, named by the refusal.
    result_kind: &'static str,
    /// The first `return` of a scalar of a function whose result is `list`:
    /// its span and the type returned.
    scalar_return: Option<(Span, Type)>,
    /// Whether a `return` of a function whose result is `list` gave a list.
    list_returned: bool,
    /// The functions lifted from the lambdas of the body (AZ-0066, slice 1).
    lambdas: Vec<Function>,
    /// The bodies of `try` statements and of lambdas lifted in this function,
    /// with the names and the types each captured: a `try` or a lambda in a
    /// `finally` is lifted once and called on both paths of the `try` of the
    /// `finally` (AZ-0175, AZ-0182; [`Builder::lift_once`]).
    lifted: Vec<(String, Vec<(String, Type)>)>,
    /// The module-level bindings a function may read, with the type and the
    /// collection of their value (AZ-0149); `None` for the verification, where
    /// nothing is read.
    module_bindings: Option<&'a HashMap<String, ModuleBinding>>,
    /// The collection of every local the module body binds, by name (AZ-0149):
    /// `Some(kind)` while every value bound to the name holds the same
    /// collection, `None` once one holds another or none. The module body
    /// alone fills it; [`Builder::note_binding`] does.
    collections: HashMap<String, Option<Collection>>,
    /// The class of every local the module body binds to a class box or to
    /// an instance alone, by name (AZ-0158): `Some(name)` while every value
    /// bound to the name is of the same class, `None` once one is of another
    /// class or of neither kind. [`Builder::note_binding`] fills it, as it
    /// fills `collections`.
    classes_of: HashMap<String, Option<String>>,
    /// The classes of the file (AZ-0158): `None` for a function translated
    /// alone and for the verification.
    classes: Option<&'a Classes>,
    /// The class whose method the function is (AZ-0158): `self` is then an
    /// instance of that class or of a subclass, whose attributes the method
    /// assigns without a check of the shape.
    method_of: Option<&'a ClassDesc>,
    /// The values the translation knows to be class boxes, with the name of
    /// the class (AZ-0158): the results of `class.new` and the reads of a
    /// module-level binding that holds a class.
    class_boxes: HashMap<ValueId, String>,
    /// The values the translation knows to be instances, with the name of
    /// their class (AZ-0158): the results of `instance.new`, `self` in a
    /// lifted method, and the reads of a module-level binding that holds an
    /// instance.
    instances: HashMap<ValueId, String>,
    /// The function each function value names (AZ-0167): what a `fn.ref`
    /// or a `fn.closure` builds, a function of the file or a lifted lambda. A
    /// call through the value binds its arguments by that signature.
    function_of: HashMap<ValueId, String>,
    /// Whether the function is the module body, which stores the bindings.
    module_body: bool,
    /// The declared type `T?` of each name (AZ-0208): a `let` annotated `T?`
    /// and a parameter annotated `T?`. The flow type of a name is the type
    /// of its value; the declaration decides a store and a join.
    declared: HashMap<String, Type>,
    /// The result the annotation of the function names for the null (AZ-0208):
    /// `int`, and `int?`. `None` for no annotation and every other result.
    declared_result: Option<Type>,
    /// The name of each read inside a function of a module-level binding
    /// annotated `T?` (AZ-0216): a refusal names the binding of a value
    /// that no local holds.
    module_read: HashMap<ValueId, String>,
    /// The values a null test bound a name to ([`nullable::narrow`]). A join
    /// of a module-level binding annotated `T?` leaves such an entry out
    /// where the other path holds none: the name is read anew, as its
    /// declared union. A store rebinds the name in the function and is never
    /// left out that way.
    narrowed: HashSet<ValueId>,
    /// The module-level slots this function reads or writes.
    module_slots: BTreeSet<String>,
    /// The arms of `if` and `match` statements being translated, innermost
    /// last counted (AZ-0156): a destructuring assignment inside one is
    /// refused by name.
    arms: usize,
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
        explicit: bool,
        dict_callees: &HashSet<String>,
        dict_params: &HashMap<String, Vec<bool>>,
        imports: &'a BoundImports,
        units: Option<&'a FileImports>,
        module_bindings: Option<&'a HashMap<String, ModuleBinding>>,
        classes: Option<&'a Classes>,
    ) -> Self {
        let mut env = HashMap::new();
        let mut types = HashMap::new();
        // A parameter annotated `list` is a list the translation knows (AZ-0099,
        // slice 4c): `append`, the index, `len` and the loop recognise it; one
        // annotated `dict` is a dict the translation knows (slice 4d). A box of
        // `dynamic` type without that annotation (a parameter of a lambda
        // without annotation, AZ-0066, TYPES-23) is a box of any kind: the
        // services refuse it at run time when it is no collection.
        let mut lists = HashSet::new();
        let mut dicts = HashSet::new();
        let mut declared = HashMap::new();
        for (source, param) in def.params.iter().zip(params) {
            env.insert(source.name.clone(), param.name.clone());
            types.insert(param.name.clone(), param.ty.clone());
            // A parameter annotated `T?` is declared (AZ-0208).
            if nullable::member_of(&param.ty).is_some() {
                declared.insert(source.name.clone(), param.ty.clone());
            }
            if matches!(&source.ty, Some(TypeExpr::Name(name)) if name == "dict") {
                dicts.insert(param.name.clone());
            } else if matches!(&source.ty, Some(TypeExpr::Name(name)) if name == "list") {
                lists.insert(param.name.clone());
            }
            script.parameter(&source.name, at);
        }
        // A lifted method receives an instance of its class as `self`
        // (AZ-0158): its attributes are read, assigned and called on the box.
        let method_of = classes.and_then(|classes| classes.method_class(&def.name));
        let mut instances = HashMap::new();
        if let (Some(class), Some(first)) = (method_of, params.first()) {
            instances.insert(first.name.clone(), class.name.as_str().to_owned());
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
            unannotated: def
                .params
                .iter()
                .filter(|param| param.ty.is_none())
                .map(|param| param.name.clone())
                .collect(),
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
            string_paths: string_paths::StringPaths::default(),
            loaded_strings: HashSet::new(),
            lists,
            tuples: HashSet::new(),
            dicts,
            dict_callees: dict_callees.clone(),
            list_elements: HashMap::new(),
            dict_params: dict_params.clone(),
            imports,
            units,
            declarations: Vec::new(),
            loops: Vec::new(),
            conditional: 0,
            returned_unknown: false,
            constants: HashMap::new(),
            explicit,
            owners: Vec::new(),
            references: HashSet::new(),
            statements: Vec::new(),
            headers: Vec::new(),
            last_exit: None,
            list_result: matches!(&def.return_ty, Some(TypeExpr::Name(name)) if name == "list" || name == "dict"),
            str_result: matches!(&def.return_ty, Some(TypeExpr::Name(name)) if name == "str"),
            function: def.name.clone(),
            result_kind: if matches!(&def.return_ty, Some(TypeExpr::Name(name)) if name == "dict") {
                "dict"
            } else {
                "list"
            },
            scalar_return: None,
            list_returned: false,
            lambdas: Vec::new(),
            lifted: Vec::new(),
            module_bindings,
            module_body: def.name == crate::MODULE_BODY,
            declared,
            declared_result: nullable::declared_result(&def.return_ty),
            module_read: HashMap::new(),
            narrowed: HashSet::new(),
            module_slots: BTreeSet::new(),
            collections: HashMap::new(),
            classes_of: HashMap::new(),
            classes,
            method_of,
            class_boxes: HashMap::new(),
            instances,
            function_of: HashMap::new(),
            arms: 0,
        }
    }

    /// The collection `value` is, when the builder knows it to be a list, a
    /// dict, a class box or an instance; `None` for any other value.
    fn collection_of(&self, value: &ValueId) -> Option<Collection> {
        if self.lists.contains(value) {
            Some(Collection::List)
        } else if self.dicts.contains(value) {
            Some(Collection::Dict)
        } else if self.class_boxes.contains_key(value) {
            Some(Collection::Class)
        } else if self.instances.contains_key(value) {
            Some(Collection::Instance)
        } else {
            None
        }
    }

    /// The module body binds `name` to `value` (AZ-0149): the collection of
    /// the binding stays the one of the values bound to it so far while they
    /// agree, and becomes none as soon as one differs. A function that reads
    /// the binding is told a collection only when every value the body gives
    /// the name is that collection, whatever the path the body takes. The
    /// class of a binding that holds a class box or an instance follows the
    /// same rule (AZ-0158).
    fn note_binding(&mut self, name: &str, value: &ValueId) {
        let holds = self.collection_of(value);
        let collection = self.collections.entry(name.to_owned()).or_insert(holds);
        if *collection != holds {
            *collection = None;
        }
        // A function value a binding holds alone is published the same way
        // (AZ-0167): a function reading the binding binds the arguments of
        // its call by the signature of that function.
        let class = self
            .class_boxes
            .get(value)
            .or_else(|| self.instances.get(value))
            .or_else(|| self.function_of.get(value))
            .cloned();
        let recorded = self
            .classes_of
            .entry(name.to_owned())
            .or_insert(class.clone());
        if *recorded != class {
            *recorded = None;
        }
    }

    /// Binds every name a lifted lambda captures (AZ-0066, slice 2) to a
    /// read of its environment, the first parameter `env` of the lifted
    /// function: `%n = closure.get %env, i` for the captured value `i`, in
    /// the order the `fn.closure` lists them. The environment holds boxes; a
    /// name the enclosing function typed as a scalar is read back as that
    /// scalar through an `unbox`, whose check the box of the arrow always
    /// passes; a box (a list, a built string) is bound as the box read; a
    /// captured value whose type at its capture is `function` is read back
    /// as `function` (AZ-0185, the decision (540)): the box is a function
    /// box, so a call of the name is a `dyn.call` of it, as the call of a
    /// function value held by a local is. The verifier ties `dynamic` and
    /// `function` to the read and no other type (R1).
    fn bind_captures(&mut self, env: &Param, captures: &[(String, Type)], span: Span) {
        self.types.insert(env.name.clone(), Type::Function);
        for (index, (name, ty)) in captures.iter().enumerate() {
            let read = self.compute_typed(
                "n",
                Op::ClosureGet {
                    env: env.name.clone(),
                    index: index as u32,
                },
                if *ty == Type::Function {
                    Type::Function
                } else {
                    Type::Dynamic
                },
                span,
            );
            let value = match ty {
                Type::Int | Type::Float | Type::Bool => {
                    let scalar = self.fresh_value("c");
                    self.types.insert(scalar.clone(), ty.clone());
                    self.emit(
                        Some(scalar.clone()),
                        Some(ty.clone()),
                        Op::Unbox { operand: read },
                        span,
                    );
                    scalar
                }
                _ => read,
            };
            // A `str` the lambda captures is read as the string box the
            // environment holds: a string for `len` and an index (AZ-0200).
            if *ty == Type::Str {
                self.note_captured_string(value.clone());
            }
            self.env.insert(name.clone(), value);
        }
    }

    /// A7: the header of a conditional of an explicit function, published as
    /// a statement of its own. Its span is the condition; a position inside
    /// it resolves to the entry of the terminator of the block that holds
    /// the condition, which is `after`, the point before the branch. The
    /// analysis places a site that follows a last use in the header before
    /// that branch (VERIFY-24, F1.1): resolved to the whole conditional, the
    /// site was lowered after the merge, and a rebind of the owner in the
    /// arms then read through the block released and released it twice.
    fn header(&mut self, condition: &Expr, at: crate::IrPoint) {
        if !self.explicit {
            return;
        }
        self.headers.push(crate::StatementPoint {
            start: self.lines.position(condition.span.start),
            end: self.lines.position(condition.span.end),
            at,
            after: self.point(),
        });
    }

    /// The point the next instruction of the open block has.
    fn point(&self) -> crate::IrPoint {
        crate::IrPoint {
            block: self.current.label.as_str().to_owned(),
            index: self.current.instrs.len(),
        }
    }

    /// The index of the owner local `name`, when the function declared one.
    fn owner_index(&self, name: &str) -> Option<usize> {
        self.owners.iter().position(|owner| owner.name == name)
    }

    /// Whether `name` is an owner local of the function.
    fn is_owner(&self, name: &str) -> bool {
        self.owner_index(name).is_some()
    }

    /// Whether `name` is a local bound to a value of the explicit domain: an
    /// owner, or a reference.
    fn is_explicit_local(&self, name: &str) -> bool {
        self.is_owner(name) || self.references.contains(name)
    }

    /// Whether `name` is a local of the function before an assignment
    /// defines it.
    fn is_defined(&self, name: &str) -> bool {
        self.env.contains_key(name)
    }

    /// Whether the ownership facts name `name`: a parameter, a local, an
    /// owner or a reference of the function, which has a place in its frame.
    /// A module-level binding has none (AZ-0149) — its value is loaded from
    /// the slot of the module — so a `return`, an assignment or a call that
    /// holds it records no use of a place for it: the replay of the facts
    /// looks every name it receives up among the locals.
    fn holds_a_place(&self, name: &str) -> bool {
        self.is_defined(name)
    }

    /// The ownership event of an assignment that stores a computed value
    /// into `name`: a write when `name` is a local already, and its
    /// declaration otherwise. The native entry defines a name nothing
    /// defined yet, as a `let` does, and the script of a `mem explicit`
    /// function must hold that declaration before any write into it: the
    /// replay looks the local up (AZ-0145; the panic F5 of VERIFY-51 names).
    fn assigned(&self, name: &str, defined: bool, script: &mut Script, at: Position) {
        if defined {
            script.write(name, at);
        } else {
            script.local(name, at);
        }
    }

    /// The element type of an allocation `alloc T(v)`: `int` or `float`, the
    /// two element types of the first slice (V11). Anything else is refused
    /// by name, as is a written alignment, which waits for its slice.
    fn element_type(ty: &TypeExpr, align: Option<u32>, span: Span) -> Result<Type, Outside> {
        if let Some(align) = align {
            return Err(Outside::new(
                &format!(
                    "the alignment `align {align}` of an allocation of the explicit memory domain, \
                     which waits for a later slice (E-MEM-LAYOUT)"
                ),
                span,
            ));
        }
        match ty {
            TypeExpr::Name(name) if name == "int" => Ok(Type::Int),
            TypeExpr::Name(name) if name == "float" => Ok(Type::Float),
            _ => Err(Outside::new(
                &format!(
                    "an explicit block of `{}`, where the first slice admits `int` and `float`",
                    type_text(ty)
                ),
                span,
            )),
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
        // A function value is a box too (AZ-0066): the print and the list
        // literal take it as one.
        matches!(
            self.type_of(value),
            Type::Dynamic | Type::Union(_) | Type::Function
        )
    }

    /// The condition of a control-flow construct of the native entry: a
    /// `bool` as is, an `int` or a `str` through `truthy`, as the interpreter
    /// decides truthiness; a value of another type is outside the subset.
    fn condition(&mut self, expr: &Expr, script: &mut Script) -> Result<ValueId, Outside> {
        let value = self.expr(expr, script)?;
        // A condition of a nullable type that no test narrowed is refused by
        // name (AZ-0208).
        if let Some(outside) = nullable::refusal(self, &value, expr.span) {
            return Err(outside);
        }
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
                // A built string the loop carries (AZ-0140): a `dynamic`
                // parameter; the verifier decides whether every edge into the
                // header passes a string box.
                Type::Dynamic if self.built_strings.contains(&before[name]) => Type::Dynamic,
                // A `str` the loop assigns to (AZ-0140, slice (c)): the body
                // may build a string for it, so the parameter is `dynamic`
                // too. The entry edge passes the literal, which takes its
                // static box where the lowering crosses it (ABI 3.3), and the
                // back edge the string the body built: a string box on every
                // edge, which the verifier checks.
                Type::Str => Type::Dynamic,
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
            if ty == Type::Dynamic {
                self.built_strings.insert(value.clone());
            }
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
            // A `str` the body assigns to a carried string (AZ-0140, slice
            // (c)): the edge passes the literal to the `dynamic` parameter as
            // the entry edge of the loop does, and the lowering boxes it where
            // it crosses.
            let literal = param.ty == Type::Dynamic && self.type_of(&value) == Type::Str;
            if !literal && !self.unknown.contains(&value) && self.type_of(&value) != param.ty {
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
        // The back edge passes the carried names their values: the proof of
        // a loop parameter reads them (AZ-0200).
        self.note_string_back_edge(args[skip..].to_vec());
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
            Head::List { .. } | Head::String { .. } => "for",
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
            // A10: the count of the list is read once, before the header, so
            // every R25 of the body reads an element of the box the entry
            // captured, as the retired interpreter iterates a copy.
            Head::String { string, .. } => {
                let total = self.compute_typed(
                    "t",
                    Op::StrLen {
                        string: string.clone(),
                    },
                    Type::Int,
                    span,
                );
                args.insert(0, self.compute("k", Op::ConstInt(0), span));
                let counter = self.fresh_value("k");
                self.types.insert(counter.clone(), Type::Int);
                head_params.push(Param {
                    name: counter,
                    ty: Type::Int,
                });
                Some(total)
            }
            Head::List { list, .. } => {
                let total =
                    self.compute_typed("t", Op::ListLen { list: list.clone() }, Type::Int, span);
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
                Head::List { .. } => unreachable!("the length of the list was evaluated"),
                Head::String { .. } => unreachable!("the length of the string was evaluated"),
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
        // The loop carries names: the proof of its parameters, a string box
        // on every path, is decided by its entry, its back edges and its
        // breaks (AZ-0200). The counter of a `repeat` or a `for` is no
        // carried name.
        let counter_first = usize::from(total.is_some());
        self.open_string_loop(
            head_params[counter_first..]
                .iter()
                .map(|param| param.name.clone())
                .collect(),
            exit_params.iter().map(|param| param.name.clone()).collect(),
            carried.iter().map(|name| before[name].clone()).collect(),
        );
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
        if let Head::List { list, name } = &given {
            // The element of the iteration: read through R25 with its own slot
            // of handle, and bound to the loop variable, a local of the body
            // alone (the translation refuses a loop variable that already
            // names a local).
            let index = self
                .loops
                .last()
                .map(|loopy| loopy.head_params[0].name.clone())
                .expect("the loop was pushed");
            let element = self.compute_typed(
                "t",
                Op::ListGet {
                    list: list.clone(),
                    index,
                },
                Type::Dynamic,
                span,
            );
            self.env.insert(name.clone(), element);
            script.local(name, self.lines.position(span.start));
        }
        if let Head::String { string, name } = &given {
            // The scalar value of the iteration: read through R52 as a built
            // string and bound to the loop variable, as the element of a list
            // is (AZ-0164).
            let index = self
                .loops
                .last()
                .map(|loopy| loopy.head_params[0].name.clone())
                .expect("the loop was pushed");
            let element = self.compute_typed(
                "t",
                Op::StrGet {
                    string: string.clone(),
                    index,
                },
                Type::Dynamic,
                span,
            );
            self.built_strings.insert(element.clone());
            self.env.insert(name.clone(), element);
            script.local(name, self.lines.position(span.start));
        }
        self.conditional_body(body, script)?;
        if !self.dead {
            let args = self.back_edge_args()?;
            self.terminate(Terminator::Jump {
                target: head.clone(),
                args,
                loc,
            });
        }
        self.loops.pop();
        self.close_string_loop();
        self.start(exit);
        self.current.params = exit_after;
        self.env = before;
        for (index, name) in carried.iter().enumerate() {
            self.env
                .insert(name.clone(), self.current.params[index].name.clone());
        }
        Ok(())
    }

    /// The list a `for` loop iterates, when the translation knows one
    /// (AZ-0099, slice 4c): a list literal, or a name the translation knows
    /// to be a list (a literal, a parameter annotated `list`). `None` for any
    /// other iterable: a name is refused by [`Self::for_refused`] with its
    /// kind, and any other iterable keeps the refusal by name of the loop.
    fn for_list(&mut self, iter: &Expr, script: &mut Script) -> Result<Option<ValueId>, Outside> {
        // The iteration of a dict stays outside the slice (AZ-0099, slice 4d):
        // a rank-based iteration is not stable under an insertion. Refused by
        // name, before the loop is taken for one over a list.
        let is_dict = match &iter.node {
            ExprKind::Dict(_) => true,
            ExprKind::Name(name) => {
                self.env
                    .get(name)
                    .is_some_and(|value| self.dicts.contains(value))
                    || (DICT_BINDING
                        && self
                            .module_binding(name)
                            .is_some_and(|binding| binding.collection == Some(Collection::Dict)))
                    // A name read through its slot or load (a module-level
                    // binding): the value it evaluates to decides, as it does
                    // for `len`; a name refused below was a pure read.
                    || self
                        .expr(iter, script)
                        .is_ok_and(|value| self.dicts.contains(&value))
            }
            _ => false,
        };
        if is_dict {
            // The loop over a dict (AZ-0165): the snapshot of its keys, a new
            // list R56 builds before the loop reads it; the loop is then the
            // loop over a list, and the loop variable a key.
            return self.for_dict(iter, script);
        }
        // A string the translation knows, a literal or a name bound to one
        // (AZ-0164): a local, a parameter annotated `str` or a module-level
        // binding that holds a string (the decisions (556) and (561)). An
        // index loop over
        // `str.len` with `str.get`, never a list built from its characters.
        // Refused by name inside a `mem explicit` function, which creates a
        // managed object.
        if str_literal(iter).is_some()
            || match &iter.node {
                ExprKind::Name(name) => {
                    self.env
                        .get(name)
                        .is_some_and(|value| self.is_string(&value.clone()))
                        || self.module_binding_is_string(name)
                }
                _ => false,
            }
        {
            if self.explicit {
                return Err(mem_managed("a `for` loop over a string", iter.span));
            }
            let string = self.expr(iter, script)?;
            // A `str` value takes the box the string plan proves a string box;
            // a built string and the box of a module-level binding stay as
            // they are, the latter recorded among the loaded strings.
            let string = if self.type_of(&string) == Type::Str {
                let boxed = self.boxed_as(&string, Type::Dynamic, iter.span);
                self.built_strings.insert(boxed.clone());
                boxed
            } else {
                string
            };
            return Ok(Some(string));
        }
        let known = match &iter.node {
            ExprKind::List(_) | ExprKind::Tuple(_) | ExprKind::Range { .. } => true,
            ExprKind::Call {
                callee,
                args,
                kwargs,
            } => match &callee.node {
                // The built-in `range(..)`, unless a function of the file or a
                // module-level binding carries the name (BIND-7; the decision
                // on F3 of the review of LANG-28): a call of a binding is
                // decided by [`Builder::call`], which refuses by name a value
                // that is no function.
                ExprKind::Name(name) if self.module_binding(name).is_some() => {
                    self.expr(iter, script)?;
                    false
                }
                ExprKind::Name(name) => {
                    is_range(name, args.len(), kwargs.is_empty()) && !self.is_function_of_file(name)
                }
                _ => false,
            },
            // A name bound to a list, or to a box whose kind the translation
            // does not know: a list the callee returned, which the service
            // refuses at run time if it is no list. A box whose kind the
            // translation knows and that is no list (an instance, a class box,
            // a function value) is never one: [`Self::for_refused`] names it.
            // A module-level binding the module body knows to be a list is
            // that list inside the function too.
            ExprKind::Name(name) => {
                self.env.get(name).is_some_and(|value| {
                    self.lists.contains(value)
                        || (self.is_box(value)
                            && self.type_of(value) != Type::Function
                            && !self.instances.contains_key(value)
                            && !self.class_boxes.contains_key(value))
                }) || self
                    .module_binding(name)
                    .is_some_and(|binding| binding.collection == Some(Collection::List))
            }
            _ => false,
        };
        if !known {
            return Ok(None);
        }
        self.list_domain("a `for` loop over a list", iter.span)?;
        Ok(Some(self.list_operand(iter, script)?))
    }

    /// The refusal of a `for` loop whose iterable [`Self::for_list`] took for
    /// none (the decision (550)): over a name, the name and the kind of its
    /// value when the translation knows it, with the form the loop needs. A
    /// parameter written without an annotation is an integer (D0025): the
    /// refusal names the two annotations that translate, and no call site
    /// decides the kind of its argument. A name whose kind the translation
    /// cannot tell says so. `None` for any other iterable, which keeps the
    /// name of the statement.
    fn for_refused(&self, iter: &Expr) -> Option<String> {
        const NEEDS: &str = "the loop needs a list, a dict or a string the compiler knows";
        let ExprKind::Name(name) = &iter.node else {
            return None;
        };
        let untold =
            || format!("a `for` loop over `{name}`, whose kind the compiler cannot tell: {NEEDS}");
        let of_kind =
            |kind: String| format!("a `for` loop over `{name}`, which is {kind}: {NEEDS}");
        if let Some(value) = self.env.get(name) {
            // While the body left it its integer (D0025); assigned a value of
            // another kind, the parameter is named as any local is.
            if self.unannotated.contains(name) && self.type_of(value) == Type::Int {
                return Some(format!(
                    "a `for` loop over `{name}`, a parameter without an annotation, which is an integer: \
                     annotate it `{name}: str` to loop over its characters, or `{name}: list` to loop \
                     over its elements"
                ));
            }
            return Some(of_kind(match self.collection_of(value) {
                Some(Collection::Instance) => "an instance".to_owned(),
                Some(Collection::Class) => "a class".to_owned(),
                _ => describe_type(&self.type_of(value)),
            }));
        }
        let Some(binding) = self.module_binding(name) else {
            return Some(untold());
        };
        Some(match (&binding.ty, binding.collection) {
            (_, Some(Collection::Instance)) => of_kind("an instance".to_owned()),
            (_, Some(Collection::Class)) => of_kind("a class".to_owned()),
            (Type::Int | Type::Float | Type::Bool | Type::Str | Type::Function, _) => {
                of_kind(describe_type(&binding.ty))
            }
            _ => untold(),
        })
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
            let exit = loopy.exit.clone();
            let args = self.loop_args(&carried, &params, keyword)?;
            // The break passes its values to the exit parameters: the proof
            // of an exit parameter reads them (AZ-0200).
            self.note_string_break(args.clone());
            (exit, args)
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
        // The condition of the left operand: `false` for the null box, which
        // is never truthy (R15; `condition_of` decides it once).
        let cond = self.condition_of(lhs.clone(), left.span)?;
        // The null value is its box (AZ-0170), false-y.
        let null_left = self.type_of(&lhs) == Type::None;
        let lhs = if null_left {
            self.boxed(&lhs, left.span)
        } else {
            lhs
        };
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
        // The null value on the right is its box too.
        let null_right = self.type_of(&rhs) == Type::None;
        let rhs = if null_right {
            self.boxed(&rhs, right.span)
        } else {
            rhs
        };
        // A function value is no operand of a logical operator either: the
        // left one is refused by `condition_of`, and the right one by name
        // here, as beside a binary operator, and not by the verifier of the
        // Typed IR once the side is boxed (AZ-0163: `x or f`, the reduced
        // case of the fuzz target of the front end).
        if self.type_of(&rhs) == Type::Function {
            return Err(Outside::new(
                &format!(
                    "the operator `{}` on {}",
                    crate::op_name(op),
                    describe_type(&Type::Function)
                ),
                span,
            ));
        }
        let lhs_unknown = self.unknown.contains(&lhs);
        let rhs_unknown = self.unknown.contains(&rhs);
        let lhs_ty = self.type_of(&lhs);
        let rhs_ty = self.type_of(&rhs);
        let same = !lhs_unknown && !rhs_unknown && lhs_ty == rhs_ty;
        // The null value enters as its box: the paths give two boxes of two
        // kinds, and the result is a box (AZ-0170).
        let ty = if same {
            lhs_ty.clone()
        } else if lhs_unknown || rhs_unknown || null_left || null_right {
            Type::Dynamic
        } else {
            union_of(
                &[lhs_ty.clone(), rhs_ty.clone()],
                "a logical operator on a boxed value",
            )
            .map_err(|mut outside| {
                outside.span = span;
                outside
            })?
        };
        let right_arg = if same || null_right {
            rhs.clone()
        } else {
            self.boxed_as(&rhs, ty.clone(), right.span)
        };
        let after_right = self.fresh_label();
        let right_tail = self.take(after_right);
        let right_events = script.cut(mark);
        self.start(short_label);
        let short_arg = if same || null_left {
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
            // The null box is never truthy (R15): its condition is `false`
            // (AZ-0170).
            Type::None => Ok(self.compute("k", Op::ConstBool(false), span)),
            // The truthiness of a `str` is `len != 0`: an empty string is
            // false (AZ-0213, the decision (571)); `not`, `and` and `or` take
            // this condition, computed here alone. A `str` constant held in
            // the function is the borrowed pair the lowering decides through
            // one `truthy`. Any other `str` (a parameter, a block parameter,
            // a call result, a string built at run time) is its box: its
            // length goes through `str.len` (R54), a raising row; `truthy`
            // raises nothing, so the box never goes through it. Inside a
            // `mem explicit` function that read is refused by name, as `len`.
            Type::Str if self.is_str_constant(&value) => {
                Ok(self.compute_typed("t", Op::Truthy { operand: value }, Type::Bool, span))
            }
            Type::Str => {
                let length = self.string_len(&value, span)?;
                let zero = self.compute("k", Op::ConstInt(0), span);
                Ok(self.compute_typed(
                    "t",
                    Op::Binary {
                        op: BinaryOp::INe,
                        lhs: length,
                        rhs: zero,
                    },
                    Type::Bool,
                    span,
                ))
            }
            Type::Dynamic if self.unknown.contains(&value) => {
                // Open in a provisional pass; the final pass decides.
                Ok(self.compute_typed("t", Op::Truthy { operand: value }, Type::Bool, span))
            }
            ty => Err(Outside::new(
                &format!(
                    "a condition that is {}, where a condition is an `int`, a `bool` or a `str`",
                    describe_type(&ty)
                ),
                span,
            )),
        }
    }

    /// Whether `value` is defined by a `str` constant of the function: the
    /// borrowed pair of the lowering (ABI 3.2). Every other `str` value (a
    /// parameter, a block parameter, a call result, a built string) is its
    /// box (ABI 3.3).
    fn is_str_constant(&self, value: &ValueId) -> bool {
        self.current
            .instrs
            .iter()
            .chain(self.blocks.iter().flat_map(|block| &block.instrs))
            .any(|instruction| {
                instruction.result.as_ref() == Some(value)
                    && matches!(instruction.op, Op::ConstStr(_))
            })
    }

    fn boxed_as(&mut self, value: &ValueId, ty: Type, span: Span) -> ValueId {
        let (boxed, instruction) = self.box_of(value, ty, span);
        self.current.instrs.push(instruction);
        boxed
    }

    /// The box of `value` written with the type `ty`: its result and its
    /// instruction, which the caller emits where it belongs. The open block
    /// for `boxed_as`; the block of the arm itself for a conditional
    /// expression, whose arms are both closed by the time their common type
    /// is known (AZ-0140; F3 of VERIFY-51: a box emitted into the open block
    /// there was lost, and the edge passed a value nothing defined).
    fn box_of(&mut self, value: &ValueId, ty: Type, span: Span) -> (ValueId, Instruction) {
        let boxed = self.fresh_value("t");
        self.types.insert(boxed.clone(), ty.clone());
        let op = Op::Box {
            operand: value.clone(),
        };
        self.raising |= raises(&op);
        let instruction = Instruction {
            result: Some(boxed.clone()),
            ty: Some(ty),
            op,
            loc: self.lines.loc(span.start),
        };
        (boxed, instruction)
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
            .map(|(name, value)| (name.clone(), nullable::published(self, name, value)))
            .collect()
    }

    /// The names whose value where the body ends is a built string: the one
    /// place the module body publishes the strings it built, beside the
    /// types of [`Self::locals`] (the decision (561)).
    fn built_string_bindings(&self) -> BTreeSet<String> {
        self.env
            .iter()
            .filter(|(_, value)| self.built_strings.contains(value))
            .map(|(name, _)| name.clone())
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
    /// edge reaches. The entry of the terminator is remembered: it is the
    /// `after` point of the statement that ends the flow (A1).
    fn terminate(&mut self, term: Terminator) {
        self.last_exit = Some(self.point());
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

    /// Why `name` is no value of the function: neither a parameter nor a
    /// local, or a name an import bound (AZ-0121), which the native path
    /// calls and never gives a value to.
    fn unbound(&self, name: &str) -> String {
        // A name an import of a unit bound (AZ-0306): a function of another
        // unit is called and never passed, and a module binding is called
        // through.
        if let Some(construct) = self.unit_unbound(name) {
            return construct;
        }
        match self.imports.get(name) {
            Some(Imported::Module(module)) => format!(
                "`{name}`, which an import binds to the module `{module}`: the native path calls \
                 its functions ({}) and gives no value to a module",
                module_calls(module, name)
            ),
            Some(Imported::Function {
                module,
                name: function,
            }) => format!(
                "`{name}`, which an import binds to `{function}` of the module `{module}`: the \
                 native path calls it (`{name}(x)`) and gives no value to a function"
            ),
            None => format!("`{name}`, which is neither a parameter nor a local of the function"),
        }
    }

    fn name(&mut self, name: &str, span: Span, script: &mut Script) -> Result<ValueId, Outside> {
        let value = match self.env.get(name).cloned() {
            Some(value) => value,
            None => {
                // A function of the file used as a value (AZ-0066, slice 1): the box
                // of its descriptor, through `fn.ref`. The verification keeps to its
                // fragment, and an explicit function holds no function value: a call
                // of one may put a managed object on the call path.
                if self.executable() && self.is_function_of_file(name) {
                    if self.explicit {
                        return Err(Outside::new(
                            &format!(
                                "the function `{name}` as a value inside a `mem explicit` function: a call of \
                             the value may put a managed object on the call path ({MEM_MANAGED})"
                            ),
                            span,
                        ));
                    }
                    // The name is read here: a reference above the definition of
                    // the function is a read before a definition, as a call is.
                    script.read(name, self.lines.position(span.start));
                    return Ok(self.function_value(name, span));
                }
                // A module-level binding read inside a function (AZ-0149): the
                // box of its module-level slot, unboxed to a scalar kind. A
                // `mem explicit` function reads a scalar or the null value
                // alone (C-3 of the review VERIFY-70; the decision (226) of
                // the Director): a binding of any other type may hold a
                // managed object, a list, a dict or a built string, whose box
                // carries a global handle.
                match self.module_binding(name) {
                    Some(binding) => {
                        if self.explicit
                            && !matches!(
                                binding.ty,
                                Type::Int | Type::Float | Type::Bool | Type::None
                            )
                        {
                            return Err(Outside::new(
                                &managed_binding_refusal(name, &binding.ty),
                                span,
                            ));
                        }
                        return Ok(self.module_load(name, &binding, span));
                    }
                    None => return Err(Outside::new(&self.unbound(name), span)),
                }
            }
        };
        script.read(name, self.lines.position(span.start));
        Ok(value)
    }

    /// The module-level binding `name`, when a function may read it.
    fn module_binding(&self, name: &str) -> Option<ModuleBinding> {
        self.module_bindings.as_ref()?.get(name).cloned()
    }

    /// Whether the module-level binding `name` holds a string, as
    /// [`ModuleBinding::holds_string`] states it: [`Self::module_load`] records
    /// the box of the binding among the loaded strings, and [`Self::for_list`]
    /// takes the loop over its characters.
    fn module_binding_is_string(&self, name: &str) -> bool {
        self.module_binding(name)
            .is_some_and(|binding| binding.holds_string())
    }

    /// A read of the module-level binding `name` inside a function (AZ-0149):
    /// `load.global` of its slot gives a box; a scalar binding is unboxed to
    /// its kind through R16, and a static string or a managed value stays the
    /// box, which carries a global handle when the value is managed. The box
    /// of a binding the module body knows to be a list or a dict is a list or
    /// a dict the function knows too: the index, the store, the append, `len`
    /// and `in` recognise it, and the services resolve its global handle. A
    /// binding that holds a string, typed `str` or built as a string by the
    /// module body, is a string the services of a string take inside the
    /// function, as at the top level (the decisions (556) and (561)); a
    /// binding of another kind keeps its rule. A binding annotated `T?` at
    /// the top level is read as that union by the facts of the translation,
    /// narrowed by `??` and by a null test (AZ-0216; [`nullable::loaded`]).
    fn module_load(&mut self, name: &str, binding: &ModuleBinding, span: Span) -> ValueId {
        let slot = module_slot(name);
        self.module_slots.insert(slot.as_str().to_owned());
        let loaded = self.compute_typed("global.", Op::LoadGlobal { slot }, Type::Dynamic, span);
        match &binding.ty {
            Type::Int | Type::Float | Type::Bool => {
                return self.compute_typed(
                    "unbox.",
                    Op::Unbox { operand: loaded },
                    binding.ty.clone(),
                    span,
                );
            }
            _ => {}
        }
        // The declared union of a binding annotated `T?` (AZ-0216).
        nullable::loaded(self, name, binding, loaded.clone());
        match binding.collection {
            Some(Collection::List) => {
                self.lists.insert(loaded.clone());
            }
            Some(Collection::Dict) => {
                self.dicts.insert(loaded.clone());
            }
            // A class box or an instance the body binds (AZ-0158): the
            // function knows the class of the value it reads.
            Some(Collection::Class) => {
                if let Some(class) = &binding.class {
                    self.class_boxes.insert(loaded.clone(), class.clone());
                }
            }
            Some(Collection::Instance) => {
                if let Some(class) = &binding.class {
                    self.instances.insert(loaded.clone(), class.clone());
                }
            }
            None => {}
        }
        // The box of a string the module body binds, a `str` or one it built:
        // recorded apart from the built strings, since the string plan proves
        // no string box of the read of a slot ([`Self::is_proven_string`]).
        // The kind of the binding is stated by [`ModuleBinding::holds_string`]
        // alone.
        if binding.holds_string() {
            self.loaded_strings.insert(loaded.clone());
        }
        loaded
    }

    /// A write of the module-level binding `name` by the module body
    /// (AZ-0149): beside the local the body keeps reading, the box of the
    /// value goes to the module-level slot through `store.box`, so a function
    /// called later reads it. A managed value makes the body raising: its
    /// lowering registers the value in the global root table, a call whose
    /// status takes the error edge.
    fn store_module_binding(&mut self, name: &str, value: &ValueId, span: Span) {
        if !self.module_body {
            return;
        }
        // Every binding of the module body counts, including those of the
        // pass that settles the kinds before the functions are translated.
        self.note_binding(name, value);
        if self.module_binding(name).is_none() {
            return;
        }
        let managed = self.lists.contains(value)
            || self.dicts.contains(value)
            || self.built_strings.contains(value)
            // A class box or an instance (AZ-0158) is registered as a list is.
            || self.class_boxes.contains_key(value)
            || self.instances.contains_key(value);
        let boxed = if self.is_box(value) {
            value.clone()
        } else {
            self.boxed(value, span)
        };
        let slot = module_slot(name);
        self.module_slots.insert(slot.as_str().to_owned());
        self.emit(
            None,
            None,
            Op::StoreBox {
                slot,
                operand: boxed,
            },
            span,
        );
        self.raising |= managed;
    }

    fn stmts(&mut self, list: &[Stmt], script: &mut Script) -> Result<(), Outside> {
        for stmt in list {
            if self.dead {
                return Ok(());
            }
            let at = self.point();
            self.one_statement(stmt, script)?;
            // A1: the two points of the statement, for the correspondence
            // with the positions of the ownership tables.
            if self.explicit {
                let after = match &self.last_exit {
                    Some(exit) if self.dead => exit.clone(),
                    _ => self.point(),
                };
                self.statements.push(crate::StatementPoint {
                    start: self.lines.position(stmt.span.start),
                    end: self.lines.position(stmt.span.end),
                    at,
                    after,
                });
            }
        }
        Ok(())
    }

    /// The statements of a body that no path has to run: an arm of an `if`,
    /// the body of a loop. Every construct that translates such a body goes
    /// through here, since a store by index into a list reads the depth
    /// ([`Builder::store_element`]).
    fn conditional_body(&mut self, list: &[Stmt], script: &mut Script) -> Result<(), Outside> {
        self.conditional += 1;
        let result = self.stmts(list, script);
        self.conditional -= 1;
        result
    }

    fn one_statement(&mut self, stmt: &Stmt, script: &mut Script) -> Result<(), Outside> {
        match &stmt.node {
            StmtKind::Pass => {}
            // The parser turns the implicit return into a `return`; a bare
            // expression that remains is evaluated and its value dropped.
            StmtKind::Expr(expr) => {
                // The print service whose value is dropped is the
                // statement of the listings: the instruction alone.
                if let Some(args) = self.print_call(expr) {
                    self.print(expr, args, script)?;
                } else if let Some(place) = self.release_call(expr) {
                    self.release(stmt.span, place, script)?;
                } else {
                    self.expr(expr, script)?;
                }
            }
            _ => self.stmt(stmt, script)?,
        }
        Ok(())
    }

    /// The one argument of `expr` when it is the explicit release
    /// `release(o)`: a call of the name `release` that no parameter, no local,
    /// no function of the file and no module-level binding binds, with one
    /// positional argument (AZ-0145, section 1.4: the release is recognised
    /// by its name, as `print` is; BIND-7: a module-level binding of the name
    /// wins inside a function, and the call is then a call of that binding,
    /// refused by name in a `mem explicit` function as every call through a
    /// function value is). `None` in an ordinary function, where the name is a
    /// call, and for a call of any other name or with another number of
    /// arguments: that call is decided by the rules of every call
    /// ([`Builder::call`]). The argument is read only once the
    /// conditions hold (`then`, not `then_some`: the closure runs after the
    /// test), so a call with no argument is not an index out of bounds
    /// (AZ-0145, the repair of F-T17-3 of TYPES-17).
    fn release_call<'e>(&self, expr: &'e Expr) -> Option<&'e Expr> {
        if !self.explicit {
            return None;
        }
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
            && name == RELEASE
            && !self.env.contains_key(name)
            && !self.is_function_of_file(name)
            && self.module_binding(name).is_none()
            && args.len() == 1)
            .then(|| &args[0])
    }

    /// `release(o)`: the explicit release of an owner (R21 at run time). The
    /// argument is an owner local that holds a value here; the instruction
    /// defines no value and raises nothing. In the facts the release moves
    /// the value out of the owner, so a later use is refused by the analysis.
    fn release(&mut self, span: Span, place: &Expr, script: &mut Script) -> Result<(), Outside> {
        let ExprKind::Name(name) = &place.node else {
            return Err(Outside::new(
                "`release(v)` with an argument that is not the name of an owner",
                place.span,
            ));
        };
        if !self.is_owner(name) {
            return Err(Outside::new(
                &format!("`release({name})`, where `{name}` is not an owner declared with `own`"),
                place.span,
            ));
        }
        let owner = self.owner_value(name, place.span, script)?;
        self.emit(None, None, Op::MemBlockRelease { owner }, span);
        script.release(name, self.lines.position(span.start));
        Ok(())
    }

    /// The value of the owner local `name`, which must hold one on every
    /// path that reaches `span`: a use of an owner that a branch initialized
    /// only on some paths is refused here, by name and with the position
    /// (A2: such a local has no value of the IR after the join). The read
    /// is recorded in the facts.
    fn owner_value(
        &mut self,
        name: &str,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let Some(value) = self.env.get(name).cloned() else {
            return Err(Outside::new(
                &format!(
                    "a use of the owner `{name}`, which is not initialized on every path that reaches it"
                ),
                span,
            ));
        };
        script.read(name, self.lines.position(span.start));
        Ok(value)
    }

    /// Declares the owner local `name` (AZ-0145, A2): the local has one frame
    /// slot and one layout, whose element type is the one the source wrote
    /// (`own o: float`) and `int` when the declaration writes none (`own o`):
    /// a later allocation of another element type is refused by name, and the
    /// refusal names the default. In the facts the local is an owner of pure
    /// memory, not initialized.
    fn declare_owner(
        &mut self,
        name: &str,
        element: Option<Type>,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        if self.is_parameter(name) {
            return Err(Outside::new(
                &format!("an owner `{name}` that shadows the parameter `{name}`"),
                span,
            ));
        }
        if self.is_owner(name) {
            return Err(Outside::new(
                &format!("the owner `{name}`, which is declared already"),
                span,
            ));
        }
        if self.env.contains_key(name) {
            return Err(Outside::new(
                &format!(
                    "the owner `{name}`, which names a local of the function already: \
                     an owner is declared by its first `own`"
                ),
                span,
            ));
        }
        self.owners.push(crate::OwnerLocal {
            name: name.to_owned(),
            element: element.unwrap_or(Type::Int),
            align: BLOCK_ALIGN,
            values: Vec::new(),
        });
        script.owner(name, self.lines.position(span.start));
        Ok(())
    }

    /// The value of `expr`, which initializes a block whose element type is
    /// `element`: the value must be of that type, as the verifier requires of
    /// `mem.block.alloc` (V11); a conversion is not invented.
    fn element_value(
        &mut self,
        expr: &Expr,
        element: &Type,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let value = self.expr(expr, script)?;
        let ty = self.type_of(&value);
        if &ty != element {
            return Err(Outside::new(
                &format!(
                    "the value of an explicit block of `{element}`, which is {}",
                    describe_type(&ty)
                ),
                span,
            ));
        }
        Ok(value)
    }

    /// `own o = alloc T(v)` or `o = alloc T(v)`: one allocation through R20,
    /// whose result is bound to the owner local `o`. The layout of `o` is
    /// fixed by its first allocation: a second allocation of another element
    /// type is refused (A5, one layout per owner local, since the release
    /// recomputes the layout from the type). In the facts the statement is
    /// an initialization of the owner, which the analysis reads as releasing
    /// any value it held before.
    fn bind_owner(
        &mut self,
        name: &str,
        value: ValueId,
        element: Type,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        let index = self.owner_index(name).expect("an owner local");
        let owner = &self.owners[index];
        if owner.element != element || owner.align != BLOCK_ALIGN {
            let held = owner.element.clone();
            return Err(Outside::new(
                &format!(
                    "an explicit block of `{element}` into the owner `{name}`, which holds `{held}` \
                     (the element type of its declaration, `int` when `own {name}` wrote none): \
                     one layout per owner (the release recomputes the layout from the type)"
                ),
                span,
            ));
        }
        let result = self.compute_typed(
            "o",
            Op::MemBlockAlloc {
                value,
                align: BLOCK_ALIGN,
            },
            Type::Own {
                element: Box::new(element),
                align: BLOCK_ALIGN,
            },
            span,
        );
        self.env.insert(name.to_owned(), result.clone());
        self.owners[index].values.push(result);
        script.init(name, self.lines.position(span.start));
        Ok(())
    }

    /// `r = &o`, `let r = &o`: the shared borrow of the owner `o` (rule 3 of
    /// the proposal); the reference is the address of the block of `o`, no
    /// service is called. `r` becomes a reference local, declared in the
    /// facts as a shared reference; a local that holds another kind of value
    /// is refused.
    fn borrow_into(
        &mut self,
        name: &str,
        place: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        let ExprKind::Name(owner) = &place.node else {
            return Err(Outside::new(
                "a borrow `&p` of a place that is not the name of an owner: the first slice borrows an owner by its name",
                place.span,
            ));
        };
        if !self.is_owner(owner) {
            return Err(Outside::new(
                &format!(
                    "a borrow `&{owner}`, where `{owner}` is not an owner declared with `own`"
                ),
                place.span,
            ));
        }
        let value = self.owner_value(owner, place.span, script)?;
        let Type::Own { element, .. } = self.type_of(&value) else {
            unreachable!("the value of an owner local has the type of an owner");
        };
        let result = self.compute_typed(
            "r",
            Op::MemBlockBorrow { owner: value },
            Type::Ref { element },
            span,
        );
        let at = self.lines.position(span.start);
        if self.declare_reference(name, span)? {
            script.ref_local(name, at);
        }
        self.env.insert(name.to_owned(), result);
        script.borrow(name, owner, at);
        Ok(())
    }

    /// `s = r` for a reference `r`: the copy of the holder of a loan, which
    /// keeps the owner of `r` live as long as `s` is. `s` becomes a reference
    /// local.
    fn copy_reference(
        &mut self,
        name: &str,
        source: &str,
        value: ValueId,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        let at = self.lines.position(span.start);
        if self.declare_reference(name, span)? {
            script.ref_local(name, at);
        }
        self.env.insert(name.to_owned(), value);
        script.copy(name, source, at);
        Ok(())
    }

    /// The local `name` receives a reference: it is declared as a reference
    /// local when it is new, and must be one when it exists. Returns whether
    /// it is new, so that the caller declares it in the facts.
    fn declare_reference(&mut self, name: &str, span: Span) -> Result<bool, Outside> {
        if self.is_parameter(name) {
            return Err(Outside::new(
                &format!("a reference `{name}` that shadows the parameter `{name}`"),
                span,
            ));
        }
        if self.is_owner(name) {
            return Err(Outside::new(
                &format!("a reference assigned to the owner `{name}`"),
                span,
            ));
        }
        if !self.references.insert(name.to_owned()) {
            return Ok(false);
        }
        if self.env.contains_key(name) {
            self.references.remove(name);
            return Err(Outside::new(
                &format!(
                    "a reference assigned to `{name}`, which holds a value that is not a reference"
                ),
                span,
            ));
        }
        Ok(true)
    }

    /// `let name [: int] = value` (AZ-0145: with the forms of the explicit
    /// domain, inside a `mem explicit` function only).
    fn let_binding(
        &mut self,
        name: &str,
        value: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        let at = self.lines.position(span.start);
        if self.explicit && self.is_owner(name) {
            return Err(Outside::new(
                &format!("a `let` that rebinds the owner `{name}`"),
                span,
            ));
        }
        match &value.node {
            ExprKind::Alloc { .. } => {
                return Err(if self.explicit {
                    Outside::new(
                        "`alloc T(v)` outside the initialization of an owner (`own o = alloc T(v)` or `o = alloc T(v)`)",
                        value.span,
                    )
                } else {
                    mem_exit(describe_explicit_expr(value), value.span)
                });
            }
            ExprKind::Borrow { place } => {
                if !self.explicit {
                    return Err(mem_exit(describe_explicit_expr(value), value.span));
                }
                return self.borrow_into(name, place, value.span, script);
            }
            // A4: an owner is never copied into another local; the IR has no
            // form for a move between owners and the slot of the target
            // would be released without having been written.
            ExprKind::Name(source) if self.explicit && self.is_owner(source) => {
                return Err(Outside::new(
                    &format!(
                        "the owner `{source}` read as a value into `{name}`: an owner is moved \
                         between owners by no form of this slice (a move between owners is refused)"
                    ),
                    value.span,
                ));
            }
            ExprKind::Name(source) if self.explicit && self.references.contains(source) => {
                let value = self.env[source].clone();
                return self.copy_reference(name, source, value, span, script);
            }
            _ => {}
        }
        let bound = self.expr(value, script)?;
        if self.explicit && self.references.contains(name) {
            return Err(Outside::new(
                &format!(
                    "a value that is not a reference bound to `{name}`, which is a reference local"
                ),
                span,
            ));
        }
        self.store_module_binding(name, &bound, span);
        self.env.insert(name.to_owned(), bound);
        script.local(name, at);
        Ok(())
    }

    fn stmt(&mut self, stmt: &Stmt, script: &mut Script) -> Result<(), Outside> {
        let span = stmt.span;
        let at = self.lines.position(span.start);
        match &stmt.node {
            StmtKind::OwnAlloc {
                name,
                ty,
                value,
                align,
            } if self.explicit => {
                let element = Self::element_type(ty, *align, span)?;
                let value = self.element_value(value, &element, span, script)?;
                self.declare_owner(name, Some(element.clone()), span, script)?;
                self.bind_owner(name, value, element, span, script)
            }
            StmtKind::OwnDecl { name, ty } if self.explicit => {
                let element = match ty {
                    None => None,
                    Some(written) => Some(Self::element_type(written, None, span)?),
                };
                self.declare_owner(name, element, span, script)
            }
            // An owner outside a `mem explicit` function: E-MEM-EXIT.
            StmtKind::OwnAlloc { .. } | StmtKind::OwnDecl { .. } => {
                Err(mem_exit(explicit_statement(stmt), span))
            }
            StmtKind::Let { name, ty, value } => {
                if self.is_parameter(name) {
                    return Err(Outside::new(
                        &format!("a `let` that shadows the parameter `{name}`"),
                        span,
                    ));
                }
                // The annotation of a `let` (AZ-0208): `int` and `string` are
                // admitted and decide nothing; `T?` declares the name.
                let declared = nullable::let_type(ty, span)?;
                if let Some(declared) = declared {
                    self.declared.insert(name.clone(), declared);
                }
                self.let_binding(name, value, span, script)?;
                nullable::check_stored(self, name, &self.env[name], span)
            }
            StmtKind::Assign { target, value } => {
                let AssignTarget::Name(name) = target else {
                    // `xs[i] = v` (AZ-0099, slice 4b): `list.set`; `d[k] = v`
                    // (slice 4d): `dict.set`.
                    let AssignTarget::Index { object, index } = target else {
                        // `d.name = v` on a dict the translation knows (AZ-0099,
                        // slice 4d): `d["name"] = v` through `dict.set`;
                        // `p.x = v` on an instance (AZ-0158) through R49.
                        let AssignTarget::Attr { object, field } = target else {
                            return Err(Outside::new("an assignment to a field", span));
                        };
                        return self.attribute_assign(object, field, value, span, script);
                    };
                    return self.collection_index_assign(object, index, value, span, script);
                };
                // The native entry defines a name nothing defined yet, as the
                // interpreter does (`x = 1` at the top level of a file).
                if !self.env.contains_key(name) && !self.executable() {
                    return Err(Outside::new(
                        &format!(
                            "an assignment to `{name}`, which is not a local of the function \
                             ({NOT_A_LOCAL_OF_A_VERIFIED_FILE}: `let {name} = …`)"
                        ),
                        span,
                    ));
                }
                // VERIFY-24, F4.2: an owner holds a block of the explicit
                // domain alone; the allocation is the one assignment it takes
                // (a move between owners is refused below, A4).
                let moves_an_owner =
                    matches!(&value.node, ExprKind::Name(source) if self.is_owner(source));
                if self.explicit
                    && self.is_owner(name)
                    && !matches!(value.node, ExprKind::Alloc { .. })
                    && !moves_an_owner
                {
                    return Err(Outside::new(
                        &format!(
                            "a value of another kind assigned to the owner `{name}`: \
                             an owner holds a block of the explicit domain alone, allocated by \
                             `own {name} = alloc T(v)` or `{name} = alloc T(v)`"
                        ),
                        span,
                    ));
                }
                match &value.node {
                    // The explicit domain (AZ-0145): an allocation into an
                    // owner declared alone, a borrow into a reference.
                    ExprKind::Alloc {
                        ty,
                        value: init,
                        align,
                    } => {
                        if !self.explicit {
                            return Err(mem_exit(describe_explicit_expr(value), value.span));
                        }
                        let element = Self::element_type(ty, *align, value.span)?;
                        let init = self.element_value(init, &element, value.span, script)?;
                        if !self.is_owner(name) {
                            return Err(Outside::new(
                                &format!(
                                    "an allocation into `{name}`, which is not an owner declared with `own`"
                                ),
                                span,
                            ));
                        }
                        return self.bind_owner(name, init, element, span, script);
                    }
                    ExprKind::Borrow { place } => {
                        if !self.explicit {
                            return Err(mem_exit(describe_explicit_expr(value), value.span));
                        }
                        return self.borrow_into(name, place, span, script);
                    }
                    // A parameter is assigned as a local is (decision D0024):
                    // its name then names the new value on the paths that follow.
                    ExprKind::Name(source) => {
                        // A4: a move between owners is refused by name.
                        if self.explicit && self.is_owner(source) {
                            return Err(Outside::new(
                                &format!(
                                    "a move of the owner `{source}` into `{name}`: a move between owners \
                                     is refused in this slice (the Typed IR has no form for it, and the \
                                     slot of `{name}` would be released without having been written)"
                                ),
                                span,
                            ));
                        }
                        if self.explicit && self.references.contains(source) {
                            let value = self.env[source].clone();
                            return self.copy_reference(name, source, value, span, script);
                        }
                        let defined = self.is_defined(name);
                        let source_value = self.name(source, value.span, script)?;
                        if self.explicit && self.references.contains(name) {
                            return Err(Outside::new(
                                &format!(
                                    "a value that is not a reference assigned to `{name}`, which is a reference local"
                                ),
                                span,
                            ));
                        }
                        nullable::check_stored(self, name, &source_value, span)?;
                        self.store_module_binding(name, &source_value, span);
                        self.env.insert(name.clone(), source_value);
                        if !defined {
                            script.local(name, at);
                        } else if self.holds_a_place(source) {
                            script.copy(name, source, at);
                        } else {
                            // The source is a module-level binding: the local
                            // is written with a value that is no place of the
                            // frame.
                            script.write(name, at);
                        }
                    }
                    _ => {
                        let defined = self.is_defined(name);
                        let value = self.expr(value, script)?;
                        if self.explicit && self.references.contains(name) {
                            return Err(Outside::new(
                                &format!(
                                    "a value that is not a reference assigned to `{name}`, which is a reference local"
                                ),
                                span,
                            ));
                        }
                        nullable::check_stored(self, name, &value, span)?;
                        self.store_module_binding(name, &value, span);
                        self.env.insert(name.clone(), value);
                        self.assigned(name, defined, script, at);
                    }
                }
                Ok(())
            }
            StmtKind::AugAssign { target, op, value } => {
                let Some(current) = self.env.get(target).cloned() else {
                    return Err(Outside::new(
                        &format!(
                            "an augmented assignment to `{target}`, which is not a local of the \
                             function ({NOT_A_LOCAL_OF_A_VERIFIED_FILE})"
                        ),
                        span,
                    ));
                };
                script.read(target, at);
                let rhs = self.expr(value, script)?;
                let result = self.binary(*op, current, rhs, span)?;
                self.division_edge(*op, at, script);
                nullable::check_stored(self, target, &result, span)?;
                self.store_module_binding(target, &result, span);
                self.env.insert(target.clone(), result);
                script.write(target, at);
                Ok(())
            }
            StmtKind::Return(value) => self.return_value(value.as_ref(), script, span),
            // A `match` with literal arms and an optional `else` (AZ-0169): the
            // native entry alone, a function alone — the top level keeps the
            // refusal of the gate, and the verification keeps its refusal by
            // name. Inside a `mem explicit` function the statement is refused
            // by name, as a loop is: the ownership facts of its arms wait.
            StmtKind::Match { .. } if self.explicit => {
                Err(Outside::new(match_statement::IN_EXPLICIT, span))
            }
            StmtKind::Match {
                expr,
                arms,
                else_body,
            } if self.executable() && !self.module_body => {
                self.match_statement(expr, arms, else_body.as_deref(), span, script)
            }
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
            // AZ-0145, section 3.6 rule 8: the ownership facts of the native
            // entry are straight-line until a later slice records a loop as
            // the builder's `loop_`, so a loop inside an explicit function is
            // refused by name: a release placed from those facts could land
            // inside the body of the loop.
            StmtKind::While { .. } | StmtKind::Until { .. } | StmtKind::Repeat { .. }
                if self.explicit =>
            {
                Err(Outside::new(
                    &format!(
                        "{}, which the first slice refuses inside a `mem explicit` function: the \
                         ownership facts of a loop wait for a later slice",
                        describe_stmt(stmt)
                    ),
                    span,
                ))
            }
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
            // `for name in xs` over a list the translation knows (AZ-0099,
            // slice 4c): the shape of `repeat`, with the count read once through
            // R24 and the element read through R25 at the start of the body.
            // The loop variable lives in the body alone, so one that already
            // names a local is refused: a read after the loop would find the
            // old value. Any other iterable keeps the refusal by name, which
            // names a name it could not take and its kind (`for_refused`).
            StmtKind::For { name, iter, body } if self.executable() => {
                match self.for_list(iter, script)? {
                    Some(list) => {
                        // The head the loop takes, which the refusal of the
                        // loop variable names (the decision (550)).
                        let string = self.is_string(&list);
                        if self.env.contains_key(name) {
                            return Err(Outside::new(
                                &format!(
                                    "the loop variable `{name}` of a `for` loop over {}, which is \
                                     already a local of the function: the loop variable lives in the \
                                     body of the loop alone in this slice",
                                    if string { "a string" } else { "a list" }
                                ),
                                span,
                            ));
                        }
                        let given = if string {
                            Head::String {
                                string: list.clone(),
                                name: name.clone(),
                            }
                        } else {
                            Head::List {
                                list,
                                name: name.clone(),
                            }
                        };
                        self.loop_shape(given, body, span, script)
                    }
                    None => Err(Outside::new(
                        &self
                            .for_refused(iter)
                            .unwrap_or_else(|| describe_stmt(stmt)),
                        span,
                    )),
                }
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
            // A destructuring assignment (AZ-0156), with `let` or without.
            StmtKind::LetDestruct { pattern, value } if self.executable() => {
                self.destructure(pattern, value, span, script)
            }
            // A class declared at the top level of the file (AZ-0158): the
            // module body declares it. The verification refuses it by name,
            // as the body of a function refuses a class declared inside it.
            StmtKind::ClassDef(class) => {
                if !self.module_body {
                    return Err(Outside::new("a class definition inside a function", span));
                }
                // The verification refuses a class of the top level by the
                // name the gate gives it.
                if !self.executable() {
                    return Err(Outside::new("a class definition", span));
                }
                if !self
                    .classes
                    .is_some_and(|classes| classes.declares_at(span))
                {
                    return Err(Outside::new(CLASS_IN_A_BLOCK, span));
                }
                self.class_declaration(class, span, script)
            }
            // A `try` statement with its clauses and a `raise` (AZ-0157): the
            // native entry alone; the verification keeps its refusal by name.
            StmtKind::Try {
                body,
                catch_clause,
                finally_body,
            } if self.executable() => self.try_statement(
                body,
                catch_clause.as_ref(),
                finally_body.as_deref(),
                span,
                script,
            ),
            StmtKind::Raise(expr) if self.executable() => self.raise_value(expr, script, span),
            // A function defined inside a function (AZ-0168): the native
            // entry alone; the verification, and the module body (a function
            // is declared at the top level of the file alone), keep the
            // refusal by name.
            StmtKind::FnDef(def) if self.executable() && !self.module_body => {
                self.nested_function(def, span, script)
            }
            _ => Err(Outside::new(&describe_stmt(stmt), span)),
        }
    }

    /// A `try` statement with its `catch` clause and its `finally` body
    /// (AZ-0157, the design D-A). The body is lifted into a function
    /// `@<try L:C>` of result `none`, named by the position of the `try` and
    /// built as a lambda is ([`Self::lambda`]): every parameter or local of
    /// the enclosing function that the body reads is captured by value
    /// through the environment a `fn.closure` builds here, and the body
    /// assigns none of them. A `try` written in a `finally` is translated on
    /// both paths of the `try` of the `finally` and lifted once: the path
    /// after the first calls the function the first lifted
    /// ([`Self::lift_once`]). The statement is a guarded call: an error of
    /// the body reaches the block `c` with the error left pending. The normal
    /// path runs `finally` and jumps to the merge. The block `c` reads the
    /// code (`err.code`), takes the error (`err.take`) and binds the name of
    /// the clause to its text when the clause names one, runs `catch` then
    /// `finally`, and jumps to the merge; without a clause, `c` runs
    /// `finally` and ends with `raise.err`, so the original error continues
    /// outward with its text. The two paths merge as the arms of an `if` do
    /// ([`Self::merge_paths`]).
    ///
    /// Refused by name: the statement inside a `mem explicit` function
    /// (E-MEM-MANAGED: the take builds a managed string on the managed
    /// heap); an assignment inside the body to a local of the enclosing
    /// function; a function definition inside the body or inside the
    /// `finally` (AZ-0168, [`nested_function::definition_in`]); a `return`,
    /// `break` or `continue` that crosses the `try`,
    /// from its body or from its `catch` clause, and a `raise`, `return`,
    /// `break` or `continue` written in the body of its `finally`, which
    /// runs on the two paths of the `try` ([`leaving::signal_leaving`]); a
    /// `try` in a `finally` whose body the two paths do not give the same
    /// names of the same types ([`Self::lift_once`]).
    fn try_statement(
        &mut self,
        body: &[Stmt],
        catch_clause: Option<&TryCatch>,
        finally_body: Option<&[Stmt]>,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        if self.explicit {
            return Err(Outside::new(
                &managed_path_refusal(
                    "a `try` statement inside a `mem explicit` function",
                    "the `catch` block reads the text of the error through R42, which creates a \
                     managed string on the managed heap",
                ),
                span,
            ));
        }
        // A signal that leaves one of the three blocks, each in its order:
        // the refusal names the signal, the block it stands in and its
        // position.
        let clauses = catch_clause.map(|catch| catch.body.as_slice());
        for (list, block) in [
            (Some(body), leaving::Block::Body),
            (clauses, leaving::Block::Catch),
            (finally_body, leaving::Block::Finally),
        ]
        .into_iter()
        .filter_map(|(list, block)| list.map(|list| (list, block)))
        {
            if let Some(leaving) = leaving::signal_leaving(list, false, block) {
                return Err(Outside::new(&leaving.refusal(), leaving.at));
            }
        }
        // A function definition in the lifted body or in the `finally` of the
        // `try` (AZ-0168): refused by name where the definition stands.
        if let Some(at) = nested_function::definition_in(body) {
            return Err(Outside::new(nested_function::IN_TRY_BODY, at));
        }
        if let Some(at) = finally_body.and_then(nested_function::definition_in) {
            return Err(Outside::new(nested_function::IN_FINALLY, at));
        }
        for (name, at) in bindings_of(body) {
            if self.env.contains_key(&name) {
                return Err(Outside::new(
                    &format!(
                        "an assignment to `{name}` inside the body of a `try`, where `{name}` is a \
                         local of the enclosing function: the body is lifted into a function of its \
                         own, which receives the locals it reads by value; an assignment inside the \
                         body to a local of the enclosing function is outside this slice"
                    ),
                    at,
                ));
            }
        }
        // The captures, as a lambda's: a name the body reads that is a
        // parameter or a local of the enclosing function. A function of the
        // file resolves in the lifted function as its callee; a module-level
        // binding a function reads is loaded there as it is here. The body
        // may give a captured list to a call that changes its elements, so
        // the elements of a captured list are no longer known here
        // ([`Self::value_given_away`]).
        let (read, _) = uses_of(body);
        let mut captured: Vec<(String, ValueId)> = Vec::new();
        for name in &read {
            if let Some(value) = self.env.get(name) {
                captured.push((name.clone(), value.clone()));
            }
        }
        for (_, value) in &captured {
            self.value_given_away(value);
        }
        let captured_values: Vec<ValueId> = captured
            .iter()
            .map(|(_, value)| {
                let ty = self.type_of(value);
                // A box is captured as it is; a scalar takes its box.
                if matches!(ty, Type::Dynamic | Type::Union(_) | Type::Function) {
                    value.clone()
                } else {
                    self.boxed(value, span)
                }
            })
            .collect();
        let capture_names: Vec<String> = captured.iter().map(|(name, _)| name.clone()).collect();
        let capture_types: Vec<(String, Type)> = captured
            .iter()
            .map(|(name, value)| (name.clone(), self.type_of(value)))
            .collect();
        let at = self.lines.loc(span.start);
        let name = format!("<try {}:{}>", at.line, at.column);
        // The body is lifted once: a `try` in a `finally` is translated on
        // both paths of the `try` of the `finally`, and the path after the
        // first calls the function the first lifted when it gives the body
        // the same names of the same types (AZ-0175; [`Builder::lift_once`]).
        let lift = self
            .lift_once(lifted::Construct::Try, &name, &capture_types)
            .map_err(|refusal| Outside::new(&refusal, span))?;
        if lift {
            let def = FnDef {
                name: name.clone(),
                params: Vec::new(),
                return_ty: None,
                body: body.to_vec(),
                mem_explicit: None,
                is_async: false,
                contracts: Vec::new(),
            };
            // The environment precedes the parameters of a lifted lambda; the
            // body of a `try` has no parameter of its own.
            let environment = (!capture_names.is_empty()).then(|| {
                let env = Param {
                    name: ValueId::new(format!("{name}.env")),
                    ty: Type::Function,
                };
                (env, capture_types.clone())
            });
            let callees = self.callees.clone();
            let dict_callees = self.dict_callees.clone();
            let translated = translate_in(
                &def,
                span,
                Vec::new(),
                &callees,
                self.results,
                self.provisional,
                self.lines,
                false,
                &dict_callees,
                &HashMap::new(),
                self.imports,
                self.units,
                // The lifted body reads the module-level bindings its enclosing
                // function reads (AZ-0149), and knows the classes of its file
                // (AZ-0158), as a lifted lambda does.
                self.module_bindings,
                environment,
                self.classes,
            )
            .map_err(|refusal| match refusal {
                Refusal::Outside(outside) => outside,
                Refusal::Ownership(_) => unreachable!("a `try` is never under the modifier"),
            })?;
            self.lambdas.extend(translated.lambdas);
            self.declarations.extend(translated.declarations);
            self.lambdas.push(translated.function);
        }
        // The guarded call: the environment of the lifted body is its one
        // argument when the body captures; the error of the body goes to `c`.
        let args: Vec<ValueId> = if capture_names.is_empty() {
            Vec::new()
        } else {
            vec![self.compute_typed(
                "f",
                Op::FnClosure {
                    callee: FnName::new(name.clone()),
                    captured: captured_values,
                },
                Type::Function,
                span,
            )]
        };
        let catch = self.fresh_label();
        let normal = self.fresh_label();
        let merge = self.fresh_label();
        let loc = self.lines.loc(span.start);
        self.compute_typed(
            "t",
            Op::Call {
                callee: FnName::new(name),
                args,
                catch: Some(catch.clone()),
            },
            Type::None,
            span,
        );
        // The block of the call ends here and the normal path continues in
        // its own block, as the block of a condition ends before the arms of
        // an `if`: the blocks the catch path closes then follow the block of
        // the call, whose error reaches them.
        let call_block = self.take(normal.clone());
        self.close(
            call_block,
            Terminator::Jump {
                target: normal,
                args: Vec::new(),
                loc,
            },
        );
        // The facts of an ordinary function are not replayed (`translate_in`),
        // and a `try` stands in no other: the events of the two paths are cut
        // away, so the facts of the statements after the `try` stay in order.
        let before = self.env.clone();
        let mark = script.mark();
        let resumed_normal = match finally_body {
            Some(list) => self.conditional_body(list, script),
            None => Ok(()),
        };
        let normal_env = std::mem::replace(&mut self.env, before.clone());
        // The open block becomes the block of the catch path.
        let normal_tail = self.take(catch.clone());
        script.cut(mark);
        let normal_dead = self.dead;
        resumed_normal?;

        // The catch path: the code, then the text of the pending error, which
        // clears it; the block starts with the two reads (V6).
        let code = self.compute_typed("k", Op::ErrCode, Type::Int, span);
        let text = self.compute_typed("e", Op::ErrTake, Type::Dynamic, span);
        self.built_strings.insert(text.clone());
        let mark = script.mark();
        let caught = match catch_clause {
            Some(catch) => {
                if let Some(err_var) = &catch.err_var {
                    self.env.insert(err_var.clone(), text.clone());
                }
                self.conditional_body(&catch.body, script)
            }
            None => Ok(()),
        };
        // The name of the clause lives in the clause alone: the `finally` of
        // this path and the merge find the name as it was before the `try`.
        if let Some(catch) = catch_clause
            && let Some(err_var) = &catch.err_var
        {
            match before.get(err_var) {
                Some(value) => {
                    self.env.insert(err_var.clone(), value.clone());
                }
                None => {
                    self.env.remove(err_var);
                }
            }
        }
        let resumed_catch = match finally_body {
            Some(list) => self.conditional_body(list, script),
            None => Ok(()),
        };
        let catch_env = std::mem::replace(&mut self.env, before.clone());
        // Without a clause the original error continues outward: the code and
        // the text R42 took are restored by R43, and the error edge follows.
        // The block of the catch path ends with the restore, unless a
        // `finally` on this path ended it already.
        if catch_clause.is_none() && !self.dead {
            self.raising = true;
            let pending = self.take(merge.clone());
            self.close(pending, Terminator::RaiseErr { code, text, loc });
            self.dead = true;
        }
        // The open block is the tail of the catch path: empty when the path
        // ended; the merge starts in it.
        let catch_tail = self.take(merge.clone());
        script.cut(mark);
        let catch_dead = self.dead;
        caught?;
        resumed_catch?;
        self.merge_paths(
            normal_env,
            catch_env,
            normal_tail,
            catch_tail,
            normal_dead,
            catch_dead,
            merge,
            "defined on one path of a `try` only",
            span,
        )?;
        Ok(())
    }

    /// `raise v` (AZ-0157): the value is boxed unless it is a box already,
    /// and `raise.value` ends the path with it. R44 stores the code 8 and
    /// `type error: <v>`, where `<v>` is the value as the print service
    /// spells it; the error edge follows, and an uncaught `raise` ends the
    /// program with that text and the status 1. A body that raised is left
    /// where a `return` leaves it: the statements after it are dead code.
    /// Inside a `mem explicit` function the statement is refused by name
    /// (E-MEM-MANAGED).
    fn raise_value(&mut self, expr: &Expr, script: &mut Script, span: Span) -> Result<(), Outside> {
        if self.explicit {
            return Err(Outside::new(
                &managed_path_refusal(
                    "a `raise` statement inside a `mem explicit` function",
                    "the error it raises is taken up by the error services of the runtime, whose \
                     texts are managed strings on the managed heap",
                ),
                span,
            ));
        }
        let value = self.expr(expr, script)?;
        // A value of the explicit domain is never boxed (V12).
        let ty = self.type_of(&value);
        if ty.is_explicit() {
            return Err(Outside::new(
                &format!(
                    "{}, raised: a value of the explicit memory domain is never boxed",
                    describe_type(&ty)
                ),
                expr.span,
            ));
        }
        let boxed = if self.is_box(&value) {
            value
        } else {
            self.boxed(&value, expr.span)
        };
        self.raising = true;
        self.terminate(Terminator::RaiseValue {
            value: boxed,
            loc: self.lines.loc(span.start),
        });
        self.dead = true;
        Ok(())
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
        let mut value = match expr {
            Some(expr) if !printed => {
                let value = self.expr(expr, script)?;
                // A value of the explicit domain does not leave its function
                // (V12): an owner or a reference returned is refused by name.
                let ty = self.type_of(&value);
                if ty.is_explicit() {
                    return Err(Outside::new(
                        &format!(
                            "{}, returned: a value of the explicit memory domain does not cross a \
                             function boundary",
                            describe_type(&ty)
                        ),
                        expr.span,
                    ));
                }
                // A function whose result is annotated `list` returns a list
                // on some path (VERIFY-49, F2): a scalar returned where no
                // path returns a list is a type error by name, decided at
                // the end of the function (`translate_in`). A scalar returned
                // beside a list is boxed at its `ret` (RTMEM-29).
                // A tuple where the result is annotated `list` or `dict`
                // (the decision (504)): `return a, b` returns a tuple.
                if self.list_result && self.tuples.contains(&value) {
                    return Err(Outside::new(
                        &format!(
                            "a tuple returned in a function whose result is annotated `{}`: \
                             `return a, b` returns a tuple, which is no {}",
                            self.result_kind, self.result_kind
                        ),
                        expr.span,
                    ));
                }
                if self.list_result && !self.is_box(&value) {
                    self.scalar_return.get_or_insert((expr.span, ty.clone()));
                } else if self.list_result {
                    self.list_returned = true;
                }
                Some(value)
            }
            _ => None,
        };
        // The declared result decides (AZ-0208): a value of a nullable type
        // that no test narrowed, or the null, is refused where the result is
        // not nullable; a member scalar of a declared `T?` crosses its `ret`
        // as the box of the union.
        if let Some(declared) = self.declared_result.clone()
            && let Some(returned) = value.as_ref()
            && !self.unknown.contains(returned)
        {
            if let Some(message) =
                nullable::return_refusal(&self.type_of(returned), &declared, &self.function)
            {
                return Err(Outside::new(&message, span));
            }
            if nullable::member_returned(&self.type_of(returned), &declared) {
                value = Some(self.boxed_as(returned, declared, span));
            }
        }
        let at = self.lines.position(span.start);
        // A bare name that is a local of the function is returned by its
        // name. A module-level binding is no local of the function: its
        // return is recorded as the return of any other expression is.
        match expr.filter(|_| !printed).map(|expr| &expr.node) {
            Some(ExprKind::Name(name)) if self.holds_a_place(name) => {
                script.return_(Some(name), at)
            }
            Some(_) => {
                let temp = self.fresh_name(".ret");
                script.local(&temp, at);
                script.return_(Some(&temp), at);
            }
            None => script.return_(None, at),
        }
        // Every `return` of a function annotated `-> str` gives a `str` (AZ-0191,
        // the decision (544)).
        if self.str_result {
            value = self.string_returned(value, span)?;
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

    /// Every `return` of a function annotated `-> str` gives a `str` (AZ-0191,
    /// the decision (544)): a literal, a parameter or local typed `str`, a
    /// call of a `-> str` function; a value whose type is open is read as a
    /// `str`. A computed string (a concatenation, an interpolation, a slice
    /// or a repeat) is a string box the Typed IR types `dynamic`: it is
    /// returned as a `str`, and the verifier admits the box at the `ret`
    /// when the string analysis proves it (AZ-0199, the decision (554)).
    /// A value of another type, and a `return` without a value, are refused
    /// by name at their position.
    fn string_returned(
        &mut self,
        value: Option<ValueId>,
        span: Span,
    ) -> Result<Option<ValueId>, Outside> {
        let Some(value) = value else {
            return Err(Outside::new(
                &format!(
                    "a `return` without a value in `{}`, a function annotated `-> str`: every \
                     `return` of the function gives a `str`",
                    self.function
                ),
                span,
            ));
        };
        if self.type_of(&value) == Type::Str {
            return Ok(Some(value));
        }
        if self.unknown.contains(&value) {
            self.types.insert(value.clone(), Type::Str);
            return Ok(Some(value));
        }
        if self.is_string(&value) {
            // A computed string crosses the boundary as the result of a `-> str`
            // function (AZ-0199, the decision (554)): the verifier admits the
            // `dynamic` box at the `ret` when the string analysis proves it,
            // as it proves an argument of a `str` parameter (AZ-0140).
            self.types.insert(value.clone(), Type::Str);
            return Ok(Some(value));
        }
        Err(Outside::new(
            &format!(
                "`return` of {} in `{}`, a function annotated `-> str`: every `return` of the \
                 function gives a `str`",
                describe_type(&self.type_of(&value)),
                self.function
            ),
            span,
        ))
    }
}

/// The head of a branch: the expression read to decide — the condition of
/// an `if` or of an `unless`, the pattern of an arm of a `match` — with the
/// point of the IR taken before its value was computed, for the ownership
/// tables of a `mem explicit` function ([`Builder::header`]), and whether the
/// construct runs its body when the condition is false: an `unless` swaps
/// the two edges.
struct Header<'e> {
    expr: &'e Expr,
    at: crate::IrPoint,
    inverted: bool,
}

/// What the true edge of a branch holds: the body of the construct, or the
/// `if` of a guard on an arm of a `match` (AZ-0217) — the condition of the
/// guard and the body of the arm on its true edge, an empty path on its
/// false one, joined in their turn inside the arm.
enum Then<'e> {
    Body(&'e [Stmt]),
    Guard { expr: &'e Expr, body: &'e [Stmt] },
}

/// What the false edge of a branch continues with.
enum Rest<'e> {
    /// The `elif` clauses and the optional `else` of an `if`; an `unless`
    /// holds no clause and its `else`.
    Elifs {
        elifs: &'e [(Expr, Vec<Stmt>)],
        else_body: Option<&'e [Stmt]>,
    },
    /// The arm `next` of a `match` on `subject`, then the optional `else`
    /// when `next` is past the last arm.
    Arms {
        subject: &'e ValueId,
        arms: &'e [MatchArm],
        next: usize,
        else_body: Option<&'e [Stmt]>,
    },
}

impl<'e> Rest<'e> {
    /// Translates the continuation in the open block: the false edge of a
    /// branch, or the block of the join after a guarded arm of a `match`.
    fn translate(
        self,
        builder: &mut Builder<'_>,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        match self {
            Rest::Elifs { elifs, else_body } => match elifs.split_first() {
                Some((first, rest)) => {
                    builder.if_chain(&first.0, &first.1, rest, else_body, span, script, false)
                }
                None => match else_body {
                    Some(body) => builder.conditional_body(body, script),
                    None => Ok(()),
                },
            },
            Rest::Arms {
                subject,
                arms,
                next,
                else_body,
            } => {
                if next < arms.len() {
                    builder.match_arm(subject, arms, next, else_body, span, script)
                } else {
                    match else_body {
                        Some(body) => builder.conditional_body(body, script),
                        None => Ok(()),
                    }
                }
            }
        }
    }
}

impl<'a> Builder<'a> {
    /// `if cond: body elif ..: .. else: ..`, and `unless cond: body else: ..`
    /// whose two edges are swapped: the head reads the condition, then the
    /// join of the two paths is [`Self::branch_join`], read by an `if`, an
    /// `unless` and a `match` alike.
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
        let header_at = self.point();
        let cond = self.condition(condition, script)?;
        self.branch_join(
            cond,
            Header {
                expr: condition,
                at: header_at,
                inverted: unless,
            },
            Then::Body(then_body),
            Rest::Elifs { elifs, else_body },
            None,
            "defined in one arm of an `if` only",
            span,
            script,
        )
    }

    /// The join of the two paths of a branch, the one skeleton read by the
    /// `if`, the `unless` and the arms of a `match` (AZ-0169): the edge
    /// `br cond` ends the open block; the true edge opens `then` — the body
    /// of the construct, or the `if` of a guard ([`Then`], AZ-0217) — and
    /// the false edge the continuation `rest`; each path is translated with
    /// the names the statement started with, its tail and its events of the
    /// ownership facts are taken, and the two paths join at `merge` through
    /// [`Self::merge_paths`], whose refusal of a local of one path only names
    /// `one_path`. `after` continues in the block of the join once the two
    /// paths are merged: the next arms of a `match` after a guarded arm,
    /// whose two false edges — the one of the comparison and the one of the
    /// guard — both reach them; `None` when the construct ends at its join.
    /// A repair of the join reaches every construct. `header` gives the
    /// position of the expression read to decide, for the ownership tables,
    /// and `span` the position of the statement for the branch event.
    #[allow(clippy::too_many_arguments)]
    fn branch_join(
        &mut self,
        cond: ValueId,
        header: Header<'_>,
        then: Then<'_>,
        rest: Rest<'_>,
        after: Option<Rest<'_>>,
        one_path: &str,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        let Header {
            expr,
            at: header_at,
            inverted,
        } = header;
        self.header(expr, header_at);
        let at = self.lines.position(span.start);
        let loc = self.lines.loc(span.start);
        let cond_local = self.fresh_name(".cond");
        script.local(&cond_local, at);
        let then_label = self.fresh_label();
        let else_label = self.fresh_label();
        let merge = self.fresh_label();
        // An `unless` runs its body when the condition is false: the two edges
        // are swapped.
        let (then_target, else_target) = if inverted {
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
        // A null test on a name narrows it in each arm (AZ-0208): the null
        // where the test holds, an `unbox` to `T` where it does not. The
        // test is read before the arms rebind the names.
        let narrowed = nullable::null_test(self, expr);
        let before = self.env.clone();
        let mark = script.mark();
        self.arms += 1;

        self.start(then_label);
        if let Some(test) = narrowed.as_ref() {
            nullable::narrow(self, test, test.null_when_true != inverted, expr.span)?;
        }
        let then_result = match then {
            Then::Body(body) => self.conditional_body(body, script),
            Then::Guard { expr: guard, body } => {
                // The guard of an arm is an `if` nested in the true path of
                // the comparison of its pattern (AZ-0217): its condition is
                // read once here, the body of the arm runs on its true edge
                // and an empty path answers its false edge; the two paths
                // join, and the next arms continue after the join of the
                // arm (`after`), as a statement follows an `if`: a pattern
                // that matched and a guard that failed reach them as a
                // pattern that did not. The guard is the header of its join,
                // so a null test in it narrows the name it tests in the body.
                let guard_at = self.point();
                let guard_cond = self.condition(guard, script)?;
                self.branch_join(
                    guard_cond,
                    Header {
                        expr: guard,
                        at: guard_at,
                        inverted: false,
                    },
                    Then::Body(body),
                    Rest::Elifs {
                        elifs: &[],
                        else_body: None,
                    },
                    None,
                    one_path,
                    span,
                    script,
                )
            }
        };
        let env_then = std::mem::replace(&mut self.env, before.clone());
        let next = self.fresh_label();
        let then_tail = self.take(next);
        let then_events = script.cut(mark);
        let then_dead = self.dead;

        self.start(else_label);
        if let Some(test) = narrowed.as_ref() {
            nullable::narrow(self, test, test.null_when_true == inverted, expr.span)?;
        }
        let else_result = rest.translate(self, span, script);
        let env_else = std::mem::replace(&mut self.env, before.clone());
        self.arms -= 1;
        let next = self.fresh_label();
        let else_tail = self.take(next);
        let else_events = script.cut(mark);
        let else_dead = self.dead;

        then_result?;
        else_result?;

        let merged_names = self.merge_paths(
            env_then, env_else, then_tail, else_tail, then_dead, else_dead, merge, one_path, span,
        )?;
        script.branch(&cond_local, then_events, else_events, merged_names, at);
        // The continuation after the join runs in the merge block.
        if let Some(after) = after {
            return after.translate(self, span, script);
        }
        Ok(())
    }

    /// Joins the two paths of a construct at the block `merge`, a label the
    /// caller took before it translated the paths: the arms of an `if`
    /// ([`Self::if_chain`]) or the normal path and the catch path of a `try`
    /// ([`Self::try_statement`]). `left_tail` and `right_tail` are the open
    /// blocks the two paths ended in; a path is dead when it ended with a
    /// `return` or a `raise` and reaches nothing. The tails end with a jump
    /// to `merge`, whose parameters carry every name the two paths bind to
    /// different values, typed as the two values when they agree and
    /// `dynamic` otherwise — save a name declared `T?`, which takes its
    /// declared union ([`nullable::join_type`]); a name the two paths bind to
    /// the same value keeps it. A module-level binding annotated `T?` one
    /// path narrowed while the other holds no entry for it is read anew
    /// after the join, as its declared union. The builder continues in the
    /// merge block. Returns the names the paths write at the join, for the
    /// ownership facts; `one_path` names, in the refusal, a local that one
    /// path alone defines while the other reaches the join.
    #[allow(clippy::too_many_arguments)]
    fn merge_paths(
        &mut self,
        left_env: HashMap<String, ValueId>,
        right_env: HashMap<String, ValueId>,
        left_tail: Pending,
        right_tail: Pending,
        left_dead: bool,
        right_dead: bool,
        merge: Label,
        one_path: &str,
        span: Span,
    ) -> Result<Vec<String>, Outside> {
        let loc = self.lines.loc(span.start);
        let mut names: Vec<String> = left_env.keys().chain(right_env.keys()).cloned().collect();
        names.sort();
        names.dedup();
        let mut params = Vec::new();
        let mut left_args = Vec::new();
        let mut right_args = Vec::new();
        let mut merged = Vec::new();
        // The sides boxed for a declared union (AZ-0208): the side, the index
        // of its argument, its value and the union.
        let mut boxed_sides: Vec<(bool, (usize, ValueId), Type)> = Vec::new();
        for name in names {
            // A path holds no entry for a module-level binding annotated `T?`
            // where no test narrowed it. When the other path is dead, or is
            // live and holds a narrowing of the name, nothing merges: the
            // name is read anew after the join, as its declared union — never
            // `dynamic`, never refused as a local of one path. A narrowing of
            // the one live path is kept when the other is dead, and a store
            // of a live path is kept always, as the arms below decide
            // ([`nullable::read_anew`]).
            let binding = nullable::declared_binding(self, &name);
            let (left_entry, right_entry) =
                match (left_env.get(&name), right_env.get(&name), binding.as_ref()) {
                    (Some(left_value), None, Some(_))
                        if left_dead || nullable::read_anew(self, left_value, right_dead) =>
                    {
                        continue;
                    }
                    (None, Some(right_value), Some(_))
                        if right_dead || nullable::read_anew(self, right_value, left_dead) =>
                    {
                        continue;
                    }
                    (left_entry, right_entry, _) => (left_entry.cloned(), right_entry.cloned()),
                };
            match (&left_entry, &right_entry) {
                // A local assigned the same value in both arms keeps that value
                // after the merge (VERIFY-49, F6): the value is defined before
                // the `if`, no block parameter is needed, and the name is bound
                // at the join as the names the edges carry are.
                (Some(left_value), Some(right_value)) if left_value == right_value => {
                    merged.push((name.clone(), left_value.clone()));
                }
                // A dead path binds nothing at the join (AZ-0218, the decision
                // (576)): when one path returned, raised or left the loop, the
                // name keeps the binding of the live path, as a test narrowed
                // it in the arm — no union and no second `unbox`. A local of
                // the explicit domain keeps its merge (the ownership facts).
                (Some(_), Some(right_value)) if left_dead && !self.is_explicit_local(&name) => {
                    merged.push((name.clone(), right_value.clone()));
                }
                (Some(left_value), Some(_)) if right_dead && !self.is_explicit_local(&name) => {
                    merged.push((name.clone(), left_value.clone()));
                }
                (Some(left_value), Some(right_value)) => {
                    let value = self.fresh_value(&format!("{name}."));
                    // The parameter has the type of the two values when
                    // they agree, and `dynamic` otherwise.
                    let left_ty = self.type_of(left_value);
                    let right_ty = self.type_of(right_value);
                    // An owner or a reference of the explicit domain merges
                    // with a value of its own type only: it never becomes a
                    // box (V12).
                    if self.explicit
                        && left_ty != right_ty
                        && (left_ty.is_explicit() || right_ty.is_explicit())
                    {
                        return Err(Outside::new(
                            &format!(
                                "the local `{name}`, which holds {} in one arm of the `if` and {} in the other",
                                describe_type(&left_ty),
                                describe_type(&right_ty)
                            ),
                            span,
                        ));
                    }
                    // A declared nullable name merges two of its values — two
                    // of its members, or a member and the union itself — into
                    // its declared union (AZ-0208): the side that is not a box
                    // is boxed on its edge, in its own tail.
                    let declared =
                        nullable::join_type(&left_ty, &right_ty, self.declared.get(&name));
                    let ty = declared.clone().unwrap_or(if left_ty == right_ty {
                        left_ty.clone()
                    } else {
                        Type::Dynamic
                    });
                    let mut box_left = None;
                    let mut box_right = None;
                    // The null is its box already: it crosses as it is.
                    if declared.is_some() {
                        if !self.is_box(left_value) && self.type_of(left_value) != Type::None {
                            box_left = Some((left_args.len(), left_value.clone()));
                        }
                        if !self.is_box(right_value) && self.type_of(right_value) != Type::None {
                            box_right = Some((right_args.len(), right_value.clone()));
                        }
                    }
                    boxed_sides.extend(box_left.map(|side| (true, side, ty.clone())));
                    boxed_sides.extend(box_right.map(|side| (false, side, ty.clone())));
                    params.push(Param {
                        name: value.clone(),
                        ty: ty.clone(),
                    });
                    self.types.insert(value.clone(), ty);
                    // A built string that crosses the edge (AZ-0140): the
                    // parameter is a string when a path passes one; the
                    // verifier decides whether every edge into the block
                    // passes a string box. A box read from a module-level
                    // slot alone keeps the parameter unproved (the decision
                    // (556)).
                    if self.is_proven_string(left_value) || self.is_proven_string(right_value) {
                        self.built_strings.insert(value.clone());
                    } else if self.is_string(left_value) || self.is_string(right_value) {
                        self.loaded_strings.insert(value.clone());
                    }
                    // The two values the edges pass: proved a string box on
                    // every path when both are (AZ-0200).
                    self.note_string_join(value.clone(), left_value.clone(), right_value.clone());
                    left_args.push(left_value.clone());
                    right_args.push(right_value.clone());
                    // A2: a binding of an owner local is known to the lowering
                    // by the values bound to the local, the merged one included.
                    if let Some(index) = self.owner_index(&name) {
                        self.owners[index].values.push(value.clone());
                    }
                    merged.push((name, value));
                }
                // A2: an owner local bound in one arm only is neither refused
                // nor merged. The frame slot of the owner keeps what the arm
                // stored into it, and the releases the analysis placed under a
                // drop flag read that slot; the local has no value of the IR
                // after the join, so a use of it is refused where it is read.
                (Some(_), None) | (None, Some(_)) if self.explicit && self.is_owner(&name) => {}
                // A path that returns is dead (AZ-0140; F1 of VERIFY-58): no
                // edge of it reaches the merge, so the name the live path
                // defines alone merges as the live path bound it — unless it is
                // a local of the explicit domain (an owner or a reference):
                // that local is never merged (the arm above), and a reference
                // defined by the live path alone is refused like any local of
                // one path, since the replay declares it in that path only.
                (None, Some(right_value)) if left_dead && !self.is_explicit_local(&name) => {
                    merged.push((name.clone(), right_value.clone()))
                }
                (Some(left_value), None) if right_dead && !self.is_explicit_local(&name) => {
                    merged.push((name.clone(), left_value.clone()))
                }
                _ => {
                    return Err(Outside::new(
                        &format!("the local `{name}`, {one_path}"),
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
        let mut left_tail = left_tail;
        let mut right_tail = right_tail;
        // A scalar side of a declared union crosses as its box, in the tail
        // of its path when an edge leaves it (AZ-0208).
        for (is_left, (index, value), ty) in boxed_sides {
            let closes = if is_left {
                !left_dead || !left_tail.instrs.is_empty()
            } else {
                !right_dead || !right_tail.instrs.is_empty()
            };
            if !closes {
                continue;
            }
            let (boxed, instruction) = self.box_of(&value, ty, span);
            if is_left {
                left_tail.instrs.push(instruction);
                left_args[index] = boxed;
            } else {
                right_tail.instrs.push(instruction);
                right_args[index] = boxed;
            }
        }
        // The native entry: when both paths are dead, no edge reaches the
        // merge; the paths are left as they ended, and the function does not
        // end without a `return`.
        let all_dead = left_dead && right_dead && self.executable();
        if !all_dead {
            // A path that returns leaves a tail no edge reaches and that
            // holds nothing: the block `terminate` opened after its `ret`, or
            // the merge of a nested construct whose every path returns. It is
            // left out, as `finish` leaves the last block of a function out
            // (VERIFY-63, R1); a tail that holds instructions is closed.
            if !left_dead || !left_tail.instrs.is_empty() {
                self.close(left_tail, jump(left_args));
            }
            if !right_dead || !right_tail.instrs.is_empty() {
                self.close(right_tail, jump(right_args));
            }
        }
        self.start(merge);
        self.current.params = params;
        // The names the facts write at the join: the copied locals alone; an
        // owner or a reference keeps what its paths did (AZ-0145).
        let merged_names: Vec<String> = merged
            .iter()
            .map(|(name, _)| name.clone())
            .filter(|name| !(self.explicit && self.is_explicit_local(name)))
            .collect();
        for (name, value) in merged {
            self.env.insert(name, value);
        }
        if all_dead {
            self.dead = true;
        }
        Ok(merged_names)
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
        let header_at = self.point();
        let cond = self.condition(condition, script)?;
        self.header(condition, header_at);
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
        // A string in an arm (AZ-0140, slice (c)): a built string and a `str`
        // merge into a `dynamic` parameter, as the merge of an `if` does. Each
        // arm crosses the edge as it is: a built string is a box already, and
        // a `str` takes its static box where the lowering passes it (ABI
        // 3.3). The verifier decides whether every edge passes a string box.
        let string = self.is_string(&then_value) || self.is_string(&else_value);
        let proven = self.is_proven_string(&then_value) || self.is_proven_string(&else_value);
        let then_ty = self.type_of(&then_value);
        let else_ty = self.type_of(&else_value);
        // An owner or a reference of the explicit domain merges with a value
        // of its own type only: it never becomes a box (V12), as the merge of
        // an `if` does (AZ-0140; F2 of VERIFY-58).
        if self.explicit && then_ty != else_ty && (then_ty.is_explicit() || else_ty.is_explicit()) {
            return Err(Outside::new(
                &format!(
                    "a conditional expression whose arms have no common type: one arm is {} and \
                     the other {}; a value of the explicit memory domain merges with a value of its \
                     own type only and never becomes a box",
                    describe_type(&then_ty),
                    describe_type(&else_ty)
                ),
                span,
            ));
        }
        let ty = if same {
            self.type_of(&then_value)
        } else if string || unknown {
            Type::Dynamic
        } else {
            union_of(
                &[self.type_of(&then_value), self.type_of(&else_value)],
                ARMS_WITHOUT_A_COMMON_TYPE,
            )
            .map_err(|mut outside| {
                outside.span = span;
                outside
            })?
        };
        // A box is emitted into the block of its own arm, which is closed by
        // now: the then arm was taken before the else arm fixed the common
        // type. The open block is a pending one that `start(end)` drops
        // (F3 of VERIFY-51). An arm that is a box already (a `union`, the
        // merge of a nested conditional expression or of `and` / `or`; or a
        // `dynamic` that is not a string) crosses as it is, like a string:
        // boxed again, the verifier refused the program (R5; F2 of
        // VERIFY-55).
        let arm = |builder: &mut Self, block: &mut Pending, value: &ValueId, at: Span| {
            if same || builder.is_string(value) || builder.is_box(value) {
                value.clone()
            } else {
                let (boxed, instruction) = builder.box_of(value, ty.clone(), at);
                block.instrs.push(instruction);
                boxed
            }
        };
        let mut then_tail = then_tail;
        let mut else_tail = else_tail;
        let then_arg = arm(self, &mut then_tail, &then_value, then_expr.span);
        let else_arg = arm(self, &mut else_tail, &else_value, else_expr.span);
        let value = self.fresh_value("v");
        self.types.insert(value.clone(), ty.clone());
        if unknown {
            self.unknown.insert(value.clone());
        }
        // A string crosses each edge (AZ-0140): the parameter is a built
        // string the comparisons and the concatenations read; a box read from
        // a module-level slot alone keeps it unproved (the decision (556)).
        if proven {
            self.built_strings.insert(value.clone());
        } else if string {
            self.loaded_strings.insert(value.clone());
        }
        // The values the two edges pass: proved a string box on every path
        // when both are (AZ-0200).
        self.note_string_join(value.clone(), then_arg.clone(), else_arg.clone());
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
            // A string (AZ-0165): the parse of R59 at run time.
            Type::Str => {
                let boxed = self.boxed(&value, span);
                Ok(self.parse_float(boxed, span))
            }
            // A box the translation knows to hold a string: the same parse.
            Type::Dynamic if self.is_box(&value) && self.is_string(&value) => {
                Ok(self.parse_float(value, span))
            }
            ty => Err(Outside::new(
                &format!(
                    "the conversion by `{FLOAT_CONVERSION}` of {}",
                    describe_type(&ty)
                ),
                span,
            )),
        }
    }

    /// Records the error edge of a division or a modulo inside a `mem
    /// explicit` function (AZ-0145, section 3.6, rule 8; V2 of the review
    /// VERIFY-57): `/`, `//` and `%` lower to a row that tests its divisor
    /// and raises (`itrue_div`, `ifloor_div`, `imod`, `fdiv`, `ffloor_div`,
    /// `fmod`), so the ownership body holds a statement that may fail there,
    /// whose error edge carries the owners held across it to the ladder of
    /// the block of error handling. The operands were read before it: the
    /// statement reads nothing more. Only an explicit function is concerned:
    /// an ordinary one holds no owner.
    fn division_edge(&self, op: BinOp, at: Position, script: &mut Script) {
        if self.explicit && matches!(op, BinOp::Div | BinOp::FloorDiv | BinOp::Mod) {
            script.divide(at);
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
        // An operand that is a box may be unboxed below (AZ-0099, slice 4c):
        // the operands are replaced in place, since the instruction is built
        // after the block that decides.
        let (mut lhs, mut rhs) = (lhs, rhs);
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
            // value, or the result of an earlier concatenation. The two
            // operands must be string boxes the string plan proves; a box
            // read from the slot of a module-level binding is none.
            if matches!(op, BinOp::Add)
                && self.is_proven_string(&lhs)
                && self.is_proven_string(&rhs)
            {
                return self.string_concatenation(lhs, rhs, span);
            }
            // AZ-0164: `s * n` and `n * s` on a string the translation knows
            // and an `int` repeat the string through R55.
            if matches!(op, BinOp::Mul)
                && ((self.is_string(&lhs) && rty == Type::Int)
                    || (self.is_string(&rhs) && lty == Type::Int))
            {
                return self.string_repetition(&lhs, &rhs, lty == Type::Int, span);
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
            // AZ-0140: the six comparisons on two strings of which one is
            // built at run time (the `dynamic` result of a concatenation) are
            // the same rows on the two boxes, each `str` operand boxed as for
            // the concatenation; the backend lowers them through R22, the
            // comparison of two string boxes, which reads a managed string
            // through its handle. A `dynamic` operand must be a string box
            // the string plan proves: a box read from the slot of a
            // module-level binding is none.
            if let Some(row) = string_comparison(op)
                && self.is_proven_string(&lhs)
                && self.is_proven_string(&rhs)
            {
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
                return Ok(self.compute("t", Op::Binary { op: row, lhs, rhs }, span));
            }
            // AZ-0140, the contract of a built string across a function
            // boundary: a string the translation knows beside a `dynamic`
            // box it does not (the result of a call, typically) takes the
            // row on the two boxes, as two strings the translation knows do.
            // The verifier admits the `dynamic` operand only when the string
            // analysis of the module proves it a string box on every edge
            // (the result of a call of a function that returns one on every
            // exit) and refuses it otherwise by name; the lowering follows
            // the same plan for the concatenation. A box the translation
            // knows not to be a string is refused here, by its kind.
            let beside =
                |value: &ValueId, other: &ValueId| self.is_string(value) && self.is_box(other);
            if (beside(&lhs, &rhs) || beside(&rhs, &lhs))
                && (matches!(op, BinOp::Add) || string_comparison(op).is_some())
            {
                let other = if beside(&lhs, &rhs) { &rhs } else { &lhs };
                let kind = if self.lists.contains(other) {
                    Some("a list")
                } else if self.dicts.contains(other) {
                    Some("a dict")
                } else {
                    None
                };
                if let Some(kind) = kind {
                    return Err(Outside::new(
                        &format!(
                            "the operator `{}` on a string and {kind}",
                            crate::op_name(op)
                        ),
                        span,
                    ));
                }
                if matches!(op, BinOp::Add) {
                    return self.string_concatenation(lhs, rhs, span);
                }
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
                return Ok(self.compute(
                    "t",
                    Op::Binary {
                        op: string_comparison(op).expect("a comparison of strings"),
                        lhs,
                        rhs,
                    },
                    span,
                ));
            }
            // AZ-0099, slice 4c: an operand that is a box (an element read from
            // a list) beside a scalar operand is unboxed to the type of that
            // operand; the lowering checks its kind through R16 first, so an
            // element of another kind fails with the recorded type error. The
            // operands are replaced, not shadowed: the instruction is built
            // after this block.
            let scalar = |ty: &Type| matches!(ty, Type::Int | Type::Float | Type::Bool);
            // AZ-0099, slice 4d: two boxed operands (two values read from a
            // dict, `d["a"] + d["b"]`) unbox to `int` for an arithmetic
            // operator; the lowering checks each kind through R16, so a value
            // of another kind fails with the recorded type error. The
            // equality and the inequality of two boxed values are the
            // comparison of two boxes below (slice 4e).
            let arithmetic = matches!(
                op,
                BinOp::Add | BinOp::Sub | BinOp::Mul | BinOp::FloorDiv | BinOp::Mod
            );
            // A value of a nullable type that no test narrowed is refused by
            // name (AZ-0208), before the operands are readied.
            for operand in [&lhs, &rhs] {
                if let Some(outside) = nullable::refusal(self, operand, span) {
                    return Err(outside);
                }
            }
            // `==` and `!=` on the null are the comparison of two boxes
            // (AZ-0212): the null is its box, a scalar beside it takes its
            // box, and R35 answers at run time: the recorded type error on
            // a null operand.
            if matches!(op, BinOp::Eq | BinOp::Ne) && (lty == Type::None || rty == Type::None) {
                if lty == Type::None {
                    lhs = self.boxed(&lhs, span);
                }
                if rty == Type::None {
                    rhs = self.boxed(&rhs, span);
                }
                if !self.is_box(&lhs) {
                    lhs = self.boxed(&lhs, span);
                }
                if !self.is_box(&rhs) {
                    rhs = self.boxed(&rhs, span);
                }
            }
            // Any other operator on the null value is refused by name
            // (AZ-0170): the arithmetic and the comparisons have no
            // operation for it, and the run time would refuse the box.
            if !matches!(op, BinOp::Eq | BinOp::Ne)
                && (matches!(lty, Type::None) || matches!(rty, Type::None))
            {
                return Err(Outside::new(
                    &format!(
                        "the operator `{}` on {}",
                        crate::op_name(op),
                        describe_type(&Type::None)
                    ),
                    span,
                ));
            }
            // AZ-0099, slice 4e: `==` and `!=` on two boxes are `dyn.binop`
            // with the code `AZOP_EQ` or `AZOP_NE`, which the backend lowers
            // through R35: the equality of two lists is element-wise, of two
            // dicts entry by entry, of two values that carry no handle their
            // values as the compiled `==` compares them (`1` is `1.0`). A box
            // beside a scalar keeps the unboxing below.
            if matches!(op, BinOp::Eq | BinOp::Ne) && self.is_box(&lhs) && self.is_box(&rhs) {
                let code = if op == BinOp::Eq {
                    OperatorCode::Eq
                } else {
                    OperatorCode::Ne
                };
                return Ok(self.compute_typed(
                    "t",
                    Op::DynBinop { op: code, lhs, rhs },
                    Type::Bool,
                    span,
                ));
            }
            // A function value is no operand of an operator: refused by name
            // before any unboxing (the decision on F2 of the review of
            // TYPES-23), not by the verifier of the Typed IR once the operand
            // is unboxed to `int`. Two function values compare above.
            for operand in [&lhs, &rhs] {
                if self.type_of(operand) == Type::Function {
                    return Err(Outside::new(
                        &format!(
                            "the operator `{}` on {}",
                            crate::op_name(op),
                            describe_type(&Type::Function)
                        ),
                        span,
                    ));
                }
            }
            if arithmetic && self.is_box(&lhs) && self.is_box(&rhs) {
                lhs = self.compute_typed(
                    "t",
                    Op::Unbox {
                        operand: lhs.clone(),
                    },
                    Type::Int,
                    span,
                );
            }
            if self.is_box(&lhs) && scalar(&rty) {
                lhs = self.compute_typed(
                    "t",
                    Op::Unbox {
                        operand: lhs.clone(),
                    },
                    rty.clone(),
                    span,
                );
            }
            if self.is_box(&rhs) && scalar(&self.type_of(&lhs)) {
                rhs = self.compute_typed(
                    "t",
                    Op::Unbox {
                        operand: rhs.clone(),
                    },
                    self.type_of(&lhs),
                    span,
                );
            }
            let lty = self.type_of(&lhs);
            let rty = self.type_of(&rhs);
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
            // `==` and `!=` on two `bool`s build the rows `beq` and `bne`, as
            // `not` builds `beq` on the truthiness of a value (AZ-0209, the
            // decision (566)(3)): the language compares two `bool`s. A `bool`
            // beside a value of another kind stays refused by name below, a
            // static error of the contract.
            if matches!(op_ast, BinOp::Eq | BinOp::Ne)
                && self.type_of(&lhs) == Type::Bool
                && self.type_of(&rhs) == Type::Bool
            {
                let op = if op_ast == BinOp::Eq {
                    BinaryOp::BEq
                } else {
                    BinaryOp::BNe
                };
                return Ok(self.compute("t", Op::Binary { op, lhs, rhs }, span));
            }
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
    /// Whether `value` is a list the translation knows: a list literal.
    fn is_list(&self, value: &ValueId) -> bool {
        self.lists.contains(value)
    }

    /// A list construct inside a `mem explicit` function is refused under the
    /// name of its `form` (the literal, the index, the store, the append):
    /// the domain holds owners and references alone in this slice, and the
    /// ownership analysis reads no list. The refusal carries E-MEM-MANAGED,
    /// as that of the concatenation: a list is a managed object, and the
    /// call path of an explicit function does no work of the collector
    /// (AZ-0145, the decision (226) of the Director).
    fn list_domain(&self, form: &str, span: Span) -> Result<(), Outside> {
        if self.explicit {
            return Err(Outside::new(&managed_refusal(form, "list"), span));
        }
        Ok(())
    }

    /// `a is b` and `a is not b`: `dyn.binop` with the code `AZOP_IS` or
    /// `AZOP_ISNOT` on the two boxes (AZ-0099, slice 4e), which the backend
    /// lowers through R34, the identity of two boxes: two handles name the
    /// same object when their slots hold the same reference at the call, and
    /// two values that carry no handle are the same when their words are.
    /// Each operand is a box: a scalar is boxed and the null value is its
    /// box. Inside a `mem explicit` function the form is refused by name, as
    /// a list construct is: the lowering calls a service of the runtime.
    fn identity(
        &mut self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        if self.explicit {
            return Err(Outside::new(
                &managed_refusal("`is` on two boxes", "value of the managed heap"),
                span,
            ));
        }
        let lhs = self.element_box(left, script)?;
        let rhs = self.element_box(right, script)?;
        let code = if op == BinOp::Is {
            OperatorCode::Is
        } else {
            OperatorCode::IsNot
        };
        Ok(self.compute_typed("t", Op::DynBinop { op: code, lhs, rhs }, Type::Bool, span))
    }

    /// `x is null` and `x is not null`, the literal at one side (AZ-0170,
    /// the decision (564)): a `kind.test` on the kind `AZVK_NONE` of the box
    /// of the other operand, negated by `is not`. Any other `is` keeps R34
    /// ([`Self::identity`]). Inside a `mem explicit` function the form is
    /// refused by name, as `is` on two boxes is.
    fn null_test(
        &mut self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        if self.explicit {
            return Err(Outside::new(
                &managed_refusal("`is null`", "value of the managed heap"),
                span,
            ));
        }
        let other = if matches!(right.node, ExprKind::None) {
            left
        } else {
            right
        };
        let operand = self.element_box(other, script)?;
        let test = self.compute_typed(
            "t",
            Op::KindTest {
                operand,
                kind: azro_ir::Kind::None,
            },
            Type::Bool,
            span,
        );
        if op == BinOp::Is {
            return Ok(test);
        }
        // The negation of a bool is a comparison with `false`, as `not x` is.
        let no = self.compute("k", Op::ConstBool(false), span);
        Ok(self.compute(
            "t",
            Op::Binary {
                op: BinaryOp::BEq,
                lhs: test,
                rhs: no,
            },
            span,
        ))
    }

    /// `a ?? b` (AZ-0170, the decision (564)): a null test and never a
    /// truthiness. A left operand whose type is known and is neither the null
    /// value nor a box is the result, without a test. Otherwise `kind.test`
    /// on the box of the left value branches: the right operand is evaluated
    /// on the path of the null alone, and the two paths give their boxes to
    /// the block of the end, as a logical operator does ([`Self::logical`]).
    fn null_coalesce(
        &mut self,
        left: &Expr,
        right: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        if self.explicit {
            return Err(Outside::new(
                &managed_refusal("`??` on a box", "value of the managed heap"),
                span,
            ));
        }
        let value = self.expr(left, script)?;
        let lhs_unknown = self.unknown.contains(&value);
        // The null is certain on the path (AZ-0208): a left operand of type
        // `none` is the null value, and `??` is its right operand, typed as
        // that operand is.
        if !lhs_unknown && self.type_of(&value) == Type::None {
            return self.expr(right, script);
        }
        // A left operand of a nullable type `T?` narrows on the path that is
        // not the null: an `unbox` to `T` (AZ-0208).
        let narrowed = if lhs_unknown {
            None
        } else {
            nullable::member_of(&self.type_of(&value))
        };
        let null_or_box = matches!(
            self.type_of(&value),
            Type::None | Type::Dynamic | Type::Union(_)
        );
        if !lhs_unknown && !null_or_box {
            return Ok(value);
        }
        let lhs = if self.is_box(&value) {
            value
        } else {
            self.boxed(&value, left.span)
        };
        let test = self.compute_typed(
            "t",
            Op::KindTest {
                operand: lhs.clone(),
                kind: azro_ir::Kind::None,
            },
            Type::Bool,
            span,
        );
        let at = self.lines.position(span.start);
        let loc = self.lines.loc(span.start);
        let cond_local = self.fresh_name(".coalesce");
        script.local(&cond_local, at);
        let right_label = self.fresh_label();
        let short_label = self.fresh_label();
        let end = self.fresh_label();
        self.terminate(Terminator::Br {
            cond: test,
            then_edge: Edge {
                target: right_label.clone(),
                args: Vec::new(),
            },
            else_edge: Edge {
                target: short_label.clone(),
                args: Vec::new(),
            },
            loc,
        });
        let before = self.env.clone();
        let mark = script.mark();
        self.start(right_label);
        let rhs = self.expr(right, script)?;
        let rhs_unknown = self.unknown.contains(&rhs);
        // The right operand stays a scalar when it is `T`: the end block
        // takes an `int`, with the `unbox` of the other path.
        let typed = narrowed.is_some() && !rhs_unknown && Some(self.type_of(&rhs)) == narrowed;
        let rhs = if self.is_box(&rhs) || typed {
            rhs
        } else {
            self.boxed(&rhs, right.span)
        };
        let after_right = self.fresh_label();
        let right_tail = self.take(after_right);
        let right_events = script.cut(mark);
        self.start(short_label);
        // The path that is not the null gives the member `T` (AZ-0208).
        let unboxed = narrowed.clone().map(|member| {
            self.compute_typed(
                "unbox.",
                Op::Unbox {
                    operand: lhs.clone(),
                },
                member,
                span,
            )
        });
        let after_short = self.fresh_label();
        let short_tail = self.take(after_short);
        let short_events = script.cut(mark);
        let merged = self.fresh_value("v");
        let ty = if typed {
            self.type_of(&rhs)
        } else {
            Type::Dynamic
        };
        self.types.insert(merged.clone(), ty.clone());
        if lhs_unknown || rhs_unknown {
            self.unknown.insert(merged.clone());
        }
        let jump = |args| Terminator::Jump {
            target: end.clone(),
            args,
            loc,
        };
        self.close(right_tail, jump(vec![rhs]));
        self.close(short_tail, jump(vec![unboxed.unwrap_or(lhs)]));
        self.start(end);
        self.current.params = vec![Param {
            name: merged.clone(),
            ty,
        }];
        self.env = before;
        script.branch(&cond_local, right_events, short_events, Vec::new(), at);
        Ok(merged)
    }

    /// The box of an element of a list: the null value is its box, a box is
    /// taken as it is, and a scalar is boxed (a `str` as `AZVK_STR_STATIC`).
    fn element_box(&mut self, expr: &Expr, script: &mut Script) -> Result<ValueId, Outside> {
        let value = self.element(expr, script)?;
        if self.is_box(&value) {
            return Ok(value);
        }
        Ok(self.boxed(&value, expr.span))
    }

    /// The box of a key of a dict: the null value is no key of a dict
    /// (AZ-0170, the decision (564)), refused by name until the hash of its
    /// kind is decided; anything else is the box of the element.
    fn dict_key(&mut self, key: &Expr, script: &mut Script) -> Result<ValueId, Outside> {
        let value = self.element(key, script)?;
        if self.type_of(&value) == Type::None {
            return Err(Outside::new("a null value as a key of a dict", key.span));
        }
        if self.is_box(&value) {
            return Ok(value);
        }
        Ok(self.boxed(&value, key.span))
    }

    /// The value of an element of a list before its box: the null value as
    /// the constant, anything else as the expression gives it (a scalar or a
    /// box). [`Self::list_literal`] and [`Self::list_append`] keep it, so
    /// that `list.sum` knows the elements (AZ-0121, slice 2).
    fn element(&mut self, expr: &Expr, script: &mut Script) -> Result<ValueId, Outside> {
        match &expr.node {
            ExprKind::None => Ok(self.compute("k", Op::ConstNone, expr.span)),
            _ => self.expr(expr, script),
        }
    }

    /// The list an index or an append names: a value the translation knows
    /// to be a list, or a box of another kind, which the service refuses at
    /// run time. A `str` value and a scalar are refused by name: an index of
    /// a `str` builds a string at run time (outside the subset), and the
    /// interpreter raises a type error for a scalar.
    fn list_operand(&mut self, object: &Expr, script: &mut Script) -> Result<ValueId, Outside> {
        let list = self.expr(object, script)?;
        self.list_value(&list, object.span)
    }

    /// The checks of [`Self::list_operand`] on a value already read: the
    /// object of an index or of a store is evaluated once.
    fn list_value(&self, list: &ValueId, span: Span) -> Result<ValueId, Outside> {
        if self.is_list(list) {
            return Ok(list.clone());
        }
        if self.is_string(list) || self.type_of(list) == Type::Str {
            return Err(Outside::new(
                "an index of a `str` value, which builds a string at run time",
                span,
            ));
        }
        if !self.is_box(list) {
            return Err(Outside::new(
                &format!("an index of {}", describe_type(&self.type_of(list))),
                span,
            ));
        }
        Ok(list.clone())
    }

    /// A call of the built-in `range` (AZ-0066): `range(n)` is the list of
    /// `0` to `n - 1`, `range(a, b)` stops before `b`, and `range(a, b, step)`
    /// walks by a non-zero constant step, downward when it is negative.
    /// Another number of arguments and a step that is not a non-zero integer
    /// literal are refused by name: no recording decides them.
    fn range_call(
        &mut self,
        args: &[Expr],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let (start, end, step) = match args {
            [end] => (None, end, 1),
            [start, end] => (Some(start), end, 1),
            [start, end, step] => match int_literal(step) {
                Some(0) => {
                    return Err(Outside::new(
                        "a call of `range` with a step of zero",
                        step.span,
                    ));
                }
                Some(step) => (Some(start), end, step),
                None => {
                    return Err(Outside::new(
                        "a call of `range` whose step is not an integer literal: the native path \
                         decides the walk from a constant step",
                        step.span,
                    ));
                }
            },
            _ => {
                return Err(Outside::new(
                    &format!(
                        "a call of `range` with {} arguments, where the built-in takes one, two \
                         or three",
                        args.len()
                    ),
                    span,
                ));
            }
        };
        let first = match start {
            Some(start) => self.expr(start, script)?,
            None => self.compute("k", Op::ConstInt(0), span),
        };
        let last = self.expr(end, script)?;
        self.walk(first, last, step, false, span)
    }

    /// The list of a range, built at run time (AZ-0066): `list.new` of no
    /// element, then a walk from `start` that appends each integer while it
    /// has not passed `end`, which is included when `inclusive`. Each
    /// operand is read as an `int` first, the left one first: as it is, as
    /// 0 or 1 for a `bool`, and as a box unboxed through R16 for anything
    /// else, which raises the recorded type error. The walk ends when its
    /// increment wraps, so the last integer of the type is reached without
    /// forming the one after it.
    fn walk(
        &mut self,
        start: ValueId,
        end: ValueId,
        step: i64,
        inclusive: bool,
        span: Span,
    ) -> Result<ValueId, Outside> {
        self.list_domain("a range", span)?;
        let start = self.int_operand(start, span)?;
        let end = self.int_operand(end, span)?;
        let list = self.compute_typed(
            "t",
            Op::ListNew {
                elements: Vec::new(),
            },
            Type::Dynamic,
            span,
        );
        self.lists.insert(list.clone());
        let ascending = step > 0;
        let compare = match (ascending, inclusive) {
            (true, true) => BinaryOp::ILe,
            (true, false) => BinaryOp::ILt,
            (false, true) => BinaryOp::IGe,
            (false, false) => BinaryOp::IGt,
        };
        // A step of one cannot wrap unless the end is included.
        let guarded = inclusive || (step != 1 && step != -1);
        let loc = self.lines.loc(span.start);
        let head = self.fresh_label();
        let body = self.fresh_label();
        let last = self.fresh_label();
        let step_value = self.compute("k", Op::ConstInt(step), span);
        self.terminate(Terminator::Jump {
            target: head.clone(),
            args: vec![start],
            loc,
        });
        self.start(head.clone());
        let counter = self.fresh_value("i");
        self.types.insert(counter.clone(), Type::Int);
        self.current.params = vec![Param {
            name: counter.clone(),
            ty: Type::Int,
        }];
        let inside = self.compute_typed(
            "t",
            Op::Binary {
                op: compare,
                lhs: counter.clone(),
                rhs: end,
            },
            Type::Bool,
            span,
        );
        self.terminate(Terminator::Br {
            cond: inside,
            then_edge: Edge {
                target: body.clone(),
                args: Vec::new(),
            },
            else_edge: Edge {
                target: last.clone(),
                args: Vec::new(),
            },
            loc,
        });
        self.start(body);
        let element = self.boxed(&counter, span);
        self.emit(
            None,
            None,
            Op::ListAppend {
                list: list.clone(),
                value: element,
            },
            span,
        );
        let next = self.compute_typed(
            "t",
            Op::Binary {
                op: BinaryOp::IAdd,
                lhs: counter.clone(),
                rhs: step_value,
            },
            Type::Int,
            span,
        );
        let back = Edge {
            target: head.clone(),
            args: vec![next.clone()],
        };
        let out = Edge {
            target: last.clone(),
            args: Vec::new(),
        };
        if guarded {
            let wrapped = self.compute_typed(
                "t",
                Op::Binary {
                    op: if ascending {
                        BinaryOp::ILt
                    } else {
                        BinaryOp::IGt
                    },
                    lhs: next,
                    rhs: counter,
                },
                Type::Bool,
                span,
            );
            self.terminate(Terminator::Br {
                cond: wrapped,
                then_edge: out,
                else_edge: back,
                loc,
            });
        } else {
            self.terminate(Terminator::Jump {
                target: head,
                args: vec![next],
                loc,
            });
        }
        self.start(last);
        Ok(list)
    }

    /// An operand of a range as an `int`: as it is, 0 or 1 for a `bool`, and
    /// any other value as a box unboxed through R16, which raises the
    /// recorded `type error: expected int, got <kind>`.
    fn int_operand(&mut self, value: ValueId, span: Span) -> Result<ValueId, Outside> {
        // A value of a nullable type that no test narrowed (AZ-0208).
        if let Some(outside) = nullable::refusal(self, &value, span) {
            return Err(outside);
        }
        match self.type_of(&value) {
            Type::Int => Ok(value),
            Type::Bool => Ok(self.int_of_bool(value, span)),
            Type::Dynamic if self.unknown.contains(&value) => Ok(value),
            // No recording decides a `str`, the null value or a function as
            // an operand: refused by name, as the rule of the subset asks.
            Type::Str | Type::None | Type::Function => Err(Outside::new(
                &format!(
                    "a range whose operand is {}, where an operand is an `int`",
                    describe_type(&self.type_of(&value))
                ),
                span,
            )),
            _ => {
                let boxed = if self.is_box(&value) {
                    value
                } else {
                    self.boxed(&value, span)
                };
                let int = self.fresh_value("t");
                self.types.insert(int.clone(), Type::Int);
                self.emit(
                    Some(int.clone()),
                    Some(Type::Int),
                    Op::Unbox { operand: boxed },
                    span,
                );
                Ok(int)
            }
        }
    }

    /// The `int` of a `bool`: 1 or 0, chosen by a branch into the block that
    /// receives it (the lowering has no `b2i`).
    fn int_of_bool(&mut self, value: ValueId, span: Span) -> ValueId {
        let loc = self.lines.loc(span.start);
        let yes = self.fresh_label();
        let no = self.fresh_label();
        let end = self.fresh_label();
        let int = self.fresh_value("t");
        self.types.insert(int.clone(), Type::Int);
        self.terminate(Terminator::Br {
            cond: value,
            then_edge: Edge {
                target: yes.clone(),
                args: Vec::new(),
            },
            else_edge: Edge {
                target: no.clone(),
                args: Vec::new(),
            },
            loc,
        });
        self.start(yes);
        let one = self.compute("k", Op::ConstInt(1), span);
        self.terminate(Terminator::Jump {
            target: end.clone(),
            args: vec![one],
            loc,
        });
        self.start(no);
        let zero = self.compute("k", Op::ConstInt(0), span);
        self.terminate(Terminator::Jump {
            target: end.clone(),
            args: vec![zero],
            loc,
        });
        self.start(end);
        self.current.params = vec![Param {
            name: int.clone(),
            ty: Type::Int,
        }];
        int
    }

    /// The `int` chosen by a `bool`: `then_value` when `condition` holds and
    /// `else_value` otherwise, through a branch into the block that receives
    /// the chosen value (the lowering has no `select`). The two values are
    /// computed before the branch: neither raises.
    fn choose_int(
        &mut self,
        condition: ValueId,
        then_value: ValueId,
        else_value: ValueId,
        span: Span,
    ) -> ValueId {
        let loc = self.lines.loc(span.start);
        let yes = self.fresh_label();
        let no = self.fresh_label();
        let end = self.fresh_label();
        let chosen = self.fresh_value("t");
        self.types.insert(chosen.clone(), Type::Int);
        self.terminate(Terminator::Br {
            cond: condition,
            then_edge: Edge {
                target: yes.clone(),
                args: Vec::new(),
            },
            else_edge: Edge {
                target: no.clone(),
                args: Vec::new(),
            },
            loc,
        });
        self.start(yes);
        self.terminate(Terminator::Jump {
            target: end.clone(),
            args: vec![then_value],
            loc,
        });
        self.start(no);
        self.terminate(Terminator::Jump {
            target: end.clone(),
            args: vec![else_value],
            loc,
        });
        self.start(end);
        self.current.params = vec![Param {
            name: chosen.clone(),
            ty: Type::Int,
        }];
        chosen
    }

    /// `xs[a:b]` and `xs[a:b:step]` on a list the translation knows
    /// (AZ-0066): a NEW list, never a view, that [`Self::slice_walk`] builds
    /// at run time. The operand, then each written bound, is evaluated once,
    /// in source order. The operand is a value the translation knows to be a
    /// list: on anything else the slice is refused by name, since no service
    /// of the runtime answers the slicing error of another kind of value. The
    /// step is a non-zero integer literal, as the step of `range(a, b, step)`
    /// is: its sign decides the walk. A step of zero raises at run time, after
    /// the bounds were read (`slice_step`, the decision (500)).
    /// The slice of a list on an operand already evaluated once, as the index
    /// of a string the translation knows and a list are told apart after one
    /// evaluation of the object (AZ-0164): the bounds are read before the
    /// step is decided and a step of zero raises at run time (`slice_step`,
    /// the decision (500)).
    #[allow(clippy::too_many_arguments)]
    fn list_slice_value(
        &mut self,
        object: &Expr,
        list: ValueId,
        start: Option<&Expr>,
        end: Option<&Expr>,
        step: Option<&Expr>,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        self.list_domain("a slice of a list", span)?;
        if !self.is_list(&list) {
            let construct = if self.is_dict(&list) {
                "a slice of a dict".to_owned()
            } else if self.is_string(&list) || self.type_of(&list) == Type::Str {
                "a slice of a `str` value, which builds a string at run time".to_owned()
            } else if self.is_box(&list) {
                "a slice of a value the translation does not know to be a list".to_owned()
            } else {
                format!("a slice of {}", describe_type(&self.type_of(&list)))
            };
            return Err(Outside::new(&construct, object.span));
        }
        // The bounds are read before the step is decided: a step of zero
        // raises after they were evaluated (the decision (500)).
        let start = match start {
            Some(bound) => Some(self.slice_bound(bound, script)?),
            None => None,
        };
        let end = match end {
            Some(bound) => Some(self.slice_bound(bound, script)?),
            None => None,
        };
        let step = self.slice_step(step)?;
        if self.dead {
            // The path ended with the raise: the block that follows is dead
            // code, and its value is a placeholder nothing reads.
            return Ok(self.compute("k", Op::ConstNone, span));
        }
        Ok(self.slice_walk(&list, start, end, step, span))
    }

    /// A written bound of a slice as an `int`: the rule of an operand of a
    /// range ([`Self::int_operand`]), an `int` as it is, 0 or 1 for a `bool`
    /// and any other value unboxed through R16, which raises the recorded
    /// `type error: expected int, got <kind>`. A `str`, the null value and a
    /// function are refused by name, as the rule of the subset asks.
    fn slice_bound(&mut self, bound: &Expr, script: &mut Script) -> Result<ValueId, Outside> {
        let value = self.expr(bound, script)?;
        let ty = self.type_of(&value);
        // A value of a nullable type that no test narrowed (AZ-0208).
        if let Some(outside) = nullable::refusal(self, &value, bound.span) {
            return Err(outside);
        }
        if matches!(ty, Type::Str | Type::None | Type::Function) {
            return Err(Outside::new(
                &format!(
                    "a slice whose bound is {}, where a bound is an `int`",
                    describe_type(&ty)
                ),
                bound.span,
            ));
        }
        self.int_operand(value, bound.span)
    }

    /// The walk of a slice of the list `list` (AZ-0066), from the written
    /// bounds (already `int` values, `None` when omitted) and a non-zero
    /// constant `step`. The bounds are settled on the length `n` of the list,
    /// read once through R24, as the language computes them (`slice_bounds`):
    /// a negative bound counts from the end, then is clamped to `0..=n` for a
    /// positive step and to `-1..=n-1` for a negative one; an omitted start
    /// is 0 or `n - 1`, an omitted end is `n` or `-1`. No bound raises. The
    /// result is one `list.new` of no element; the body reads `list[i]`
    /// through R25 and appends the box through R27, then steps. An index the
    /// body reads is in `0..n`, so R25 raises nothing there. A step of more
    /// than one ends the walk when its increment wraps, so a wrapped index is
    /// never compared nor read.
    fn slice_walk(
        &mut self,
        list: &ValueId,
        start: Option<ValueId>,
        end: Option<ValueId>,
        step: i64,
        span: Span,
    ) -> ValueId {
        let n = self.compute_typed("t", Op::ListLen { list: list.clone() }, Type::Int, span);
        let (first, stop) = self.slice_settled(n, start, end, step, span);
        let ascending = step > 0;
        let result = self.compute_typed(
            "t",
            Op::ListNew {
                elements: Vec::new(),
            },
            Type::Dynamic,
            span,
        );
        self.lists.insert(result.clone());
        let loc = self.lines.loc(span.start);
        let head = self.fresh_label();
        let body = self.fresh_label();
        let last = self.fresh_label();
        let step_value = self.compute("k", Op::ConstInt(step), span);
        self.terminate(Terminator::Jump {
            target: head.clone(),
            args: vec![first],
            loc,
        });
        self.start(head.clone());
        let index = self.fresh_value("i");
        self.types.insert(index.clone(), Type::Int);
        self.current.params = vec![Param {
            name: index.clone(),
            ty: Type::Int,
        }];
        let inside = self.compute_typed(
            "t",
            Op::Binary {
                op: if ascending {
                    BinaryOp::ILt
                } else {
                    BinaryOp::IGt
                },
                lhs: index.clone(),
                rhs: stop,
            },
            Type::Bool,
            span,
        );
        self.terminate(Terminator::Br {
            cond: inside,
            then_edge: Edge {
                target: body.clone(),
                args: Vec::new(),
            },
            else_edge: Edge {
                target: last.clone(),
                args: Vec::new(),
            },
            loc,
        });
        self.start(body);
        let element = self.compute_typed(
            "t",
            Op::ListGet {
                list: list.clone(),
                index: index.clone(),
            },
            Type::Dynamic,
            span,
        );
        self.emit(
            None,
            None,
            Op::ListAppend {
                list: result.clone(),
                value: element,
            },
            span,
        );
        let next = self.compute_typed(
            "t",
            Op::Binary {
                op: BinaryOp::IAdd,
                lhs: index.clone(),
                rhs: step_value,
            },
            Type::Int,
            span,
        );
        let out = Edge {
            target: last.clone(),
            args: Vec::new(),
        };
        let back = Edge {
            target: head.clone(),
            args: vec![next.clone()],
        };
        // An index of the body is in `0..n`, so a step of one or minus one
        // cannot wrap there.
        if step != 1 && step != -1 {
            let wrapped = self.compute_typed(
                "t",
                Op::Binary {
                    op: if ascending {
                        BinaryOp::ILt
                    } else {
                        BinaryOp::IGt
                    },
                    lhs: next,
                    rhs: index,
                },
                Type::Bool,
                span,
            );
            self.terminate(Terminator::Br {
                cond: wrapped,
                then_edge: out,
                else_edge: back,
                loc,
            });
        } else {
            self.terminate(Terminator::Jump {
                target: head,
                args: vec![next],
                loc,
            });
        }
        self.start(last);
        result
    }

    /// The inclusive first index and the exclusive stop of a slice on the
    /// length `n` of its operand, from the written bounds (already `int`
    /// values, `None` when omitted) and a non-zero constant `step`, as the
    /// language computes them (`slice_bounds`): a negative bound counts from
    /// the end, then is clamped to `0..=n` for a positive step and to
    /// `-1..=n-1` for a negative one; an omitted start is 0 or `n - 1`, an
    /// omitted end is `n` or `-1`. No bound raises. The walk of the list
    /// slice and the `str.slice` of a string share it.
    fn slice_settled(
        &mut self,
        n: ValueId,
        start: Option<ValueId>,
        end: Option<ValueId>,
        step: i64,
        span: Span,
    ) -> (ValueId, ValueId) {
        let ascending = step > 0;
        // The clamp range of a written bound: `0..=n` for a positive step,
        // `-1..=n-1` for a negative one.
        let (low, high) = if ascending {
            (0, n.clone())
        } else {
            let one = self.compute("k", Op::ConstInt(1), span);
            let last = self.compute_typed(
                "t",
                Op::Binary {
                    op: BinaryOp::ISub,
                    lhs: n.clone(),
                    rhs: one,
                },
                Type::Int,
                span,
            );
            (-1, last)
        };
        // The inclusive first index and the exclusive stop: an omitted start
        // is 0 or the last index, an omitted end is `n` or `-1`.
        let first = match start {
            Some(bound) => self.slice_clamp(bound, &n, low, high.clone(), span),
            None if ascending => self.compute("k", Op::ConstInt(0), span),
            None => high.clone(),
        };
        let stop = match end {
            Some(bound) => self.slice_clamp(bound, &n, low, high, span),
            None if ascending => n,
            None => self.compute("k", Op::ConstInt(-1), span),
        };
        (first, stop)
    }

    /// A written bound of a slice on the length `n` of its list: a negative
    /// bound counts from the end (`bound + n`, which cannot wrap since the
    /// bound is negative and `n` a length; a bound that is a non-negative
    /// constant is taken as it is), and the result is clamped to
    /// `low..=high`. Each choice is a branch into the block that receives the
    /// chosen `int`.
    fn slice_clamp(
        &mut self,
        bound: ValueId,
        n: &ValueId,
        low: i64,
        high: ValueId,
        span: Span,
    ) -> ValueId {
        let from_end = if self.constants.get(&bound).is_some_and(|value| *value >= 0) {
            bound
        } else {
            let zero = self.compute("k", Op::ConstInt(0), span);
            let negative = self.compute_typed(
                "t",
                Op::Binary {
                    op: BinaryOp::ILt,
                    lhs: bound.clone(),
                    rhs: zero,
                },
                Type::Bool,
                span,
            );
            let shifted = self.compute_typed(
                "t",
                Op::Binary {
                    op: BinaryOp::IAdd,
                    lhs: bound.clone(),
                    rhs: n.clone(),
                },
                Type::Int,
                span,
            );
            self.choose_int(negative, shifted, bound, span)
        };
        let low_value = self.compute("k", Op::ConstInt(low), span);
        let below = self.compute_typed(
            "t",
            Op::Binary {
                op: BinaryOp::ILt,
                lhs: from_end.clone(),
                rhs: low_value.clone(),
            },
            Type::Bool,
            span,
        );
        let raised = self.choose_int(below, low_value, from_end, span);
        let above = self.compute_typed(
            "t",
            Op::Binary {
                op: BinaryOp::IGt,
                lhs: raised.clone(),
                rhs: high.clone(),
            },
            Type::Bool,
            span,
        );
        self.choose_int(above, high, raised, span)
    }

    /// `[a, b, ...]`: `list.new` of the boxes of the elements; the result is
    /// a value the translation knows to be a list. The values of the
    /// elements are kept for `list.sum` (AZ-0121, slice 2).
    fn list_literal(
        &mut self,
        items: &[Expr],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        self.list_domain("a list literal", span)?;
        let mut elements = Vec::with_capacity(items.len());
        let mut values = Vec::with_capacity(items.len());
        for item in items {
            let value = self.element(item, script)?;
            values.push(value.clone());
            elements.push(if self.is_box(&value) {
                value
            } else {
                self.boxed(&value, item.span)
            });
        }
        let list = self.compute_typed("t", Op::ListNew { elements }, Type::Dynamic, span);
        self.lists.insert(list.clone());
        self.list_elements.insert(list.clone(), values);
        Ok(list)
    }

    /// `(a, b, ...)`: `tuple.new` of the boxes of the elements (AZ-0159); the
    /// result is a value the translation knows to be a tuple. The literal
    /// takes the domain of a list: inside `mem explicit` it is refused under
    /// E-MEM-MANAGED, as a list literal is.
    fn tuple_literal(
        &mut self,
        items: &[Expr],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        self.list_domain("a tuple literal", span)?;
        let mut elements = Vec::with_capacity(items.len());
        for item in items {
            elements.push(self.element_box(item, script)?);
        }
        let tuple = self.compute_typed("t", Op::TupleNew { elements }, Type::Dynamic, span);
        self.tuples.insert(tuple.clone());
        Ok(tuple)
    }

    /// Whether `object` is a tuple the translation knows: a literal, or a
    /// name bound to one (AZ-0159, the refusals by name of the design).
    fn is_tuple(&self, object: &Expr) -> bool {
        match &object.node {
            ExprKind::Tuple(_) => true,
            ExprKind::Name(name) => self
                .env
                .get(name)
                .is_some_and(|value| self.tuples.contains(value)),
            _ => false,
        }
    }

    /// `xs.append(v)`: `list.append` on a list the translation knows; the
    /// value of the call is the null value, as the interpreter gives (PRN-1).
    /// The value appended joins the elements the list is known to hold.
    fn list_append(
        &mut self,
        object: &Expr,
        value: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        self.list_domain("an append to a list", span)?;
        let list = self.expr(object, script)?;
        if !self.is_list(&list) {
            return Err(Outside::new(
                "a call of `append` on a value the translation does not know to be a list",
                object.span,
            ));
        }
        let appended = self.element(value, script)?;
        if let Some(elements) = self.list_elements.get_mut(&list) {
            elements.push(appended.clone());
        }
        let value = if self.is_box(&appended) {
            appended
        } else {
            self.boxed(&appended, value.span)
        };
        self.emit(None, None, Op::ListAppend { list, value }, span);
        Ok(self.compute("k", Op::ConstNone, span))
    }

    /// Whether `value` is a dict the translation knows: a dict literal, a
    /// parameter annotated `dict` or the result of a callee annotated
    /// `-> dict` (AZ-0099, slice 4d).
    fn is_dict(&self, value: &ValueId) -> bool {
        self.dicts.contains(value)
    }

    /// A dict construct inside a `mem explicit` function is refused under the
    /// name of its `form`, as a list construct is (`list_domain`).
    fn dict_domain(&self, form: &str, span: Span) -> Result<(), Outside> {
        if self.explicit {
            return Err(Outside::new(&managed_refusal(form, "dict"), span));
        }
        Ok(())
    }

    /// The object of an index, a store or an attribute: its value, and
    /// whether the translation knows it to be a dict.
    fn indexed(&mut self, object: &Expr, script: &mut Script) -> Result<(ValueId, bool), Outside> {
        let value = self.expr(object, script)?;
        let dict = self.is_dict(&value);
        Ok((value, dict))
    }

    /// `{k1: v1, ...}`: `dict.new` of the boxes of the keys and of the
    /// values; the result is a value the translation knows to be a dict.
    fn dict_literal(
        &mut self,
        entries: &[(Expr, Expr)],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        self.dict_domain("a dict literal", span)?;
        let mut keys = Vec::with_capacity(entries.len());
        let mut values = Vec::with_capacity(entries.len());
        for (key, value) in entries {
            let key_box = self.dict_key(key, script)?;
            // A tuple is unhashable (AZ-0159): refused by name.
            if self.tuples.contains(&key_box) {
                return Err(Outside::new(
                    "a tuple as a key of a dict: a tuple is unhashable",
                    key.span,
                ));
            }
            keys.push(key_box);
            values.push(self.element_box(value, script)?);
        }
        let dict = self.compute_typed("t", Op::DictNew { keys, values }, Type::Dynamic, span);
        self.dicts.insert(dict.clone());
        Ok(dict)
    }

    /// `d[k]`: `dict.get`, whose result is a box.
    fn dict_index(
        &mut self,
        dict: &ValueId,
        key: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        self.dict_domain("an index of a dict by a key", span)?;
        let key = self.element_box(key, script)?;
        Ok(self.compute_typed(
            "t",
            Op::DictGet {
                dict: dict.clone(),
                key,
            },
            Type::Dynamic,
            span,
        ))
    }

    /// `xs[i]` or `d[k]`: `list.get` or `dict.get`, by what the translation
    /// knows the object to be (a box of another kind than a string goes to
    /// R25, which refuses it at run time if it is no list, as before). A
    /// `str` key on a box of an unknown kind (a value read from a dict, as
    /// `nested["x"]["y"]`) is `dict.get`: a string indexes a dict alone in the
    /// language, and R30 refuses a box that is no dict. The object and the
    /// index are each evaluated once.
    fn collection_index(
        &mut self,
        object: &Expr,
        index: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let (value, dict) = self.indexed(object, script)?;
        if dict {
            return self.dict_index(&value, index, span, script);
        }
        // The refusal of the domain comes first, then that of a `str` object
        // or of a scalar, as before.
        // The index of a string the translation knows is `str.get`
        // (AZ-0164): admitted when proved a string box on every path,
        // refused by name otherwise (AZ-0200); a box of another kind than a
        // string follows the list.
        if self.string_service_operand(&value, object, "an index", span)? {
            return self.string_index(&value, index, span, script);
        }
        self.list_domain("an index of a list", span)?;
        let list = self.list_value(&value, object.span)?;
        let read = self.expr(index, script)?;
        let string_key = self.is_string(&read) || self.type_of(&read) == Type::Str;
        if string_key && !self.is_list(&list) && !self.tuples.contains(&list) {
            self.dict_domain("an index of a dict by a key", span)?;
            let key = self.boxed(&read, index.span);
            return Ok(self.compute_typed(
                "t",
                Op::DictGet { dict: list, key },
                Type::Dynamic,
                span,
            ));
        }
        let index = if self.type_of(&read) == Type::Int || self.is_box(&read) {
            read
        } else {
            self.boxed(&read, index.span)
        };
        Ok(self.compute_typed("t", Op::ListGet { list, index }, Type::Dynamic, span))
    }

    /// `d[k] = v`: `dict.set`, which defines no value.
    fn dict_index_assign(
        &mut self,
        dict: &ValueId,
        key: &Expr,
        value: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        self.dict_domain("a store to an entry of a dict", span)?;
        let key = self.dict_key(key, script)?;
        // A tuple is unhashable (AZ-0159): refused by name.
        if self.tuples.contains(&key) {
            return Err(Outside::new(
                "a tuple as a key of a dict: a tuple is unhashable",
                span,
            ));
        }
        let value = self.element_box(value, script)?;
        self.emit(
            None,
            None,
            Op::DictSet {
                dict: dict.clone(),
                key,
                value,
            },
            span,
        );
        Ok(())
    }

    /// `xs[i] = v` or `d[k] = v`: `list.set` or `dict.set`. A `str` key on a
    /// box of an unknown kind goes to `dict.set`, as a read of it goes to
    /// `dict.get` (`collection_index`). The table of the elements follows the
    /// store ([`Self::store_element`]): the index is read as the literal it is
    /// written as, before the value is evaluated.
    fn collection_index_assign(
        &mut self,
        object: &Expr,
        index: &Expr,
        value: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        let (operand, dict) = self.indexed(object, script)?;
        if dict {
            return self.dict_index_assign(&operand, index, value, span, script);
        }
        // The object is evaluated once: the refusal of the domain comes
        // first, then the checks of the operand on the value read above.
        self.list_domain("a store to an element of a list", span)?;
        let list = self.list_value(&operand, object.span)?;
        // A tuple is immutable (AZ-0159): the store is refused by name.
        if self.tuples.contains(&list) {
            return Err(Outside::new(
                "an item assignment to a tuple: a tuple is immutable",
                object.span,
            ));
        }
        let literal = match &index.node {
            ExprKind::Int(literal) => Some(*literal),
            _ => None,
        };
        let read = self.expr(index, script)?;
        // A `str` key on a box of an unknown kind (a dict read from a dict, a
        // value of a callee annotated `-> dict`) is `dict.set`, as it is
        // `dict.get` for a read (`collection_index`): a string indexes a dict
        // alone in the language, and R31 refuses a box that is no dict at run
        // time. The object and the key are each evaluated once.
        if (self.is_string(&read) || self.type_of(&read) == Type::Str) && !self.is_list(&list) {
            self.dict_domain("a store to an entry of a dict by a key", span)?;
            let key = self.boxed(&read, index.span);
            let value = self.element_box(value, script)?;
            self.emit(
                None,
                None,
                Op::DictSet {
                    dict: list,
                    key,
                    value,
                },
                span,
            );
            return Ok(());
        }
        let index = if self.type_of(&read) == Type::Int || self.is_box(&read) {
            read
        } else {
            self.boxed(&read, index.span)
        };
        let stored = self.element(value, script)?;
        // After the value: a change the evaluation of the value does to the
        // same list (`xs[0] = xs.append(2.5)`) is recorded first.
        self.store_element(&list, literal, &stored);
        let value = if self.is_box(&stored) {
            stored
        } else {
            self.boxed(&stored, value.span)
        };
        self.emit(None, None, Op::ListSet { list, index, value }, span);
        Ok(())
    }

    /// What the store by index `literal` (`None` when the index is not an
    /// integer literal) does to the elements of `list` the translation
    /// knows, which `list.sum` reads ([`Self::list_sum`]). A literal that
    /// names an element of the list (a negative one counts from the end, as
    /// R26 resolves it) replaces that element: the entry is the value stored
    /// outside any conditional body, and otherwise the join of it with the
    /// element the list may still hold on a path that skips the store
    /// ([`Self::conditional`]). Any other store, by an index the translation
    /// does not read or one that names no element, forgets the elements of
    /// the list, whose sum is then refused by name as the sum of a list that
    /// never had an entry is. A list without an entry (a parameter annotated
    /// `list`, a module-level list a function stores into) keeps none.
    fn store_element(&mut self, list: &ValueId, literal: Option<i64>, value: &ValueId) {
        let Some(elements) = self.list_elements.get(list) else {
            return;
        };
        let len = elements.len();
        let position = literal.and_then(|literal| {
            let position = if literal < 0 {
                len as i128 + i128::from(literal)
            } else {
                i128::from(literal)
            };
            usize::try_from(position)
                .ok()
                .filter(|position| *position < len)
        });
        let Some(position) = position else {
            self.list_elements.remove(list);
            return;
        };
        let replaced = if self.conditional == 0 {
            Some(value.clone())
        } else {
            self.joined_element(&elements[position], value)
        };
        match replaced {
            Some(replaced) => {
                self.list_elements
                    .get_mut(list)
                    .expect("the entry was read above")[position] = replaced;
            }
            // The list may keep an element that is no number: it is one whose
            // elements the translation no longer knows.
            None => {
                self.list_elements.remove(list);
            }
        }
    }

    /// The element a list holds once a store by index may have replaced
    /// `kept` by `stored`: the loop of `list.sum` adds an `int` element to a
    /// `float` accumulator and reads either by its kind, so the entry is the
    /// `float` one when either value is a `float`; `None` when either is no
    /// number, since the list may then hold one the sum refuses.
    fn joined_element(&self, kept: &ValueId, stored: &ValueId) -> Option<ValueId> {
        match (self.type_of(kept), self.type_of(stored)) {
            (Type::Int, Type::Int) => Some(kept.clone()),
            (Type::Int | Type::Float, Type::Float) => Some(stored.clone()),
            (Type::Float, Type::Int) => Some(kept.clone()),
            _ => None,
        }
    }

    /// Forgets the elements of `list` and of every list it holds (an element
    /// that is a list the translation knows an entry of): what a callee may
    /// change through `list` is no longer known to the translation.
    fn forget_elements_of(&mut self, list: &ValueId) {
        let Some(elements) = self.list_elements.remove(list) else {
            return;
        };
        for element in elements {
            self.forget_elements_of(&element);
        }
    }

    /// `value` reaches a callee: an argument of a call, or a local a lambda
    /// captures and its body may hand to a call. A list the translation
    /// knows is given with the lists it holds, so their elements are
    /// forgotten; a box of another kind than a string or a function may hold
    /// such a list (a dict, a value of a kind the translation does not
    /// know), so every entry is forgotten. A scalar, a string and a function
    /// value hold none: the captures of a function value were given away
    /// where it was created.
    fn value_given_away(&mut self, value: &ValueId) {
        if self.is_list(value) {
            self.forget_elements_of(value);
        } else if self.is_box(value)
            && !self.is_string(value)
            && self.type_of(value) != Type::Function
        {
            self.list_elements.clear();
        }
    }

    /// In the module body, every binding a function reads is given to each
    /// call: a function of the file reaches the module-level lists by their
    /// name, whatever the arguments of the call are.
    fn bindings_read_by_functions_taken(&mut self) {
        if !self.module_body {
            return;
        }
        let Some(bindings) = self.module_bindings else {
            return;
        };
        let given: Vec<ValueId> = bindings
            .keys()
            .filter_map(|name| self.env.get(name).cloned())
            .collect();
        for value in &given {
            self.value_given_away(value);
        }
    }

    /// The lists a call takes: the bindings a function reads in the module
    /// body ([`Self::bindings_read_by_functions_taken`]), then each argument
    /// the callee receives.
    fn call_takes_lists(&mut self, args: &[ValueId]) {
        self.bindings_read_by_functions_taken();
        for value in args {
            self.value_given_away(value);
        }
    }

    /// `d.name = v`: the attribute as a key, `d["name"] = v` through
    /// `dict.set`, on a dict the translation knows; any other assignment to a
    /// field stays outside the subset.
    /// `obj.f = v`: on a dict the translation knows, `obj["f"] = v` through
    /// `dict.set` (AZ-0099, slice 4d); on `self` in a lifted method, and on
    /// an instance whose class the translation knows when `f` is in the
    /// shape of that class, `instance.set` (AZ-0158). The shape of a class is
    /// fixed at its declaration, so anything else is refused by name: an
    /// attribute the methods of the class do not assign through `self` is no
    /// field of its instances.
    fn attribute_assign(
        &mut self,
        object: &Expr,
        field: &str,
        value: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        let (target, dict) = self.indexed(object, script)?;
        if dict {
            self.dict_domain("a store to an entry of a dict by an attribute", span)?;
            let key = self.compute("k", Op::ConstStr(field.to_owned()), object.span);
            let key = self.boxed(&key, object.span);
            let value = self.element_box(value, script)?;
            self.emit(
                None,
                None,
                Op::DictSet {
                    dict: target,
                    key,
                    value,
                },
                span,
            );
            return Ok(());
        }
        let unknown = || {
            Outside::new(
                "a store of an attribute into a value whose class is not known: an instance \
                 holds the attributes its methods assign through `self`",
                span,
            )
        };
        let Some(class) = self.instances.get(&target).cloned() else {
            return Err(unknown());
        };
        let through_self = self.method_of.is_some()
            && matches!(&object.node, ExprKind::Name(name) if name == "self");
        if !through_self
            && !self
                .classes
                .is_some_and(|classes| classes.holds(&class, field))
        {
            return Err(Outside::new(
                &format!(
                    "an instance of `{class}` holds the attributes its methods assign through \
                     `self`: `{field}` is not one"
                ),
                span,
            ));
        }
        if self.explicit {
            return Err(Outside::new(
                &managed_refusal("a store of an attribute into an instance", "instance"),
                span,
            ));
        }
        let value = self.element_box(value, script)?;
        self.emit(
            None,
            None,
            Op::InstanceSet {
                instance: target,
                name: field.to_owned(),
                value,
            },
            span,
        );
        Ok(())
    }

    /// `k in d`: `dict.has`. `k not in d` is its negation, `beq` of the
    /// answer and `false`, as `not` is.
    ///
    /// `x in xs` on a list the translation knows, `x in t` on a tuple it
    /// knows (AZ-0159, the decision (472): R33 reads a tuple as a list, and
    /// compares a tuple element by its elements) and `part in text` on a
    /// string it knows (AZ-0099, slice 4e): `dyn.binop` with the code
    /// `AZOP_IN` or `AZOP_NOTIN` on the two boxes, which the backend lowers
    /// through R33 (a list or a tuple) or R36 (a string); a `not in` is
    /// negated there. Anything else keeps the refusal of the operator.
    fn membership(
        &mut self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let rhs = self.expr(right, script)?;
        if !self.is_dict(&rhs) {
            // Not a dict the translation knows: a list, a tuple or a string,
            // or the refusal of the operator.
            let collection = if self.is_list(&rhs) {
                self.list_domain("`in` on a list", span)?;
                Some(rhs.clone())
            } else if self.tuples.contains(&rhs) {
                // A tuple takes the domain of a list (AZ-0159), as its
                // literal does; the lowering calls R33 as for a list.
                self.list_domain("`in` on a tuple", span)?;
                Some(rhs.clone())
            } else if self.is_string(&rhs) {
                if self.explicit {
                    return Err(Outside::new(
                        &managed_refusal("`in` on a string", "string of the managed heap"),
                        span,
                    ));
                }
                // A string box the string plan proves: the membership R36
                // reads. A box the plan proves nothing of, the read of a
                // module-level slot typed `str` (the decision (556)), would be
                // read as a list there: `str.find` answers the membership.
                if !self.is_proven_string(&rhs) {
                    let element = self.element_box(left, script)?;
                    return self.string_membership(&rhs, &element, op == BinOp::NotIn, span);
                }
                Some(if self.type_of(&rhs) == Type::Str {
                    self.boxed_as(&rhs, Type::Dynamic, span)
                } else {
                    rhs.clone()
                })
            } else {
                None
            };
            let Some(collection) = collection else {
                let lhs = self.expr(left, script)?;
                return self.binary(op, lhs, rhs, span);
            };
            let element = self.element_box(left, script)?;
            let code = if op == BinOp::In {
                OperatorCode::In
            } else {
                OperatorCode::NotIn
            };
            return Ok(self.compute_typed(
                "t",
                Op::DynBinop {
                    op: code,
                    lhs: element,
                    rhs: collection,
                },
                Type::Bool,
                span,
            ));
        }
        self.dict_domain("`in` on a dict", span)?;
        let key = self.element_box(left, script)?;
        let has = self.compute_typed("t", Op::DictHas { dict: rhs, key }, Type::Bool, span);
        if op == BinOp::In {
            return Ok(has);
        }
        let no = self.compute("k", Op::ConstBool(false), span);
        Ok(self.compute(
            "t",
            Op::Binary {
                op: BinaryOp::BEq,
                lhs: has,
                rhs: no,
            },
            span,
        ))
    }

    /// `obj.f`: on a dict the translation knows, the attribute as a key,
    /// `obj["f"]` through `dict.get` (AZ-0099, slice 4d); on an instance the
    /// translation knows, and on a box whose kind the IR does not state, the
    /// field or the method through `instance.get` (AZ-0158), which raises the
    /// error 19 for a name the class does not hold. A value the translation
    /// knows to hold neither an instance nor a dict — an `int`, a `str`, a
    /// list, a function value, a class box — keeps the field access outside
    /// the subset.
    fn attribute(
        &mut self,
        object: &Expr,
        field: &str,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let (value, dict) = self.indexed(object, script)?;
        if dict {
            self.dict_domain("an attribute of a dict as a key", span)?;
            let key = self.compute("k", Op::ConstStr(field.to_owned()), object.span);
            let key = self.boxed(&key, object.span);
            return Ok(self.compute_typed(
                "t",
                Op::DictGet { dict: value, key },
                Type::Dynamic,
                span,
            ));
        }
        if self.instances.contains_key(&value) || self.unstated_box(&value) {
            return self.instance_get(&value, field, span);
        }
        Err(Outside::new("a field access", span))
    }

    /// Whether `value` is a box whose kind the translation does not state: a
    /// box that is neither a list, a dict, a string nor a function value the
    /// translation knows, nor a class box. The lowering of a class form on
    /// such a box dispatches on the kind byte, as it does for a subscript
    /// (AZ-0099, TYPES-19).
    fn unstated_box(&self, value: &ValueId) -> bool {
        self.is_box(value)
            && !self.is_list(value)
            && !self.is_dict(value)
            && !self.is_string(value)
            && self.type_of(value) != Type::Function
            && !self.class_boxes.contains_key(value)
    }

    /// `%v = instance.get %p, "f"` (AZ-0158): R48, which gives the field or
    /// the method of that name, or raises the error 19. The result may carry
    /// a handle.
    fn instance_get(
        &mut self,
        instance: &ValueId,
        field: &str,
        span: Span,
    ) -> Result<ValueId, Outside> {
        if self.explicit {
            return Err(Outside::new(
                &managed_refusal("an attribute of an instance", "instance"),
                span,
            ));
        }
        Ok(self.compute_typed(
            "t",
            Op::InstanceGet {
                instance: instance.clone(),
                name: field.to_owned(),
            },
            Type::Dynamic,
            span,
        ))
    }

    /// A destructuring assignment (AZ-0156): `let [a, b] = xs`, `[a, b] = xs`
    /// and `let {k: v} = d`, a sequence of bindings read from the collection
    /// at run time, in source order. The value is evaluated once, before any
    /// name is bound, so `[m, n] = [n, m]` swaps the two values. The parser
    /// gives one node to the form with `let` and to the form without, so a
    /// name binds as the target of an assignment binds: a name nothing
    /// defined yet is defined. A pattern inside an arm of an `if` or of a
    /// `match` is refused by name: the binding of its names on the arms of a
    /// conditional waits for its slice.
    fn destructure(
        &mut self,
        pattern: &DestructPattern,
        value: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        if self.arms > 0 {
            return Err(Outside::new(
                "a destructuring `let` inside an arm of an `if` or of a `match`: the names of a \
                 pattern bound on the arms of a conditional wait for their slice",
                span,
            ));
        }
        match pattern {
            DestructPattern::List { names, rest } => {
                self.destructure_list(names, rest.as_deref(), value, span, script)
            }
            DestructPattern::Dict { entries, rest } => {
                self.destructure_dict(entries, rest.as_deref(), value, span, script)
            }
        }
    }

    /// The list pattern: each name is bound to the element at its index,
    /// read through R25, then the rest to a new list of the elements that
    /// follow ([`Self::rest_walk`]). The count is settled here: the value is
    /// a list literal or a tuple literal, whose count the translation knows.
    /// The language stops a program whose counts differ with
    /// `list destructuring expected N value(s), got M`, an error no entry of
    /// the runtime raises (the raise of the Typed IR carries a code alone),
    /// so a mismatch is refused by name, and a list whose length is known at
    /// run time alone is refused by name too. A tuple literal is read as the
    /// list of its elements: the pattern binds the elements alone, and the
    /// tuple is never a value of the program.
    fn destructure_list(
        &mut self,
        names: &[String],
        rest: Option<&str>,
        value: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        self.list_domain("a destructuring `let` of a list", span)?;
        // The count of a literal is settled here; anything else is read once
        // and checked at run time (the decision (502)).
        let items: Option<&[Expr]> = match &value.node {
            ExprKind::List(items) | ExprKind::Tuple(items) => Some(items),
            _ => None,
        };
        let Some(items) = items else {
            let list = self.expr(value, script)?;
            if !self.is_list(&list) {
                if self.is_dict(&list) {
                    return Err(Outside::new(
                        "a destructuring `let` of a list pattern on a dict",
                        span,
                    ));
                }
                if !self.is_box(&list) {
                    return Err(Outside::new(
                        &format!(
                            "a destructuring `let` of a list pattern on {}",
                            describe_type(&self.type_of(&list))
                        ),
                        span,
                    ));
                }
            }
            return self.destructure_runtime(&list, names, rest, span, script);
        };
        let expected = names.len();
        let got = items.len();
        let enough = match rest {
            None => got == expected,
            Some(_) => got >= expected,
        };
        if !enough {
            let construct = match rest {
                None => format!(
                    "a destructuring `let` that names {expected} value(s) where its list holds \
                     {got}: the program stops with `list destructuring expected {expected} \
                     value(s), got {got}`"
                ),
                Some(_) => format!(
                    "a destructuring `let` that names {expected} value(s) before `*rest` where \
                     its list holds {got}: too few for the names, before the rest is read"
                ),
            };
            return Err(Outside::new(&construct, span));
        }
        let list = self.list_literal(items, value.span, script)?;
        self.bind_names(&list, names, span, script);
        if let Some(rest) = rest {
            let n = self.compute_typed("t", Op::ListLen { list: list.clone() }, Type::Int, span);
            let tail = self.rest_walk(&list, &n, names.len(), span);
            self.bind_destructured(rest, tail, span, script);
        }
        Ok(())
    }

    /// The dict pattern: `v` of the entry `k: v` is bound to `d["k"]` through
    /// R30, whose absent key raises the recorded `key not found`; the keys
    /// the pattern does not name are ignored. The dict is one the translation
    /// knows, or a box of an unknown kind that R30 refuses at run time when
    /// it is no dict, as the index by a string key does. The parser gives no
    /// rest to a dict pattern: one is refused by name.
    fn destructure_dict(
        &mut self,
        entries: &[(String, String)],
        rest: Option<&str>,
        value: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        if rest.is_some() {
            return Err(Outside::new(
                "a destructuring `let` of a dict pattern with a rest: no rule of the slice \
                 decides it",
                span,
            ));
        }
        self.dict_domain("a destructuring `let` of a dict", span)?;
        let dict = self.expr(value, script)?;
        if !self.is_dict(&dict) {
            if self.is_list(&dict) {
                return Err(Outside::new(
                    "a destructuring `let` of a dict pattern on a list",
                    span,
                ));
            }
            if !self.is_box(&dict) {
                return Err(Outside::new(
                    &format!(
                        "a destructuring `let` of a dict pattern on {}",
                        describe_type(&self.type_of(&dict))
                    ),
                    span,
                ));
            }
        }
        for (key, alias) in entries {
            let key = self.compute("k", Op::ConstStr(key.clone()), value.span);
            let key = self.boxed(&key, value.span);
            let element = self.compute_typed(
                "t",
                Op::DictGet {
                    dict: dict.clone(),
                    key,
                },
                Type::Dynamic,
                span,
            );
            self.bind_destructured(alias, element, span, script);
        }
        Ok(())
    }

    /// Binds `name` to the `value` a pattern read: as the target of an
    /// assignment binds it (a name nothing defined yet is defined), with the
    /// store of a module-level binding the module body makes.
    fn bind_destructured(&mut self, name: &str, value: ValueId, span: Span, script: &mut Script) {
        let at = self.lines.position(span.start);
        let defined = self.is_defined(name);
        self.store_module_binding(name, &value, span);
        self.env.insert(name.to_owned(), value);
        self.assigned(name, defined, script, at);
    }

    /// Binds each name of a list pattern to the element at its index, read
    /// through R25.
    pub(super) fn bind_names(
        &mut self,
        list: &ValueId,
        names: &[String],
        span: Span,
        script: &mut Script,
    ) {
        for (index, name) in names.iter().enumerate() {
            let index = self.compute("k", Op::ConstInt(index as i64), span);
            let element = self.compute_typed(
                "t",
                Op::ListGet {
                    list: list.clone(),
                    index,
                },
                Type::Dynamic,
                span,
            );
            self.bind_destructured(name, element, span, script);
        }
    }

    /// The rest of a list pattern (AZ-0156): a NEW list of the elements of
    /// `list` from the index `first`, built as a slice is: one `list.new` of
    /// no element, the length `n` read once through R24 by the caller, then a walk that reads
    /// `list[i]` through R25 and appends it through R27. The count of the
    /// pattern was settled, so `first` is at most the length and an index of
    /// the body is in `first..n`: R25 raises nothing there, and the increment
    /// of one cannot wrap.
    fn rest_walk(&mut self, list: &ValueId, n: &ValueId, first: usize, span: Span) -> ValueId {
        let result = self.compute_typed(
            "t",
            Op::ListNew {
                elements: Vec::new(),
            },
            Type::Dynamic,
            span,
        );
        self.lists.insert(result.clone());
        let loc = self.lines.loc(span.start);
        let head = self.fresh_label();
        let body = self.fresh_label();
        let last = self.fresh_label();
        let start = self.compute("k", Op::ConstInt(first as i64), span);
        self.terminate(Terminator::Jump {
            target: head.clone(),
            args: vec![start],
            loc,
        });
        self.start(head.clone());
        let index = self.fresh_value("i");
        self.types.insert(index.clone(), Type::Int);
        self.current.params = vec![Param {
            name: index.clone(),
            ty: Type::Int,
        }];
        let inside = self.compute_typed(
            "t",
            Op::Binary {
                op: BinaryOp::ILt,
                lhs: index.clone(),
                rhs: n.clone(),
            },
            Type::Bool,
            span,
        );
        self.terminate(Terminator::Br {
            cond: inside,
            then_edge: Edge {
                target: body.clone(),
                args: Vec::new(),
            },
            else_edge: Edge {
                target: last.clone(),
                args: Vec::new(),
            },
            loc,
        });
        self.start(body);
        let element = self.compute_typed(
            "t",
            Op::ListGet {
                list: list.clone(),
                index: index.clone(),
            },
            Type::Dynamic,
            span,
        );
        self.emit(
            None,
            None,
            Op::ListAppend {
                list: result.clone(),
                value: element,
            },
            span,
        );
        let one = self.compute("k", Op::ConstInt(1), span);
        let next = self.compute_typed(
            "t",
            Op::Binary {
                op: BinaryOp::IAdd,
                lhs: index,
                rhs: one,
            },
            Type::Int,
            span,
        );
        self.terminate(Terminator::Jump {
            target: head,
            args: vec![next],
            loc,
        });
        self.start(last);
        result
    }

    /// A string the translation knows: a `str` value, a built string, or the
    /// box of a module-level binding that holds a string, which a function
    /// reads (the decisions (556) and (561)). The services of a string take each: `len`, the
    /// index, the slice, the methods, the repetition and the loop.
    fn is_string(&self, value: &ValueId) -> bool {
        self.is_proven_string(value) || self.loaded_strings.contains(value)
    }

    /// A string box the string plan of the Typed IR proves on every edge
    /// (its rules 1, 2 and 8): a `str` value, which its `box` makes a static
    /// string box, or a built string. The concatenation, the six comparisons
    /// and the interpolation join one alone: the plan proves nothing of the
    /// read of a slot, so a box read from a module-level binding stays out.
    fn is_proven_string(&self, value: &ValueId) -> bool {
        self.type_of(value) == Type::Str || self.built_strings.contains(value)
    }

    /// The concatenation of two strings (slice 3): each operand as a box,
    /// `box -> dynamic` for a `str` value and the box of a `dynamic` one,
    /// then `dyn.binop AZOP_ADD` on the two boxes (4.11), which the backend
    /// lowers through R18. The result has the type `dynamic` and is recorded
    /// as a string, so it prints as a box and concatenates again. It crosses
    /// a function boundary as the rule of the handle says (AZ-0140): the
    /// callee releases nothing, the caller owns the handle; a parameter
    /// annotated `str` receives it when the caller proves it a string box
    /// on every edge.
    ///
    /// Inside a `mem explicit` function the concatenation is refused by name
    /// (AZ-0145, the decision (226) of the Director; V39-1 of VERIFY-39; the
    /// section 1.1 of `HYBRID_MEMORY_AND_AI_VERIFICATION.md`: no collector
    /// executes on the call path of an explicit program). It creates a
    /// managed object, a string on the managed heap, and its lowering puts
    /// the services R18 and R19 on the call path of the function. This is
    /// the single place the concatenation is built, so a binding, an
    /// argument of a call and an augmented assignment are all refused here,
    /// before anything is emitted for it.
    fn string_concatenation(
        &mut self,
        lhs: ValueId,
        rhs: ValueId,
        span: Span,
    ) -> Result<ValueId, Outside> {
        if self.explicit {
            return Err(mem_managed(
                "the concatenation of two strings with `+` or `+=`",
                span,
            ));
        }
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
        // A call of a name of a module an import bound to it (AZ-0121):
        // `math.sqrt(x)`, `m.pi()`, `list.map(xs, f)`, `list.sum(xs)`, unless
        // a parameter or a local of the function carries the name of the
        // module. Decided before the methods of a list, so that `list.map(xs, f)`
        // is never read as the method `map` of a value `list`.
        if let ExprKind::Attr { object, field } = &callee.node
            && let ExprKind::Name(object) = &object.node
            && !self.env.contains_key(object)
            && let Some(Imported::Module(module)) = self.imports.get(object.as_str())
        {
            return self.module_call(module, field, args, kwargs.is_empty(), expr.span, script);
        }
        // The same through a module binding of a unit of the program
        // (AZ-0306): `c.f(args)` calls the declaration of `f` in the Typed IR
        // of this unit.
        if let ExprKind::Attr { object, field } = &callee.node
            && let ExprKind::Name(object) = &object.node
            && !self.env.contains_key(object)
            && let Some(unit) = self.unit_module(object.as_str())
        {
            let callee = file_imports::Callee {
                unit,
                function: field.clone(),
                written: format!("{object}.{field}"),
                module: object.to_string(),
            };
            return self.unit_call(callee, args, kwargs, expr.span, script);
        }
        // `xs.append(v)` (AZ-0099, slice 4b): the append service R27 on a
        // list the translation knows; `xs.map(f)` and `xs.filter(f)` (AZ-0066,
        // slice 1): the service R38 on a list the translation knows, once per
        // element; any other call whose callee is not a name stays outside the
        // subset.
        if let ExprKind::Attr { object, field } = &callee.node {
            // A tuple has no method in the subset (AZ-0159): refused by name
            // before the object is evaluated.
            if self.executable() && self.is_tuple(object) {
                return Err(Outside::new("a method call on a tuple", object.span));
            }
            if self.executable() && field == "append" && kwargs.is_empty() && args.len() == 1 {
                return self.list_append(object, &args[0], expr.span, script);
            }
            if self.executable()
                && matches!(field.as_str(), "map" | "filter")
                && kwargs.is_empty()
                && args.len() == 1
            {
                return self.list_transform(
                    object,
                    &args[0],
                    field == "filter",
                    field.as_str(),
                    expr.span,
                    script,
                );
            }
            // The five methods of a string (AZ-0171): on a receiver the
            // translation types `str` they build their forms, and a method a
            // string does not have is refused by name there. Any other
            // receiver keeps the method of its class or of its instance,
            // which read the receiver the call evaluated once.
            let receiver = if self.executable() {
                Some(self.expr(object, script)?)
            } else {
                None
            };
            if let Some(receiver) = &receiver
                && let Some(called) =
                    self.string_method(receiver, field, args, kwargs, expr.span, script)?
            {
                return Ok(called);
            }
            // `K.m(args)`, the method of a class of the file applied to its
            // arguments (AZ-0158), and `p.m(args)` or `self.m(args)`, a method
            // call on an instance. A keyword argument is bound by the
            // signature of the method when the translation knows it (AZ-0167);
            // any other call on an attribute is refused by name there.
            if self.executable()
                && let Some(called) =
                    self.class_method_call(object, field, args, kwargs, expr.span, script)?
            {
                return Ok(called);
            }
            return self.instance_call(object, receiver, field, args, kwargs, expr.span, script);
        }
        // A call of a value that is not a name: a lambda called where it is
        // written (`(() => 42)()`) is a call through its function value
        // (AZ-0066, slice 1); any other callee stays outside the subset.
        if let ExprKind::Lambda { params, body } = &callee.node {
            if !self.executable() {
                return Err(Outside::new("a lambda", expr.span));
            }
            let function = self.lambda(params, body, callee.span, script)?;
            return self.call_of_value(&function, "the lambda", args, kwargs, expr.span, script);
        }
        let ExprKind::Name(name) = &callee.node else {
            return Err(Outside::new("a call whose callee is not a name", expr.span));
        };
        // A keyword argument is bound by the signature of a function of the
        // file, of a constructor with parameters or of a function value the
        // translation knows (AZ-0167); any other call with one is refused.
        if !kwargs.is_empty() && !self.binds_keyword_arguments(name) {
            return Err(Outside::new("a call with keyword arguments", expr.span));
        }
        if let Some(function) = self.env.get(name).cloned() {
            // `Point(1, 2)`, a class of the file the body declared (AZ-0158):
            // `instance.new` on the class box, then the constructor.
            if self.class_boxes.contains_key(&function) {
                return self.instance_new(&function, name, args, kwargs, expr.span, script);
            }
            // A call through a function value (AZ-0066, slice 1): `dyn.call`,
            // which the runtime checks; a local that holds no function stays
            // outside the subset, as before.
            if self.executable() && self.type_of(&function) == Type::Function {
                return self.call_of_value(&function, name, args, kwargs, expr.span, script);
            }
            return Err(Outside::new(
                &format!("a call of `{name}`, which is a local of the function"),
                expr.span,
            ));
        }
        // A module-level binding wins over the built-in inside a function
        // (BIND-7: a built-in is an ordinary binding; the decision on F3 of
        // the review of LANG-28), as it does at the top level, where the body
        // reads its own binding: a function value is called through its
        // value, and so is a value whose kind the module body does not know,
        // which R13 refuses at run time when it is not callable (the body
        // leaves that to the run time, never inventing a kind). A value the
        // body knows to hold no function is refused by name, as a local that
        // holds no function is.
        if let Some(binding) = self.module_binding(name) {
            // A class the module body binds (AZ-0158): `instance.new` on the
            // class box read from the slot of the binding.
            if binding.collection == Some(Collection::Class) {
                let class = self.module_load(name, &binding, expr.span);
                return self.instance_new(&class, name, args, kwargs, expr.span, script);
            }
            let held = match (&binding.ty, binding.collection) {
                (Type::Function, _) | (Type::Dynamic, None) => None,
                (_, Some(Collection::List)) => Some("a list".to_owned()),
                (_, Some(Collection::Dict)) => Some("a dict".to_owned()),
                (_, Some(Collection::Instance)) => Some("an instance".to_owned()),
                (ty, _) => Some(describe_type(ty)),
            };
            match held {
                None => {
                    let callee = self.module_load(name, &binding, expr.span);
                    // A binding whose every value is one function (AZ-0167):
                    // the value read names it, and a call binds its arguments
                    // by its signature.
                    if let Some(function) = &binding.class {
                        self.function_of.insert(callee.clone(), function.clone());
                    }
                    return self.call_of_value(
                        &callee,
                        &format!("`{name}`"),
                        args,
                        kwargs,
                        expr.span,
                        script,
                    );
                }
                Some(held) => {
                    return Err(Outside::new(
                        &format!(
                            "a call of `{name}`, which is a module-level binding holding {held}"
                        ),
                        expr.span,
                    ));
                }
            }
        }
        // `sqrt(x)`, `root(x)`: a name an import bound to a function of a
        // module (AZ-0121), when no function of the file carries the name.
        if !self.is_function_of_file(name)
            && let Some(Imported::Function {
                module,
                name: function,
            }) = self.imports.get(name.as_str())
        {
            return self.module_call(module, function, args, kwargs.is_empty(), expr.span, script);
        }
        // `f(args)`, a name a `from` import of a unit bound (AZ-0306): the
        // call of the declaration of the function of that unit.
        if !self.is_function_of_file(name)
            && let Some(imported) = self.unit_function(name.as_str())
        {
            let callee = file_imports::Callee {
                unit: &imported.unit,
                function: imported.function.clone(),
                written: name.clone(),
                module: imported.unit.module_name.clone(),
            };
            return self.unit_call(callee, args, kwargs, expr.span, script);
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
        // `release(o)` is a statement of the explicit domain: its value is
        // none and nothing is translated for a use of it.
        if self.release_call(expr).is_some() {
            return Err(Outside::new(
                "the value of `release(...)`, which is `none`: the release is a statement",
                expr.span,
            ));
        }
        // `range(n)`, `range(a, b)` and `range(a, b, step)` (AZ-0066): the
        // built-in builds its list of integers at run time.
        if self.executable() && name == RANGE && !self.is_function_of_file(name) {
            return self.range_call(args, expr.span, script);
        }
        // `len(xs)` of a list the translation knows is the service R24
        // (AZ-0099, slice 4b); `len` of any other value stays below, a call of
        // a built-in function no service answers.
        if self.executable() && name == LEN && !self.is_function_of_file(name) && args.len() == 1 {
            let list = self.expr(&args[0], script)?;
            // A list the translation knows, or a box of another kind than a
            // string (a list a callee returned): R24 refuses it at run time
            // if it is no list (AZ-0099, slice 4c). Inside a `mem explicit`
            // function the service stays out of the call path: refused by
            // name like the other list forms (AZ-0099, VERIFY-48 C4).
            if self.dicts.contains(&list) {
                self.dict_domain("`len` of a dict", expr.span)?;
                return Ok(self.compute_typed(
                    "t",
                    Op::DictLen { dict: list },
                    Type::Int,
                    expr.span,
                ));
            }
            // A string the translation knows counts its scalar values
            // through R54 (AZ-0164): admitted when proved a string box on
            // every path, refused by name otherwise (AZ-0200).
            if self.string_service_operand(&list, &args[0], "a `len`", expr.span)? {
                return self.string_len(&list, expr.span);
            }
            if self.lists.contains(&list) || (self.is_box(&list) && !self.is_string(&list)) {
                self.list_domain("`len` of a list", expr.span)?;
                return Ok(self.compute_typed("t", Op::ListLen { list }, Type::Int, expr.span));
            }
        }
        // `float(x)` is the conversion of the interpreter when no function of
        // the file is named `float` (slice R1d).
        if self.executable() && name == FLOAT_CONVERSION && !self.is_function_of_file(name) {
            return self.float_conversion(args, expr.span, script);
        }
        // `int(x)`, `str(x)` and `type(x)` under the same rule (AZ-0165).
        if self.executable() && !self.is_function_of_file(name) {
            match name.as_str() {
                INT_CONVERSION => return self.int_conversion(args, expr.span, script),
                STR_CONVERSION => return self.str_conversion(args, expr.span, script),
                TYPE_NAME => return self.type_conversion(args, expr.span, script),
                _ => {}
            }
        }
        // A function of another file, or no function at all, stays in the
        // model as a call to an unknown callee: the analysis answers UNKNOWN.
        // The native entry calls the functions of the file only.
        // The native entry binds the arguments of a function of the file by
        // its signature (AZ-0167): the keyword arguments by name, a missing
        // argument to its default, an argument the parameter cannot take
        // refused by name. The verification knows no signature: a call gives
        // one positional argument per parameter, as before.
        let (values, arguments) = match self
            .classes
            .and_then(|classes| classes.signature(name.as_str()))
        {
            Some(signature) => {
                let callee = defaults::Callee::written(signature, name, format!("`{name}`"), false);
                self.bound_call(&callee, args, kwargs, expr.span, script)?
            }
            None => {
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
                for (position, arg) in args.iter().enumerate() {
                    let value = self.expr(arg, script)?;
                    // P11 of VERIFY-52 (AZ-0099, TYPES-19): a list the translation
                    // knows is no argument of a parameter annotated `dict`. Refused
                    // by name, at the argument; a list that reaches the parameter
                    // unseen is read by the lowering as the interpreter reads it.
                    if self.is_list(&value)
                        && self
                            .dict_params
                            .get(name.as_str())
                            .and_then(|params| params.get(position))
                            == Some(&true)
                    {
                        return Err(Outside::new(
                            &format!(
                                "argument {} of `{name}`, a list for a parameter annotated `dict`: \
                                 expected dict, got list",
                                position + 1
                            ),
                            arg.span,
                        ));
                    }
                    // AZ-0145, section 3.6, rule 4: an owner or a reference
                    // is no argument of a call in this slice.
                    let ty = self.type_of(&value);
                    if ty.is_explicit() {
                        return Err(Outside::new(
                            &format!(
                                "{}, as an argument of the call of `{name}`: a value of the explicit \
                                 memory domain does not cross a function boundary",
                                describe_type(&ty)
                            ),
                            arg.span,
                        ));
                    }
                    values.push(value);
                }
                // The arguments the call reads by their name alone: the
                // locals its argument expressions name.
                let arguments = args
                    .iter()
                    .filter_map(|arg| match &arg.node {
                        ExprKind::Name(name) if self.holds_a_place(name) => Some(name.clone()),
                        _ => None,
                    })
                    .collect();
                (values, arguments)
            }
        };
        // The ownership fact of the call (AZ-0145): recorded after the reads
        // of its arguments, as the instruction follows their evaluation. The
        // arguments it names are the locals a call reads by their name alone;
        // an argument that is a module-level binding is no place of the frame.
        script.call(name, arguments, self.lines.position(expr.span.start));
        // A call whose result is a box is refused inside a `mem explicit`
        // function (AZ-0145; VERIFY-49, F3): the callee creates a managed
        // object on the managed heap on the call path of the function, which
        // holds owners and references alone. The lowering refuses the same
        // call on its side (`managed_instruction` of `azro-codegen`).
        if self.explicit
            && let Some(ty) = self.results.and_then(|results| results.get(name))
            && matches!(ty, Type::Dynamic | Type::Union(_))
        {
            // The managed object of the result (VERIFY-53, F3): a callee
            // annotated `-> dict` gives a dict, and the refusal names it. A
            // result of several possible types is the box of their union. Any
            // other `dynamic` result is a box whose kind the translation does
            // not know — a list from a callee annotated `-> list`, or values
            // an unannotated callee returns that do not agree — so the
            // refusal names what the callee does and no kind (VERIFY-63, R4).
            let dict = self.dict_callees.contains(name);
            let message = match ty {
                Type::Dynamic if dict => {
                    managed_refusal(&format!("a call of `{name}` returning a dict"), "dict")
                }
                Type::Dynamic => {
                    managed_boxed_call(&format!("a call of `{name}` returning a boxed value"))
                }
                _ => managed_refusal(
                    &format!("a call of `{name}` returning {}", describe_type(ty)),
                    &describe_type(ty),
                ),
            };
            return Err(Outside::new(&message, expr.span));
        }
        // The callee may change the elements of a list it receives, or of a
        // module-level list it reads ([`Self::call_takes_lists`]).
        self.call_takes_lists(&values);
        let call = Op::Call {
            callee: FnName::new(name.clone()),
            args: values,
            catch: None,
        };
        let dict = self.dict_callees.contains(name);
        let value = match self.results {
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
            // The verification knows no result of a callee: a function
            // annotated `-> str` is read as `str` from its signature, as its
            // keyword arguments are (AZ-0191).
            None if self
                .classes
                .is_some_and(|classes| classes.string_results.contains(name.as_str())) =>
            {
                self.compute_typed("t", call, Type::Str, expr.span)
            }
            None => self.compute("t", call, expr.span),
        };
        // A callee annotated `-> dict` gives a dict the translation knows
        // (the decision (291)): its index, its store, `in` and `len` follow.
        if dict && self.type_of(&value) == Type::Dynamic {
            self.dicts.insert(value.clone());
        }
        Ok(value)
    }

    /// A call through the function value `callee`, the local `name` of the
    /// function (AZ-0066, slice 1): `dyn.call` with the callee box and the
    /// argument boxes, whose result is `dynamic`, since the callee is not
    /// known here; R13 checks the arguments and runs the function (T22). An
    /// argument that is a box already (a list, a dict, a built string, a
    /// function value: [`Builder::is_box`]) crosses as it is, as
    /// [`Builder::store_module_binding`] stores one: the verifier admits `box`
    /// of a scalar alone (R5), so a box of a box was refused (F-4 of the
    /// review of BACKEND-77). The value of a call is never an owner or a
    /// reference (V12). Inside a `mem explicit` function the call is refused
    /// by name: the callee is not known and may put a managed object on the
    /// call path.
    fn call_of_value(
        &mut self,
        callee: &ValueId,
        name: &str,
        args: &[Expr],
        kwargs: &[(String, Expr)],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        if self.explicit {
            return Err(Outside::new(
                &format!(
                    "a call of {name} through a function value inside a `mem explicit` function: the \
                     callee is not known and may put a managed object on the call path ({MEM_MANAGED})"
                ),
                span,
            ));
        }
        // The function behind the value is known (AZ-0167): the call binds
        // its arguments by its signature, the keyword ones by name and a
        // missing one to its default, then hands R13 the full positional
        // list, which the dynamic entry binds.
        let what = match name {
            "the lambda" => name.to_owned(),
            _ => format!("`{name}`"),
        };
        let bound = self
            .function_of_value(callee)
            .map(|(function, signature)| (function, signature, what.clone()));
        let (given, values) = match bound {
            Some((function, signature, _)) => {
                let callee = defaults::Callee::written(&signature, &function, what, true);
                let mut given = Vec::new();
                let mut evaluate =
                    |this: &mut Self, expr: &Expr, param: usize, script: &mut Script| {
                        let what = format!("a call through the function value {name}");
                        let (raw, value) =
                            this.boxed_argument(expr, param, script, &callee, &what)?;
                        given.push(raw);
                        Ok(value)
                    };
                let values =
                    self.bound_values(&callee, args, kwargs, span, script, &mut evaluate)?;
                (given, values)
            }
            // The callee is not known: R13 checks the positional arguments,
            // and a keyword argument is refused by name, as before.
            None => {
                if !kwargs.is_empty() {
                    return Err(Outside::new("a call with keyword arguments", span));
                }
                let mut values = Vec::new();
                let mut given = Vec::new();
                for arg in args {
                    let value = self.expr(arg, script)?;
                    let ty = self.type_of(&value);
                    if ty.is_explicit() {
                        return Err(Outside::new(
                            &format!(
                                "{}, as an argument of a call through a function value: a value of the \
                                 explicit memory domain does not cross a function boundary",
                                describe_type(&ty)
                            ),
                            arg.span,
                        ));
                    }
                    given.push(value.clone());
                    let boxed = if self.is_box(&value) {
                        value
                    } else {
                        self.boxed(&value, arg.span)
                    };
                    values.push(boxed);
                }
                (given, values)
            }
        };
        // The callee may change the elements of any list it receives, or of
        // a module-level list it reads.
        self.call_takes_lists(&given);
        Ok(self.compute_typed(
            "t",
            Op::DynCall {
                callee: callee.clone(),
                args: values,
                kwargs: Vec::new(),
            },
            Type::Dynamic,
            span,
        ))
    }

    /// The boxes of the arguments of a form of the class (AZ-0158): a box as
    /// it is, a scalar boxed, the null value its box; a value of the explicit
    /// domain crosses no boundary. `what` names the form in the refusal.
    fn class_arguments(
        &mut self,
        args: &[Expr],
        what: &str,
        script: &mut Script,
    ) -> Result<Vec<ValueId>, Outside> {
        let mut values = Vec::with_capacity(args.len());
        for arg in args {
            let value = self.element(arg, script)?;
            let ty = self.type_of(&value);
            if ty.is_explicit() {
                return Err(Outside::new(
                    &format!(
                        "{}, as an argument of {what}: a value of the explicit memory domain does \
                         not cross a function boundary",
                        describe_type(&ty)
                    ),
                    arg.span,
                ));
            }
            values.push(if self.is_box(&value) {
                value
            } else {
                self.boxed(&value, arg.span)
            });
        }
        Ok(values)
    }

    /// `K(args)`, a class of the file (AZ-0158): `instance.new` on the class
    /// box `class` with the boxes of the arguments; the constructor of the
    /// class runs through the body of R13, the instance first. The result is
    /// an instance the translation knows, of the class the box holds.
    fn instance_new(
        &mut self,
        class: &ValueId,
        name: &str,
        args: &[Expr],
        kwargs: &[(String, Expr)],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        if self.explicit {
            return Err(Outside::new(
                &managed_refusal(
                    &format!("`{name}(...)`, the construction of an instance"),
                    "instance",
                ),
                span,
            ));
        }
        // The constructor binds its arguments by its signature (AZ-0167):
        // `self` is the instance the service builds, which no default reads.
        // A class without one takes no keyword argument, as before.
        let args = match self
            .class_boxes
            .get(class)
            .and_then(|class| self.constructor(class))
        {
            Some((function, signature)) => {
                let callee =
                    defaults::Callee::constructed(&signature, &function, format!("`{name}`"));
                let mut evaluate =
                    |this: &mut Self, expr: &Expr, param: usize, script: &mut Script| {
                        let what = format!("the construction of an instance of `{name}`");
                        this.boxed_argument(expr, param, script, &callee, &what)
                            .map(|(_, value)| value)
                    };
                self.bound_values(&callee, args, kwargs, span, script, &mut evaluate)?
            }
            None => {
                if !kwargs.is_empty() {
                    return Err(Outside::new("a call with keyword arguments", span));
                }
                self.class_arguments(
                    args,
                    &format!("the construction of an instance of `{name}`"),
                    script,
                )?
            }
        };
        let instance = self.compute_typed(
            "t",
            Op::InstanceNew {
                class: class.clone(),
                args,
            },
            Type::Dynamic,
            span,
        );
        if let Some(class) = self.class_boxes.get(class) {
            self.instances.insert(instance.clone(), class.clone());
        }
        Ok(instance)
    }

    /// `K.m(args)` (AZ-0158): the object is a class of the file and `m` a
    /// method of the class or of one of its bases, so the method applies to
    /// the arguments as written, `self` first among them. The call is a call
    /// through the function value of the method, `dyn.call`: the existing
    /// forms, no new entry. `Ok(None)` when the object is no class the
    /// translation knows.
    fn class_method_call(
        &mut self,
        object: &Expr,
        field: &str,
        args: &[Expr],
        kwargs: &[(String, Expr)],
        span: Span,
        script: &mut Script,
    ) -> Result<Option<ValueId>, Outside> {
        let ExprKind::Name(name) = &object.node else {
            return Ok(None);
        };
        // A parameter or a local of the function that is no class box
        // shadows the class of the same name.
        let class = match self.env.get(name) {
            Some(value) => self.class_boxes.get(value).cloned(),
            None => self
                .module_binding(name)
                .filter(|binding| binding.collection == Some(Collection::Class))
                .and_then(|binding| binding.class),
        };
        let Some(class) = class else {
            return Ok(None);
        };
        let Some(function) = self
            .classes
            .and_then(|classes| classes.method(&class, field))
            .cloned()
        else {
            return Ok(None);
        };
        let callee = self.function_value(function.as_str(), span);
        let called = self.call_of_value(
            &callee,
            &format!("the method `{name}.{field}`"),
            args,
            kwargs,
            span,
            script,
        )?;
        Ok(Some(called))
    }

    /// `p.m(args)` and `self.m(args)` (AZ-0158): `instance.call` on an
    /// instance the translation knows, and on a box whose kind the IR does
    /// not state — R50 raises the error 19 for a kind that holds no such
    /// method. The class of `self` is unknown at compile time, an instance of
    /// the class or of a subclass, so no method call is resolved statically.
    /// A receiver the translation knows to hold no instance keeps the refusal
    /// of a call whose callee is not a name. `receiver` is the object of the
    /// call, when the call evaluated it already (AZ-0171): it is never
    /// evaluated twice.
    #[allow(clippy::too_many_arguments)]
    fn instance_call(
        &mut self,
        object: &Expr,
        receiver: Option<ValueId>,
        field: &str,
        args: &[Expr],
        kwargs: &[(String, Expr)],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        if !self.executable() {
            return Err(Outside::new("a call whose callee is not a name", span));
        }
        let instance = match receiver {
            Some(instance) => instance,
            None => self.expr(object, script)?,
        };
        if !self.instances.contains_key(&instance) && !self.unstated_box(&instance) {
            return Err(Outside::new("a call whose callee is not a name", span));
        }
        if self.explicit {
            return Err(Outside::new(
                &managed_refusal(
                    &format!("a call of the method `{field}` on an instance"),
                    "instance",
                ),
                span,
            ));
        }
        // The class of the instance is known and is not that of `self`, which
        // may be a subclass: the method the class names binds the arguments by
        // its signature (AZ-0167), and R50 receives the full positional list.
        // The value of `self` is the instance itself.
        let method = self
            .instances
            .get(&instance)
            .filter(|_| instance.as_str() != "self.p")
            .and_then(|class| {
                self.classes
                    .and_then(|classes| classes.method(class, field))
                    .map(|function| function.as_str().to_owned())
            })
            .and_then(|function| {
                self.signature_of(&function)
                    .map(|signature| (function, signature))
            });
        if let Some((function, signature)) = method {
            let callee = defaults::Callee::on(
                &signature,
                &function,
                format!("the method `{field}`"),
                instance.clone(),
            );
            let mut evaluate = |this: &mut Self, expr: &Expr, param: usize, script: &mut Script| {
                let what = format!("the call of the method `{field}`");
                this.boxed_argument(expr, param, script, &callee, &what)
                    .map(|(_, value)| value)
            };
            let args = self.bound_values(&callee, args, kwargs, span, script, &mut evaluate)?;
            return Ok(self.compute_typed(
                "t",
                Op::InstanceCall {
                    instance,
                    name: field.to_owned(),
                    args,
                },
                Type::Dynamic,
                span,
            ));
        }
        // A keyword argument is bound by the signature of a method alone: a
        // receiver whose method the translation does not know keeps the
        // refusal of a call whose callee is not a name.
        if !kwargs.is_empty() {
            return Err(Outside::new("a call whose callee is not a name", span));
        }
        let args =
            self.class_arguments(args, &format!("the call of the method `{field}`"), script)?;
        Ok(self.compute_typed(
            "t",
            Op::InstanceCall {
                instance,
                name: field.to_owned(),
                args,
            },
            Type::Dynamic,
            span,
        ))
    }

    /// A class declared at the top level of the file (AZ-0158):
    /// `%c = class.new @K, [%b]`, the base read as the local of the body,
    /// then the binding of the name of the class to its box;
    /// [`Self::store_module_binding`] gives the box to the module-level slot,
    /// which the lowering registers in the global table. A declaration the
    /// pre-scan refused is silent here: its refusal is a diagnostic of the
    /// file.
    fn class_declaration(
        &mut self,
        class: &ClassDef,
        span: Span,
        script: &mut Script,
    ) -> Result<(), Outside> {
        let Some(classes) = self.classes else {
            return Err(Outside::new(CLASS_IN_A_BLOCK, span));
        };
        if classes.class(&class.name).is_none() {
            return Ok(());
        }
        let base = match &class.base {
            Some(base) => Some(self.name(base, span, script)?),
            None => None,
        };
        let value = self.compute_typed(
            "c",
            Op::ClassNew {
                class: ClassName::from(class.name.as_str()),
                base,
            },
            Type::Dynamic,
            span,
        );
        self.class_boxes.insert(value.clone(), class.name.clone());
        self.store_module_binding(&class.name, &value, span);
        self.env.insert(class.name.clone(), value);
        script.local(&class.name, self.lines.position(span.start));
        Ok(())
    }

    /// A lambda (AZ-0066, slice 1), lifted into a function of the module
    /// named by the position of its arrow: its parameters are those of the
    /// lambda, and its body is the return of the expression. The value of the
    /// lambda is `fn.ref` of that function. A lambda that reads a parameter or
    /// a local of the enclosing function captures it: refused by name, since a
    /// function of the module receives `ctx` and its parameters only (T23;
    /// RUNTIME_ABI 4.4: `env` is zero). A parameter with a default value is
    /// admitted (AZ-0167): the default is evaluated by its helper
    /// (`translate/defaults.rs`), which takes as parameters the names of
    /// the enclosing function the default reads, as a capture of the lambda.
    ///
    /// A lambda written in a `finally` is translated on both paths of the
    /// `try` of the `finally` and lifted once: the path after the first
    /// builds its closure of the function the first lifted
    /// ([`Self::lift_once`], AZ-0182); when the two paths do not give its
    /// captures the same names of the same types, the lambda is refused by
    /// name at its position.
    ///
    /// The type of a parameter (AZ-0066, TYPES-23; the decision (395)):
    /// a parameter without annotation is `dynamic`, a box of any
    /// kind — the lifted function receives the box its call gives it, and the
    /// body translates each use of the parameter as it translates a value of
    /// unstated kind (an arithmetic operation unboxes it through R16, an
    /// index goes to the service by the kind of the box, a return gives the
    /// box as it is), so a predicate such as `x => x` filters a list of mixed
    /// kinds; a parameter without annotation that the body calls is a
    /// `function` value (`f => f(1)`), as for a named function. A parameter
    /// with an annotation has the type of its annotation
    /// when that names a kind the translation admits ([`lambda_parameter`]);
    /// another annotation is refused by name. A parameter without annotation
    /// of a named function stays `int` (D0025, [`check_signature`]).
    fn lambda(
        &mut self,
        params: &[AstParam],
        body: &Expr,
        span: Span,
        _script: &mut Script,
    ) -> Result<ValueId, Outside> {
        if self.explicit {
            return Err(Outside::new(
                &format!(
                    "a lambda inside a `mem explicit` function, which holds owners and references \
                     alone: the value of the lambda is a function whose call may put a managed \
                     object on the call path ({MEM_MANAGED})"
                ),
                span,
            ));
        }
        for param in params {
            if let Some(ty) = &param.ty
                && lambda_parameter(ty).is_none()
            {
                return Err(Outside::new(
                    &format!(
                        "a lambda whose parameter `{}` is annotated with a type other than `int`, \
                         `float`, `bool`, `str`, `list`, `dict` and `function`",
                        param.name
                    ),
                    span,
                ));
            }
        }
        // The capture (AZ-0066, slice 2): a name the body reads that is not a
        // parameter of the lambda and is a parameter or a local of the
        // enclosing function is captured by value, read where the arrow
        // stands. A name of a module-level binding, and an owner or a
        // reference of the explicit domain, are refused by name. A name the
        // enclosing function does not bind is left to the lifted function: a
        // function of the file resolves to its value, anything else is
        // refused there by name.
        let own: BTreeSet<&str> = params.iter().map(|param| param.name.as_str()).collect();
        let (mut read, called) = uses_of_expression(body);
        // The names the defaults read are captured too (AZ-0167): the helper
        // of a default takes them as parameters. In the module body they are
        // module-level bindings, which a helper reads through its slot.
        if !self.module_body {
            for default in params.iter().filter_map(|param| param.default.as_ref()) {
                read.extend(uses_of_expression(default).0);
            }
        }
        let mut captured: Vec<(String, ValueId)> = Vec::new();
        for name in &read {
            if own.contains(name.as_str()) {
                continue;
            }
            let Some(value) = self.env.get(name) else {
                continue;
            };
            if self.module_body {
                return Err(Outside::new(
                    &format!(
                        "a lambda that captures `{name}`, a module-level binding: a lambda may \
                         capture a parameter or a local of its enclosing function alone (the \
                         module-level bindings wait for a later slice)"
                    ),
                    span,
                ));
            }
            if self.is_explicit_local(name) || self.type_of(value).is_explicit() {
                return Err(Outside::new(
                    &format!(
                        "a lambda that captures `{name}`, an owner or a reference of the explicit \
                         memory domain: a value of that domain does not enter the environment of \
                         a closure"
                    ),
                    span,
                ));
            }
            captured.push((name.clone(), value.clone()));
        }
        // The lambda may run any number of times after its creation, and its
        // body may give a captured list to a call that changes its elements
        // (`x => f(ys)`): the elements of a captured list are no longer known
        // to the enclosing function ([`Self::value_given_away`]).
        for (_, value) in &captured {
            self.value_given_away(value);
        }
        let captured_values: Vec<ValueId> = captured
            .iter()
            .map(|(_, value)| {
                let ty = self.type_of(value);
                // A box (a `function` value is one) is captured as it is; a
                // scalar takes its box.
                if matches!(ty, Type::Dynamic | Type::Union(_) | Type::Function) {
                    value.clone()
                } else {
                    self.boxed(value, span)
                }
            })
            .collect();
        let capture_names: Vec<String> = captured.iter().map(|(name, _)| name).cloned().collect();
        let capture_types: Vec<(String, Type)> = captured
            .iter()
            .map(|(name, value)| (name.clone(), self.type_of(value)))
            .collect();
        let at = self.lines.loc(span.start);
        let name = format!("<lambda {}:{}>", at.line, at.column);
        // The lambda is lifted once: a lambda written in a `finally` is
        // translated on both paths of the `try` of the `finally`, and the
        // path after the first builds its closure of the function the first
        // lifted when it gives it the same names of the same types (AZ-0182;
        // [`Builder::lift_once`]).
        let lift = self
            .lift_once(lifted::Construct::Lambda, &name, &capture_types)
            .map_err(|refusal| Outside::new(&refusal, span))?;
        if lift {
            let def = FnDef {
                name: name.clone(),
                params: params.to_vec(),
                return_ty: None,
                body: vec![Spanned::new(StmtKind::Return(Some(body.clone())), span)],
                mem_explicit: None,
                is_async: false,
                contracts: Vec::new(),
            };
            // A parameter without annotation is a box of any kind (TYPES-23), or
            // a `function` value when the body calls it, as a parameter of a named
            // function the body calls is (check_signature); a parameter with an
            // annotation has the type of its annotation, which the loop above
            // proved admitted.
            let ir_params: Vec<Param> = params
                .iter()
                .map(|param| Param {
                    name: ValueId::new(format!("{}.p", param.name)),
                    ty: param.ty.as_ref().and_then(lambda_parameter).unwrap_or(
                        if called.contains(&param.name) {
                            Type::Function
                        } else {
                            Type::Dynamic
                        },
                    ),
                })
                .collect();
            // The signature of the lambda (AZ-0167): a call through its value binds
            // its arguments by it; the captures are those a default may read. The
            // path that lifts registers it; a path that follows builds the closure
            // of the same function.
            let signature = defaults::Signature::new(
                params,
                ir_params.iter().map(|param| param.ty.clone()),
                capture_types.clone(),
            );
            if let Some(classes) = self.classes {
                classes.note_lambda(&name, signature);
            }
            // The environment precedes the parameters of the lambda when it
            // captures; a lambda without captures keeps the form of slice 1.
            let environment = (!capture_names.is_empty()).then(|| {
                let env = Param {
                    name: ValueId::new(format!("{name}.env")),
                    ty: Type::Function,
                };
                // `translate_in` makes the environment the first parameter of the
                // lifted function once the lambda's own are bound.
                (env, capture_types.clone())
            });
            let callees = self.callees.clone();
            let dict_callees = self.dict_callees.clone();
            let translated = translate_in(
                &def,
                span,
                ir_params,
                &callees,
                self.results,
                self.provisional,
                self.lines,
                false,
                &dict_callees,
                // A lifted lambda declares no parameter of a dict domain and
                // reads the imports of its file (AZ-0121).
                &HashMap::new(),
                self.imports,
                self.units,
                // A lifted lambda reads the module-level bindings its enclosing
                // function reads (AZ-0149), and knows the classes of its file.
                self.module_bindings,
                environment,
                self.classes,
            )
            .map_err(|refusal| match refusal {
                Refusal::Outside(outside) => outside,
                Refusal::Ownership(_) => unreachable!("a lambda is never under the modifier"),
            })?;
            self.declarations.extend(translated.declarations);
            self.lambdas.extend(translated.lambdas);
            self.lambdas.push(translated.function);
        }
        // A lambda without captures is the value of its function (slice 1);
        // a lambda that captures creates its environment where it stands.
        let op = if capture_names.is_empty() {
            Op::FnRef {
                callee: FnName::new(name.clone()),
            }
        } else {
            Op::FnClosure {
                callee: FnName::new(name.clone()),
                captured: captured_values,
            }
        };
        let value = self.compute_typed("f", op, Type::Function, span);
        self.function_of.insert(value.clone(), name);
        Ok(value)
    }

    /// `xs.map(f)` and `xs.filter(f)` (AZ-0066, slice 1), `list.map(xs, f)`
    /// and `list.filter(xs, f)` (AZ-0121, slice 2): `list.map` or
    /// `list.filter` on a list the translation knows, with a callback that
    /// is a function value or a box; the result is a new list the translation
    /// knows, built by R38 once per element from left to right. A callback
    /// that is not a function value is boxed for the service, which refuses
    /// it before any element is read by the error 11, `` `int` is not
    /// callable ``: the text of the retired interpreter for `list.map([1],
    /// 5)`, kept for the two spellings.
    fn list_transform(
        &mut self,
        object: &Expr,
        callback: &Expr,
        filter: bool,
        form: &str,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        self.list_domain(&format!("`{form}` of a list"), span)?;
        let list = self.expr(object, script)?;
        if !self.is_list(&list) {
            return Err(Outside::new(
                &format!(
                    "a call of `{form}` on a value the translation does not know to be a list"
                ),
                object.span,
            ));
        }
        let callback_span = callback.span;
        let callback = self.expr(callback, script)?;
        let callback = if self.is_box(&callback) {
            callback
        } else {
            self.boxed(&callback, callback_span)
        };
        // The callback receives each element of the list: a list the list
        // holds may be changed by it (the captures of a lambda were given
        // away where it was created, [`Self::lambda`]); in the module body a
        // function of the file reads the module-level lists by their name.
        // The list itself is read by the service alone, which changes
        // nothing in it.
        if let Some(elements) = self.list_elements.get(&list).cloned() {
            for element in elements {
                self.forget_elements_of(&element);
            }
        }
        self.bindings_read_by_functions_taken();
        let op = if filter {
            Op::ListFilter { list, callback }
        } else {
            Op::ListMap { list, callback }
        };
        let value = self.compute_typed("t", op, Type::Dynamic, span);
        self.lists.insert(value.clone());
        Ok(value)
    }

    /// A call of the function `function` of the module `module` through a
    /// name an import bound (AZ-0121): the names of `math` ([`Self::math_call`])
    /// and those of `list` ([`Self::list_call`]). A keyword argument is
    /// refused by name, so that nothing is lowered wrongly.
    fn module_call(
        &mut self,
        module: &'static str,
        function: &str,
        args: &[Expr],
        no_keyword: bool,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        if !no_keyword {
            return Err(Outside::new("a call with keyword arguments", span));
        }
        match module {
            MATH => self.math_call(function, args, span, script),
            LIST => self.list_call(function, args, span, script),
            other => unreachable!("a module the native path knows: {other}"),
        }
    }

    /// A call of a name the module `module` does not hold: refused by name,
    /// with the names the module holds.
    fn unknown_module_name(module: &'static str, function: &str, span: Span) -> Outside {
        let names = names_of(module);
        Outside::new(
            &format!(
                "a call of `{function}` of the module `{module}`: `{function}` is not a name of the \
                 module; {} {}",
                quoted_list(names),
                verb_of(names.len())
            ),
            span,
        )
    }

    /// `math.sqrt(x)`, `m.sqrt(x)`, `sqrt(x)` and `root(x)` (AZ-0121, slice 1)
    /// are `fsqrt` on the `float` of `x`, an `int` converted with `i2f` as the
    /// compiled `+` converts an operand; `math.pi()`, `m.pi()` and `pi()` are
    /// the `const.float` of the constant. Another name of the module, another
    /// number of arguments and an operand of another type are refused by name.
    fn math_call(
        &mut self,
        function: &str,
        args: &[Expr],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        let module = MATH;
        match function {
            SQRT => {
                let [arg] = args else {
                    return Err(Outside::new(
                        &format!(
                            "a call of `{module}.{SQRT}` with {} argument{}, where the square root \
                             takes one",
                            args.len(),
                            if args.len() == 1 { "" } else { "s" }
                        ),
                        span,
                    ));
                };
                let value = self.expr(arg, script)?;
                let float = match self.type_of(&value) {
                    Type::Float => value,
                    Type::Int => self.compute(
                        "t",
                        Op::Unary {
                            op: IrUnaryOp::I2F,
                            operand: value,
                        },
                        span,
                    ),
                    ty => {
                        return Err(Outside::new(
                            &format!(
                                "`{module}.{SQRT}` of {}, where it takes an `int` or a `float`",
                                describe_type(&ty)
                            ),
                            arg.span,
                        ));
                    }
                };
                Ok(self.compute_typed(
                    "t",
                    Op::Unary {
                        op: IrUnaryOp::FSqrt,
                        operand: float,
                    },
                    Type::Float,
                    span,
                ))
            }
            PI => {
                if !args.is_empty() {
                    return Err(Outside::new(
                        &format!(
                            "a call of `{module}.{PI}` with {} argument{}, where it takes none",
                            args.len(),
                            if args.len() == 1 { "" } else { "s" }
                        ),
                        span,
                    ));
                }
                Ok(self.compute("k", Op::ConstFloat(std::f64::consts::PI), span))
            }
            other => Err(Self::unknown_module_name(module, other, span)),
        }
    }

    /// A call of the function `function` of the module `list` through a name
    /// an import bound (AZ-0121, slice 2): `list.map(xs, f)`,
    /// `list.filter(xs, f)`, `map(xs, f)` and `filter(xs, f)` are the forms
    /// of the method calls `xs.map(f)` and `xs.filter(f)`
    /// ([`Self::list_transform`]); `list.sum(xs)` and `sum(xs)` are the loop
    /// of [`Self::list_sum`]. Another number of arguments and another name of
    /// the module are refused by name.
    fn list_call(
        &mut self,
        function: &str,
        args: &[Expr],
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        if !self.executable() {
            return Err(Outside::new(
                &format!(
                    "a call of `{LIST}.{function}`: the functions of the module `list` are \
                     translated by the native entry alone"
                ),
                span,
            ));
        }
        let form = format!("{LIST}.{function}");
        match function {
            MAP | FILTER => {
                let [list, callback] = args else {
                    return Err(Outside::new(
                        &format!(
                            "a call of `{form}` with {} argument{}, where it takes two: the list, \
                             then the function",
                            args.len(),
                            if args.len() == 1 { "" } else { "s" }
                        ),
                        span,
                    ));
                };
                self.list_transform(list, callback, function == FILTER, &form, span, script)
            }
            SUM => {
                let [list] = args else {
                    return Err(Outside::new(
                        &format!(
                            "a call of `{form}` with {} argument{}, where it takes one: the list",
                            args.len(),
                            if args.len() == 1 { "" } else { "s" }
                        ),
                        span,
                    ));
                };
                self.list_sum(list, span, script)
            }
            other => Err(Self::unknown_module_name(LIST, other, span)),
        }
    }

    /// `list.sum(xs)` (AZ-0121, slice 2): the sum of the elements of a list
    /// the translation knows to hold numbers alone, as the loop of
    /// [`Self::sum_loop`]. An `int` list gives an `int` and a list with a
    /// `float` element a `float`, as the retired interpreter computed it
    /// from `0`; an empty list gives `0`. A list with an element that is not
    /// a number is refused by name, and so is a list whose elements the
    /// translation does not know: their sum waits for a service of the
    /// runtime, which alone raises the text of the interpreter
    /// (`list elements must be numbers`). The table of the elements follows
    /// the stores by index ([`Self::store_element`]) and the lists a callee
    /// may change ([`Self::value_given_away`]).
    fn list_sum(
        &mut self,
        object: &Expr,
        span: Span,
        script: &mut Script,
    ) -> Result<ValueId, Outside> {
        self.list_domain(&format!("`{LIST}.{SUM}` of a list"), span)?;
        let list = self.expr(object, script)?;
        if !self.is_list(&list) {
            return Err(Outside::new(
                &format!(
                    "a call of `{LIST}.{SUM}` on a value the translation does not know to be a list"
                ),
                object.span,
            ));
        }
        let Some(elements) = self.list_elements.get(&list).cloned() else {
            return Err(Outside::new(
                &format!(
                    "a call of `{LIST}.{SUM}` on a list whose elements the translation does not \
                     know: a parameter, a list a function returned, the result of `map`, a list \
                     stored into by an index that is not an integer literal naming one of its \
                     elements, or a list a call or a lambda received; the sum of such a list \
                     waits for its service in the runtime"
                ),
                object.span,
            ));
        };
        let mut float = false;
        for element in &elements {
            match self.type_of(element) {
                Type::Int => {}
                Type::Float => float = true,
                ty => {
                    return Err(Outside::new(
                        &format!(
                            "a call of `{LIST}.{SUM}` on a list whose element is {}, where the sum \
                             takes numbers",
                            describe_type(&ty)
                        ),
                        object.span,
                    ));
                }
            }
        }
        Ok(self.sum_loop(&list, float, span))
    }

    /// The loop of `list.sum` over `list`, whose every element the
    /// translation knows to be a number: the count is read once through R24,
    /// the header receives the index and the accumulator and decides
    /// `index < count`; the body reads the element through R25 and adds its
    /// number to the accumulator; the exit receives the sum. Without a
    /// `float` element the accumulator is an `int` and the addition the
    /// wrapping `+` of the language; with one it is a `float`, an `int`
    /// element being converted, the element dispatched on its kind byte
    /// (`kind.test`, 4.2). The sum starts at `0`, so an empty list gives
    /// `0`. Nothing of the loop is a name of the function.
    fn sum_loop(&mut self, list: &ValueId, float: bool, span: Span) -> ValueId {
        let ty = if float { Type::Float } else { Type::Int };
        let loc = self.lines.loc(span.start);
        let total = self.compute_typed("t", Op::ListLen { list: list.clone() }, Type::Int, span);
        let zero = if float {
            self.compute("k", Op::ConstFloat(0.0), span)
        } else {
            self.compute("k", Op::ConstInt(0), span)
        };
        let first = self.compute("k", Op::ConstInt(0), span);
        let head = self.fresh_label();
        let body = self.fresh_label();
        let exit = self.fresh_label();
        let index = self.fresh_value("k");
        self.types.insert(index.clone(), Type::Int);
        let accumulator = self.fresh_value("s");
        self.types.insert(accumulator.clone(), ty.clone());
        self.terminate(Terminator::Jump {
            target: head.clone(),
            args: vec![first, zero],
            loc,
        });
        self.start(head.clone());
        self.current.params = vec![
            Param {
                name: index.clone(),
                ty: Type::Int,
            },
            Param {
                name: accumulator.clone(),
                ty: ty.clone(),
            },
        ];
        let cond = self.compute_typed(
            "t",
            Op::Binary {
                op: BinaryOp::ILt,
                lhs: index.clone(),
                rhs: total,
            },
            Type::Bool,
            span,
        );
        self.terminate(Terminator::Br {
            cond,
            then_edge: Edge {
                target: body.clone(),
                args: Vec::new(),
            },
            else_edge: Edge {
                target: exit.clone(),
                args: vec![accumulator.clone()],
            },
            loc,
        });
        self.start(body.clone());
        let element = self.compute_typed(
            "t",
            Op::ListGet {
                list: list.clone(),
                index: index.clone(),
            },
            Type::Dynamic,
            span,
        );
        let number = if !float {
            self.compute_typed("unbox.", Op::Unbox { operand: element }, Type::Int, span)
        } else {
            // An `int` element is converted; a `float` one is read as it
            // is. The translation proved every element to be one of the two,
            // and R16 raises `expected float, got <kind>` if a proof failed.
            let is_int = self.compute_typed(
                "t",
                Op::KindTest {
                    operand: element.clone(),
                    kind: Kind::Int,
                },
                Type::Bool,
                span,
            );
            let as_float = self.fresh_label();
            let read = self.fresh_label();
            let join = self.fresh_label();
            self.terminate(Terminator::Br {
                cond: is_int,
                then_edge: Edge {
                    target: as_float.clone(),
                    args: Vec::new(),
                },
                else_edge: Edge {
                    target: read.clone(),
                    args: Vec::new(),
                },
                loc,
            });
            self.start(as_float.clone());
            let int = self.compute_typed(
                "unbox.",
                Op::Unbox {
                    operand: element.clone(),
                },
                Type::Int,
                span,
            );
            let converted = self.compute_typed(
                "t",
                Op::Unary {
                    op: IrUnaryOp::I2F,
                    operand: int,
                },
                Type::Float,
                span,
            );
            self.terminate(Terminator::Jump {
                target: join.clone(),
                args: vec![converted],
                loc,
            });
            self.start(read.clone());
            let float =
                self.compute_typed("unbox.", Op::Unbox { operand: element }, Type::Float, span);
            self.terminate(Terminator::Jump {
                target: join.clone(),
                args: vec![float],
                loc,
            });
            self.start(join.clone());
            let number = self.fresh_value("n");
            self.types.insert(number.clone(), Type::Float);
            self.current.params = vec![Param {
                name: number.clone(),
                ty: Type::Float,
            }];
            number
        };
        let added = self.compute_typed(
            "t",
            Op::Binary {
                op: if float {
                    BinaryOp::FAdd
                } else {
                    BinaryOp::IAdd
                },
                lhs: accumulator.clone(),
                rhs: number,
            },
            ty.clone(),
            span,
        );
        let one = self.compute("k", Op::ConstInt(1), span);
        let next = self.compute(
            "t",
            Op::Binary {
                op: BinaryOp::IAdd,
                lhs: index,
                rhs: one,
            },
            span,
        );
        self.terminate(Terminator::Jump {
            target: head.clone(),
            args: vec![next, added],
            loc,
        });
        self.start(exit.clone());
        let sum = self.fresh_value("s");
        self.types.insert(sum.clone(), ty.clone());
        self.current.params = vec![Param {
            name: sum.clone(),
            ty,
        }];
        sum
    }

    /// The arguments of `expr` when it is a call of the built-in `print`
    /// (T27, step 6): the callee is the name, no keyword argument is given,
    /// and no parameter or local of the function, no function of the file and
    /// no module-level binding binds the name. Such a call is the print
    /// service; a call that a binding of the name precedes is a call of that
    /// binding, which [`Builder::call`] decides: through its value when it
    /// holds a function, refused by name otherwise (BIND-7, inside a function
    /// as at the top level).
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
            && !self.is_function_of_file(name)
            && self.module_binding(name).is_none())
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
            Some(op) => self.compute("k", op, arg.span),
            None => self.expr(arg, script)?,
        };
        // An owner or a reference of the explicit domain is never boxed
        // (V12): the print is refused by name.
        let ty = self.type_of(&value);
        if ty.is_explicit() {
            return Err(Outside::new(
                &format!(
                    "{}, printed: the print service prints a box, and a value of the explicit \
                     memory domain never becomes one",
                    describe_type(&ty)
                ),
                arg.span,
            ));
        }
        let boxed = if self.is_box(&value) {
            value
        } else {
            self.boxed(&value, arg.span)
        };
        self.emit(None, None, Op::Print { operand: boxed }, expr.span);
        // Inside `mem explicit`, the print is a statement that may fail of
        // the ownership body: the analysis builds its error edge.
        if self.explicit {
            script.print(self.lines.position(expr.span.start));
        }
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
                // A value of a type the unary `-` takes no instruction for
                // (a function value, a bool, a str, none) is refused by name,
                // as `~` above refuses its own, and not by the verifier of
                // the Typed IR once the instruction is built (AZ-0163: the
                // reduced case `-true` of the fuzz target of the front end).
                let ty = self.type_of(&operand);
                if !matches!(ty, Type::Int | Type::Float) && !self.unknown.contains(&operand) {
                    return Err(Outside::new(
                        &format!("the unary operator `-` on {}", describe_type(&ty)),
                        span,
                    ));
                }
                // The unary `-` of a float value is `fneg` (slice R1d).
                let op = if self.executable() && ty == Type::Float {
                    IrUnaryOp::FNeg
                } else {
                    IrUnaryOp::INeg
                };
                Ok(self.compute("t", Op::Unary { op, operand }, span))
            }
            // The null value (AZ-0170, the decision (564)): the constant,
            // which the lowering gives as the box `AZVK_NONE`.
            ExprKind::None if self.executable() => {
                // A null inside a `mem explicit` function is refused by name,
                // as a list construct is: the explicit domain holds owners and
                // references alone.
                if self.explicit {
                    return Err(Outside::new(
                        &managed_refusal("the null value", "value of the managed heap"),
                        expr.span,
                    ));
                }
                Ok(self.compute("k", Op::ConstNone, expr.span))
            }
            // `a ?? b`: a null test and never a truthiness.
            ExprKind::NullCoalesce { left, right } if self.executable() => {
                self.null_coalesce(left, right, expr.span, script)
            }
            // `x is null` and `x is not null`, the literal at one side: a
            // `kind.test` on the kind. Any other `is` operand keeps R34.
            ExprKind::BinOp {
                left,
                op: op @ (BinOp::Is | BinOp::IsNot),
                right,
            } if self.executable()
                && matches!(right.node, ExprKind::None) != matches!(left.node, ExprKind::None) =>
            {
                self.null_test(*op, left, right, expr.span, script)
            }
            ExprKind::BinOp { left, op, right }
                if self.executable() && matches!(op, BinOp::And | BinOp::Or) =>
            {
                self.logical(*op, left, right, span, script)
            }
            // `k in d` and `k not in d` on a dict the translation knows
            // (AZ-0099, slice 4d): `dict.has`.
            ExprKind::BinOp {
                left,
                op: op @ (BinOp::In | BinOp::NotIn),
                right,
            } if self.executable() => self.membership(*op, left, right, span, script),
            // `a is b` and `a is not b` (AZ-0099, slice 4e): `dyn.binop` with
            // the code `AZOP_IS` or `AZOP_ISNOT` on the two boxes, which the
            // backend lowers through R34.
            ExprKind::BinOp {
                left,
                op: op @ (BinOp::Is | BinOp::IsNot),
                right,
            } if self.executable() => self.identity(*op, left, right, span, script),
            ExprKind::BinOp { left, op, right } => {
                let lhs = self.expr(left, script)?;
                let rhs = self.expr(right, script)?;
                let value = self.binary(*op, lhs, rhs, span)?;
                self.division_edge(*op, self.lines.position(span.start), script);
                Ok(value)
            }
            // `a..b` (AZ-0066): the integers from `a` to `b` included, a list
            // built at run time; both operands are evaluated before the walk.
            ExprKind::Range { start, end } if self.executable() => {
                let first = self.expr(start, script)?;
                let last = self.expr(end, script)?;
                self.walk(first, last, 1, true, span)
            }
            ExprKind::Call { .. } => self.call(expr, script),
            // `x |> f(args)` and `x |> f` (AZ-0121, slice 2; AZ-0166): the
            // left operand becomes the first argument of the call,
            // `xs |> list.map(f)` being `list.map(xs, f)` and `x |> f` being
            // `f(x)`. The call is translated as it stands, after its left
            // operand, so it is refused as that call is.
            ExprKind::Pipeline {
                input,
                callee,
                extra_args,
            } if self.executable() => self.pipeline(input, callee, extra_args, span, script),
            // A lambda without captures (AZ-0066, slice 1): a function of the
            // module, named through `fn.ref`.
            ExprKind::Lambda { params, body } if self.executable() => {
                self.lambda(params, body, span, script)
            }
            // A list literal (AZ-0099, slice 4b): the boxes of its elements,
            // then `list.new`, which builds the list on the managed heap.
            ExprKind::List(items) if self.executable() => self.list_literal(items, span, script),
            // A tuple literal (AZ-0159): the boxes of its elements, then
            // `tuple.new`, which builds the tuple once on the managed heap.
            ExprKind::Tuple(items) if self.executable() => self.tuple_literal(items, span, script),
            // A dict literal (AZ-0099, slice 4d): the boxes of its keys and of
            // its values, then `dict.new`.
            ExprKind::Dict(entries) if self.executable() => {
                self.dict_literal(entries, span, script)
            }
            // The read by an index or by a key, `xs[i]` or `d[k]`: `list.get`
            // or `dict.get`, by what the translation knows the object to be.
            ExprKind::Index { object, index } if self.executable() => {
                self.collection_index(object, index, span, script)
            }
            // The attribute of a dict as a key, `d.name` (AZ-0099, slice 4d):
            // `d["name"]` through `dict.get`; the attribute of an instance,
            // `p.name` (AZ-0158), through `instance.get`; on anything else
            // the field access stays outside the subset.
            ExprKind::Attr { object, field } if self.executable() => {
                // `math.sqrt` or `math.pi` as a value (AZ-0121): the native
                // path calls the names of a module and binds no value to
                // them.
                if let ExprKind::Name(object) = &object.node
                    && !self.env.contains_key(object)
                    && let Some(Imported::Module(module)) = self.imports.get(object.as_str())
                {
                    return Err(Outside::new(
                        &format!(
                            "`{object}.{field}`, an attribute of the module `{module}`: the native \
                             path calls its names ({}) and gives no value to a module or to its \
                             functions",
                            module_calls(module, object.as_str())
                        ),
                        span,
                    ));
                }
                // The same through a module binding of a unit of the program
                // (AZ-0306).
                if let ExprKind::Name(object) = &object.node
                    && !self.env.contains_key(object)
                    && let Some(unit) = self.unit_module(object.as_str())
                {
                    return Err(self.unit_attribute(unit, object.as_str(), field, span));
                }
                self.attribute(object, field, span, script)
            }
            ExprKind::Slice {
                object,
                start,
                end,
                step,
            } => {
                // A slice of a `str` literal with literal bounds cannot fail
                // and costs one `const.str` (LANGUAGE_TRANSFORM, section 3).
                // Every other slice of the native entry is the slice of a
                // list (AZ-0066), a new list built at run time; the other
                // slices and the slices of the verification stay outside the
                // fragment, with the refusal of today.
                match fold_str_slice(object, start.as_deref(), end.as_deref(), step.as_deref()) {
                    Some(text) => Ok(self.compute("k", Op::ConstStr(text), span)),
                    // A tuple does not support slicing (AZ-0159): refused by
                    // name before the object is evaluated.
                    None if self.executable() && self.is_tuple(object) => {
                        Err(Outside::new("a slice of a tuple", object.span))
                    }
                    None if self.executable() => {
                        // A slice of a string the translation knows is
                        // `str.slice` (AZ-0164); anything else is a list.
                        let value = self.expr(object, script)?;
                        if self.is_string(&value) || self.type_of(&value) == Type::Str {
                            self.string_slice(
                                &value,
                                start.as_deref(),
                                end.as_deref(),
                                step.as_deref(),
                                span,
                                script,
                            )
                        } else {
                            self.list_slice_value(
                                object,
                                value,
                                start.as_deref(),
                                end.as_deref(),
                                step.as_deref(),
                                span,
                                script,
                            )
                        }
                    }
                    None => Err(Outside::new(&describe_expr(expr), span)),
                }
            }
            // `*o` or `*r` (AZ-0145, section 1.4): a read of the element of an
            // owner, directly, or through a reference. The operand is the name
            // of an owner or of a reference local; the read is a use of that
            // local in the facts, through which the analysis places the
            // release after the last use. The read raises nothing.
            ExprKind::Deref(inner) if self.executable() => {
                if !self.explicit {
                    return Err(mem_exit(describe_explicit_expr(expr), span));
                }
                let ExprKind::Name(name) = &inner.node else {
                    return Err(Outside::new(
                        "`*p` where `p` is not the name of an owner or of a reference",
                        inner.span,
                    ));
                };
                let pointer = if self.is_owner(name) {
                    self.owner_value(name, inner.span, script)?
                } else if self.references.contains(name) {
                    self.name(name, inner.span, script)?
                } else {
                    return Err(Outside::new(
                        &format!(
                            "`*{name}`, where `{name}` is neither an owner nor a reference of the explicit memory domain"
                        ),
                        inner.span,
                    ));
                };
                let element = match self.type_of(&pointer) {
                    Type::Own { element, .. } | Type::Ref { element } => *element,
                    _ => unreachable!("a reference local holds a reference"),
                };
                Ok(self.compute_typed("t", Op::MemBlockRead { pointer }, element, span))
            }
            // A borrow and an allocation are written only as the value that
            // binds a reference local or initializes an owner (D-W1); the
            // statement decides them.
            ExprKind::Borrow { .. } | ExprKind::Alloc { .. } if self.executable() => {
                Err(if self.explicit {
                    Outside::new(
                        &format!(
                            "{}, outside the binding of a reference local (`let r = &o`) or the initialization of an owner",
                            describe_explicit_expr(expr)
                        ),
                        span,
                    )
                } else {
                    mem_exit(describe_explicit_expr(expr), span)
                })
            }
            // An interpolated string (AZ-0161): built at run time from its
            // parts, in `translate/interpolation.rs`.
            ExprKind::InterpStr(parts) if self.executable() => {
                self.interpolation(parts, span, script)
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
    /// A call of a function of the file, which may fail: the analysis
    /// derives from it the edge of the error block and the ladder that
    /// releases there every owner held across the call (AZ-0145). The
    /// arguments are the names of the locals the call reads; an argument
    /// of another form has its reads recorded before the call.
    Call {
        callee: String,
        arguments: Vec<String>,
        at: Position,
    },
    // The forms of the explicit domain (AZ-0145, section 1.4, item 3),
    // replayed through the builder of `azro-ownership`.
    /// `own o`: an owner declared, not initialized.
    Owner {
        name: String,
        at: Position,
    },
    /// `own o = alloc T(v)` or `o = alloc T(v)`: the owner receives a block
    /// through R20, which may fail: the analysis derives from the statement
    /// an error edge to the block of error handling, where the ladder
    /// releases every owner held across the allocation (AZ-0145, the error
    /// edges of an allocation). On that edge the owner itself holds no
    /// value: its old one is released before the service is called.
    Init {
        name: String,
        at: Position,
    },
    /// A call of the print service (R3) inside a `mem explicit` function,
    /// which may fail: like a call that may fail, it gives the analysis an
    /// error edge to the block of error handling and the ladder that
    /// releases there every owner held across the print (AZ-0145, the error
    /// edges of a print). The service reads no local of the ownership body.
    Print {
        at: Position,
    },
    /// A division or a modulo inside a `mem explicit` function, which may
    /// fail on a divisor of zero: the integer true division, the integer floor
    /// division and modulo (R5 and R6) and the float division, floor division
    /// and modulo test their divisor and raise. Like a call that may fail, it
    /// gives the analysis an error edge to the block of error handling and the
    /// ladder that releases there every owner held across it (AZ-0145, rule
    /// 8; V2 of the review VERIFY-57). The operands were read before, so the
    /// service reads no local of the ownership body.
    Division {
        at: Position,
    },
    /// `let r = &o` or `let s = r`: a reference local declared.
    RefLocal {
        name: String,
        at: Position,
    },
    /// `r = &o`: the shared borrow of the owner.
    Borrow {
        result: String,
        place: String,
        at: Position,
    },
    /// `release(o)`.
    Release {
        name: String,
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

    fn call(&mut self, callee: &str, arguments: Vec<String>, at: Position) {
        self.events.push(Event::Call {
            callee: callee.to_owned(),
            arguments,
            at,
        });
    }

    fn owner(&mut self, name: &str, at: Position) {
        self.events.push(Event::Owner {
            name: name.to_owned(),
            at,
        });
    }

    fn init(&mut self, name: &str, at: Position) {
        self.events.push(Event::Init {
            name: name.to_owned(),
            at,
        });
    }

    fn print(&mut self, at: Position) {
        self.events.push(Event::Print { at });
    }

    fn divide(&mut self, at: Position) {
        self.events.push(Event::Division { at });
    }

    fn ref_local(&mut self, name: &str, at: Position) {
        self.events.push(Event::RefLocal {
            name: name.to_owned(),
            at,
        });
    }

    fn borrow(&mut self, result: &str, place: &str, at: Position) {
        self.events.push(Event::Borrow {
            result: result.to_owned(),
            place: place.to_owned(),
            at,
        });
    }

    fn release(&mut self, name: &str, at: Position) {
        self.events.push(Event::Release {
            name: name.to_owned(),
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
            // A call of a function of the file may fail: its statement
            // carries the error edge of the CFG to the block of error
            // handling, where the ladder releases the owners held across
            // it. Each argument named is read by the call (`Argument::Read`:
            // an owner or a reference is no argument, rule 4).
            Event::Call {
                callee,
                arguments,
                at,
            } => {
                let arguments = arguments
                    .iter()
                    .map(|name| Argument::Read(place(local_id(locals, name))))
                    .collect();
                builder.call(callee, arguments, true, *at);
            }
            // The explicit domain: an owner is a local of pure memory, its
            // initialization an `Init`, a reference a shared reference local.
            // A read of the owner itself (`*o`) is a `Read` of the local, as
            // a use through a reference is a `Read` of the reference.
            Event::Owner { name, at } => {
                let id = builder.local(name, LocalKind::Owner, *at);
                locals.borrow_mut().insert(name.clone(), id);
            }
            // The allocation through R20 may fail: its statement carries
            // the error edge of the CFG to the block of error handling.
            Event::Init { name, at } => {
                let id = local_id(locals, name);
                builder.raising_init(place(id), *at);
            }
            // The print service may fail (R3): the same error edge as a call
            // that may fail, and no argument.
            Event::Print { at } => {
                builder.call("print", Vec::new(), true, *at);
            }
            // A division or a modulo may fail on a divisor of zero: the same
            // error edge as a call that may fail, and no argument.
            Event::Division { at } => {
                builder.call("division", Vec::new(), true, *at);
            }
            Event::RefLocal { name, at } => {
                let id = builder.local(name, LocalKind::SharedRef, *at);
                locals.borrow_mut().insert(name.clone(), id);
            }
            Event::Borrow {
                result,
                place: owner,
                at,
            } => {
                let result = local_id(locals, result);
                let owner = local_id(locals, owner);
                builder.shared_borrow(result, place(owner), *at);
            }
            Event::Release { name, at } => {
                let id = local_id(locals, name);
                builder.release(place(id), *at);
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
                // The else arm replays with the names the `if` started with
                // (AZ-0140; F1 of VERIFY-55): a merge nested in it (an
                // `elif`) otherwise found the local the then arm declared,
                // wrote into it instead of declaring its own, and the move
                // checker refused the program. The names the arms declare
                // alone are declared again by the merge below. Each arm
                // restores them (F4 of VERIFY-58): the replay no longer
                // depends on the order the builder runs the two arms in.
                builder.if_else(
                    condition,
                    *at,
                    |builder| {
                        *locals.borrow_mut() = saved.clone();
                        replay(builder, locals, then)
                    },
                    |builder| {
                        *locals.borrow_mut() = saved.clone();
                        replay(builder, locals, otherwise)
                    },
                );
                *locals.borrow_mut() = saved;
                for name in merged {
                    // The lookup ends before the declaration of a name the
                    // arms defined alone: a second borrow of the map under
                    // the first one panics.
                    let existing = locals.borrow().get(name).copied();
                    match existing {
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
