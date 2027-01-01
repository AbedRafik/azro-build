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

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use azro_ast::{
    BinOp, ClassDef, ContractKind, DestructPattern, Expr, ExprKind, FnDef, Param as AstParam, Span,
    Spanned, StmtKind, TypeExpr,
};
use azro_ir::{
    BinaryOp, Block, ClassDesc, ClassName, Edge, FnName, Function, Instruction, Kind, Label, Op,
    OperatorCode, Param, Terminator, Type, UnaryOp as IrUnaryOp, ValueId,
};
use azro_ownership::{Body, Position};

use crate::Outside;
use crate::lines::Lines;
use file_imports::FileImports;
pub use file_imports::mangle_function;

use expressions::{int_literal, str_literal, union_of};
pub use module_bindings::{Collection, ModuleBinding, module_slot};

use loops::Loop;
use statements::{Header, Rest, Then};

pub(crate) use explicit::MEM_MANAGED;
use explicit::{
    MEM_EXIT, managed_binding_refusal, managed_boxed_call, managed_path_refusal, managed_refusal,
    mem_exit, mem_managed,
};
use script::{Script, ownership_body};

use describe::{
    describe_explicit_expr, describe_type, explicit_statement, explicit_type, type_text,
};
pub use describe::{describe_expr, describe_stmt};
use names::{assigned_in, bindings_of, uses_of, uses_of_expression};

pub use imports::{BoundImports, Imported, imported, is_known_module};
use imports::{
    FILTER, FLOAT_CONVERSION, INT_CONVERSION, LEN, LIST, MAP, MATH, PI, PRINT, RANGE, RELEASE,
    SQRT, STR_CONVERSION, SUM, TYPE_NAME, is_range, module_calls, names_of, quoted_list, verb_of,
};
pub use top_level::{
    EXPORT_KIND, EXPORT_OF_IMPORT, EXPORT_UNKNOWN, ExportNames, describe_export_at,
    describe_import_at, describe_top_level, describe_top_level_at, describe_unit_import_at,
};

pub use classes::{Classes, LiftedMethod};
use signature::lambda_parameter;
pub use signature::{check_signature, implicit_parameters, stub};

mod classes;
mod conditions;
mod conversions;
mod defaults;
mod describe;
mod destructure_count;
mod explicit;
mod expressions;
pub(crate) mod file_imports;
mod imports;
mod interpolation;
mod leaving;
mod lifted;
mod loops;
mod match_statement;
mod module_bindings;
mod names;
mod nested_function;
mod nullable;
mod pipeline;
mod raise_text;
mod script;
mod signature;
mod slice_step;
mod statements;
mod string_paths;
mod strings;
mod top_level;
mod try_statement;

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

/// The refusal of a class declared inside a block of the top level of a file
/// (AZ-0158): a class is declared at the top level alone, where the pre-scan
/// of the file reads it before anything translates.
const CLASS_IN_A_BLOCK: &str = "a class definition inside a block of the top level: a class is \
                                declared at the top level of the file alone";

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

    /// The point the next instruction of the open block has.
    fn point(&self) -> crate::IrPoint {
        crate::IrPoint {
            block: self.current.label.as_str().to_owned(),
            index: self.current.instrs.len(),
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

    /// Whether the module-level binding `name` holds a string, as
    /// [`ModuleBinding::holds_string`] states it: [`Self::module_load`] records
    /// the box of the binding among the loaded strings, and [`Self::for_list`]
    /// takes the loop over its characters.
    fn module_binding_is_string(&self, name: &str) -> bool {
        self.module_binding(name)
            .is_some_and(|binding| binding.holds_string())
    }
}

impl<'a> Builder<'a> {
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
}
