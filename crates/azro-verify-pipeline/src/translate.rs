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

use azro_ast::{ContractKind, ExprKind, FnDef, Span, TypeExpr};
use azro_ir::{
    BinaryOp, Block, ClassDesc, FnName, Function, Instruction, Label, Op, Param, Terminator, Type,
    UnaryOp as IrUnaryOp, ValueId,
};
use azro_ownership::{Body, Position};

use crate::Outside;
use crate::lines::Lines;
use file_imports::FileImports;
pub use file_imports::mangle_function;

use list_slice::slice_bounds;

use instances::CLASS_IN_A_BLOCK;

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

mod calls;
mod classes;
mod collections;
mod conditions;
mod conversions;
mod defaults;
mod describe;
mod destructure;
mod destructure_count;
mod explicit;
mod expressions;
pub(crate) mod file_imports;
mod imports;
mod instances;
mod interpolation;
mod lambda;
mod leaving;
mod lifted;
mod list_slice;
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
}

impl<'a> Builder<'a> {}
