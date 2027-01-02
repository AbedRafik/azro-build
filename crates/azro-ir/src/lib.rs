//! The Azro Typed IR, slice 0: the structures of sections 3 to 5 of
//! `docs/architecture/TYPED_IR.md` (third version).
//!
//! The IR names Azro types (`int`, `float`) and never LLVM types. The
//! "Lowering" column of the instruction tables of section 4 documents the
//! backend and is not modelled: no structure of this crate carries an LLVM
//! type, an LLVM instruction name or an Inkwell name.
//!
//! The textual form of section 6.1 is printed by [`printer`]. A [`Block`] is
//! a list of [`Instruction`]s followed by exactly one [`Terminator`]. The
//! invariants V1 to V10 of section 7 are checked by
//! [`verify::verify_module`]. The managed instructions, and the functions
//! that put a managed object on the call path of their caller, are named by
//! [`managed`], for the translation and the lowering together.

use std::fmt;

macro_rules! identifiers {
    ($($(#[$doc:meta])* $name:ident, $sigil:literal;)*) => {
        $(
            $(#[$doc])*
            #[derive(Debug, Clone, PartialEq, Eq, Hash)]
            pub struct $name(String);

            impl $name {
                /// Creates the identifier from its name, written without its sigil.
                pub const fn new(name: String) -> Self {
                    Self(name)
                }

                /// The name of the identifier, without its sigil.
                pub fn as_str(&self) -> &str {
                    &self.0
                }
            }

            impl From<&str> for $name {
                fn from(name: &str) -> Self {
                    Self(name.to_owned())
                }
            }

            impl From<String> for $name {
                fn from(name: String) -> Self {
                    Self(name)
                }
            }

            impl fmt::Display for $name {
                fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                    write!(f, "{}{}", $sigil, self.0)
                }
            }
        )*
    };
}

identifiers! {
    /// A value `%name`: defined by one instruction, or a parameter of a block.
    ValueId, "%";
    /// A slot `$name`: a storage slot that holds a box.
    SlotId, "$";
    /// A block label, written without a sigil.
    Label, "";
    /// A function name `@name`.
    FnName, "@";
    /// A class name `@name`: the class a `class.new` creates, as the textual
    /// form writes it (AZ-0158).
    ClassName, "@";
}

macro_rules! named_codes {
    (
        $(#[$doc:meta])*
        pub enum $name:ident {
            $($variant:ident => $text:literal),* $(,)?
        }
    ) => {
        $(#[$doc])*
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
        pub enum $name {
            $($variant),*
        }

        impl $name {
            /// The ABI name of the code.
            pub const fn as_str(self) -> &'static str {
                match self {
                    $(Self::$variant => $text),*
                }
            }
        }

        impl fmt::Display for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str(self.as_str())
            }
        }
    };
}

named_codes! {
    /// The kind of a box (section 3): the `AZVK_*` names of the kind table of
    /// `RUNTIME_ABI.md`. Slice 0 produces `Int`, `Float`, `Bool`, `StrStatic`,
    /// `None`, `Function` and `NativeFunction`. `Invalid` is what a slot holds
    /// before its binding is defined. The list and dict kinds come with the
    /// collections (AZ-0099), `Class` and `Instance` with the class (AZ-0158):
    /// a `class.new` result is a box `AZVK_CLASS` and an `instance.new` result
    /// a box `AZVK_INSTANCE`, as [`kinds::produced_kind`] states it. `Tuple`
    /// and `Ref` are reserved and never produced.
    pub enum Kind {
        Invalid => "AZVK_INVALID",
        Int => "AZVK_INT",
        Float => "AZVK_FLOAT",
        Bool => "AZVK_BOOL",
        StrStatic => "AZVK_STR_STATIC",
        None => "AZVK_NONE",
        List => "AZVK_LIST",
        Dict => "AZVK_DICT",
        Tuple => "AZVK_TUPLE",
        Function => "AZVK_FUNCTION",
        NativeFunction => "AZVK_NATIVE_FUNCTION",
        Class => "AZVK_CLASS",
        Instance => "AZVK_INSTANCE",
        Ref => "AZVK_REF",
        Str => "AZVK_STR",
    }
}

named_codes! {
    /// An operator code, the `AZOP_*` names of `RUNTIME_ABI.md`: the operand
    /// `O` of `dyn.binop`, `dyn.unop` and `raise.type`.
    pub enum OperatorCode {
        Add => "AZOP_ADD",
        Sub => "AZOP_SUB",
        Mul => "AZOP_MUL",
        Div => "AZOP_DIV",
        FloorDiv => "AZOP_FLOORDIV",
        Mod => "AZOP_MOD",
        Pow => "AZOP_POW",
        BitAnd => "AZOP_BITAND",
        BitOr => "AZOP_BITOR",
        BitXor => "AZOP_BITXOR",
        Shl => "AZOP_SHL",
        Shr => "AZOP_SHR",
        Eq => "AZOP_EQ",
        Ne => "AZOP_NE",
        Lt => "AZOP_LT",
        Le => "AZOP_LE",
        Gt => "AZOP_GT",
        Ge => "AZOP_GE",
        In => "AZOP_IN",
        NotIn => "AZOP_NOTIN",
        Is => "AZOP_IS",
        IsNot => "AZOP_ISNOT",
        Neg => "AZOP_NEG",
        BitNot => "AZOP_BITNOT",
        Not => "AZOP_NOT",
    }
}

impl OperatorCode {
    /// Whether the code compares its two operands: `AZOP_EQ` to `AZOP_GE`,
    /// `AZOP_IN`, `AZOP_NOTIN`, `AZOP_IS` and `AZOP_ISNOT`. A `dyn.binop`
    /// with one of these codes gives a `bool` (the row of 4.11 as the slice
    /// 4e of AZ-0099 amends it), where a code of arithmetic gives a box.
    #[must_use]
    pub const fn is_comparison(self) -> bool {
        matches!(
            self,
            Self::Eq
                | Self::Ne
                | Self::Lt
                | Self::Le
                | Self::Gt
                | Self::Ge
                | Self::In
                | Self::NotIn
                | Self::Is
                | Self::IsNot
        )
    }
}

named_codes! {
    /// An error code, the `AZ_ERR_*` names of `RUNTIME_ABI.md`: the code `C`
    /// of a `raise` terminator. `Attribute` is the code 19 of a missing
    /// attribute (AZ-0158; the decision (450)): the services R48, R49 and
    /// R50 raise it on the error edge of an instance form, and no terminator
    /// of the IR carries it.
    pub enum ErrorCode {
        DivByZero => "AZ_ERR_DIV_BY_ZERO",
        IntDivOverflow => "AZ_ERR_INT_DIV_OVERFLOW",
        ModByZero => "AZ_ERR_MOD_BY_ZERO",
        IntModOverflow => "AZ_ERR_INT_MOD_OVERFLOW",
        StackOverflow => "AZ_ERR_STACK_OVERFLOW",
        Output => "AZ_ERR_OUTPUT",
        Internal => "AZ_ERR_INTERNAL",
        Type => "AZ_ERR_TYPE",
        Value => "AZ_ERR_VALUE",
        UndefinedName => "AZ_ERR_UNDEFINED_NAME",
        NotCallable => "AZ_ERR_NOT_CALLABLE",
        WrongArgCount => "AZ_ERR_WRONG_ARG_COUNT",
        SizeLimit => "AZ_ERR_SIZE_LIMIT",
        Unsupported => "AZ_ERR_UNSUPPORTED",
        OutOfMemory => "AZ_ERR_OUT_OF_MEMORY",
        Attribute => "AZ_ERR_ATTRIBUTE",
    }
}

/// The host allocator of the explicit domain, the only one of the first
/// slice (`RUNTIME_ABI.md`, R20): `0`.
pub const ALLOCATOR_GLOBAL: i32 = 0;

/// The alignment of every explicit block of the first slice: the natural
/// alignment of `int` and `float`, the two element types it admits.
pub const BLOCK_ALIGN: u32 = 8;

/// A source location `@line:column`, with a 1-based line and column: the
/// position of the one source token that section 4.13 assigns to the family of
/// the instruction.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct SourceLoc {
    /// The line, from 1.
    pub line: u32,
    /// The column, from 1.
    pub column: u32,
}

impl SourceLoc {
    /// Creates the location `@line:column`.
    pub const fn new(line: u32, column: u32) -> Self {
        Self { line, column }
    }
}

impl fmt::Display for SourceLoc {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "@{}:{}", self.line, self.column)
    }
}

/// An IR type (section 3). `error` and `never` are analysis types, no
/// instruction produces a value of either, so they are not IR types here.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum Type {
    /// `int`: the 64-bit signed integer.
    Int,
    /// `float`: the IEEE-754 binary64 number.
    Float,
    /// `bool`.
    Bool,
    /// `str`: static UTF-8 bytes.
    Str,
    /// `none`: the single null value.
    None,
    /// `function`.
    Function,
    /// `union(m1, m2, ...)`: one to four members, in the table order.
    Union(Vec<Type>),
    /// `dynamic`: a box of any kind.
    Dynamic,
    /// `own<T, A>`: the address of an owned block of the explicit domain that
    /// holds one `T`, placed at a multiple of `A`. The value is one word; the
    /// owner of a block releases it exactly once (AZ-0145, slice 1). `T` is
    /// `int` or `float`: an element type with a release at any depth is
    /// refused by the verifier (V11).
    Own { element: Box<Type>, align: u32 },
    /// `ref<T>`: a shared reference into an owner of a `T`, the address of its
    /// block. It holds no value and releases nothing (AZ-0145, slice 1).
    Ref { element: Box<Type> },
}

impl Type {
    /// The element type of an `own<T, A>` or a `ref<T>`.
    pub fn element(&self) -> Option<&Type> {
        match self {
            Type::Own { element, .. } | Type::Ref { element } => Some(element),
            _ => None,
        }
    }

    /// Whether the type is an owner or a reference of the explicit domain: a
    /// value that does not cross a function boundary and never reaches a box
    /// (V12).
    pub fn is_explicit(&self) -> bool {
        matches!(self, Type::Own { .. } | Type::Ref { .. })
    }
}

impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Int => f.write_str("int"),
            Self::Float => f.write_str("float"),
            Self::Bool => f.write_str("bool"),
            Self::Str => f.write_str("str"),
            Self::None => f.write_str("none"),
            Self::Function => f.write_str("function"),
            Self::Union(members) => write!(
                f,
                "union({})",
                members
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join(", ")
            ),
            Self::Dynamic => f.write_str("dynamic"),
            Self::Own { element, align } => write!(f, "own<{element}, {align}>"),
            Self::Ref { element } => write!(f, "ref<{element}>"),
        }
    }
}

/// A parameter `%name: T` of a function or of a block.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct Param {
    /// The value the parameter defines.
    pub name: ValueId,
    /// The type of the parameter.
    pub ty: Type,
}

/// A keyword argument `name = %value` of a `dyn.call`.
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub struct KwArg {
    /// The name of the parameter.
    pub name: String,
    /// The value passed.
    pub value: ValueId,
}

/// A slot declaration `$name = slot dynamic`, in a function or in a module
/// (table 4.3). A slot always holds a box, so it has no other type.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SlotDecl {
    /// The slot.
    pub name: SlotId,
    /// A comment written after the declaration, on the same line.
    pub comment: Option<String>,
}

/// An edge to a block: its label and the arguments passed to the parameters
/// of the block.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Edge {
    /// The label of the target block.
    pub target: Label,
    /// One argument per parameter of the target block.
    pub args: Vec<ValueId>,
}

/// One instruction of a block, `[ %r = ] opname { operand } [ -> T ] @l:c`.
#[derive(Debug, Clone, PartialEq)]
pub struct Instruction {
    /// The value the instruction defines, when its row has a result.
    pub result: Option<ValueId>,
    /// The result type written after `->`. The printer writes `-> T` exactly
    /// when this is `Some`. A row whose table writes no `-> T` leaves it
    /// `None`: its result type is the one fixed by the row.
    pub ty: Option<Type>,
    /// The operation and its operands.
    pub op: Op,
    /// The source location of the instruction.
    pub loc: SourceLoc,
}

/// The operation of an [`Instruction`] and its operands: the rows of the
/// tables 4.1 to 4.11.
#[derive(Debug, Clone, PartialEq)]
pub enum Op {
    /// `const.int N` (4.1).
    ConstInt(i64),
    /// `const.float X` (4.1).
    ConstFloat(f64),
    /// `const.bool true` or `false` (4.1).
    ConstBool(bool),
    /// `const.str "bytes"` (4.1).
    ConstStr(String),
    /// `const.none` (4.1).
    ConstNone,
    /// `box %a -> T`, with `T` in [`Instruction::ty`] (4.2).
    Box { operand: ValueId },
    /// `unbox %a -> M`, with `M` in [`Instruction::ty`] (4.2).
    Unbox { operand: ValueId },
    /// `kind.test %a, K -> bool` (4.2).
    KindTest { operand: ValueId, kind: Kind },
    /// `store.box $s, %v` (4.3).
    StoreBox { slot: SlotId, operand: ValueId },
    /// `load.global $s -> dynamic` (4.3).
    LoadGlobal { slot: SlotId },
    /// `load.local $s, "x", [$m] -> dynamic`: `module_slot` is the optional
    /// `$m` (4.3).
    LoadLocal {
        slot: SlotId,
        name: String,
        module_slot: Option<SlotId>,
    },
    /// `truthy %a -> bool` (4.4).
    Truthy { operand: ValueId },
    /// `dyn.truthy %a -> bool` (4.4).
    DynTruthy { operand: ValueId },
    /// A unary operation of 4.5, 4.6 or 4.7: `ineg`, `bnot`, `i2f`, `b2i`,
    /// `fneg`, `fsqrt`.
    Unary { op: UnaryOp, operand: ValueId },
    /// A binary operation of 4.5 to 4.8.
    Binary {
        op: BinaryOp,
        lhs: ValueId,
        rhs: ValueId,
    },
    /// `call @f(%a, ...) -> T`, with `T` in [`Instruction::ty`] (4.10). With a
    /// catch target, `call @f(%a, ...) -> T catch c` (AZ-0157): the error of
    /// the call goes to the block `c` of the same function and stays pending
    /// there, where `err.code` reads its code or `err.take` takes its text;
    /// the lowering branches to `c` instead of `err`. Such a call is no
    /// raising instruction for the error block (V6); a call without a target
    /// raises.
    Call {
        callee: FnName,
        args: Vec<ValueId>,
        catch: Option<Label>,
    },
    /// `dyn.call %f, [%a, ...], [k = %v, ...] -> dynamic` (4.10).
    DynCall {
        callee: ValueId,
        args: Vec<ValueId>,
        kwargs: Vec<KwArg>,
    },
    /// `print %v` (4.10).
    Print { operand: ValueId },
    /// `dyn.binop O %a, %b -> dynamic` (4.11).
    DynBinop {
        op: OperatorCode,
        lhs: ValueId,
        rhs: ValueId,
    },
    /// `dyn.unop O %a -> dynamic` (4.11).
    DynUnop { op: OperatorCode, operand: ValueId },
    /// `mem.block.alloc %v, align A -> own<T, A>`: the explicit domain
    /// allocates a block of one `T` through the host allocator (R20), stores
    /// `v` into it and gives its owner. The element type is the written result
    /// type; `A` is a power of two of at least 8 (V11). Raises: the error
    /// edge of a failed allocation.
    MemBlockAlloc { value: ValueId, align: u32 },
    /// `mem.block.borrow %o -> ref<T>`: the shared reference into the owner
    /// `%o`; the reference is the address of the block, no service is called.
    MemBlockBorrow { owner: ValueId },
    /// `mem.block.read %p -> T`: the element of the owner or of the reference
    /// `%p`, a load through a pointer an explicit service wrote. Raises
    /// nothing.
    MemBlockRead { pointer: ValueId },
    /// `mem.block.release %o`: the explicit `release(o)`: R21 returns the
    /// memory of the block to the host allocator. The releases the ownership
    /// analysis places are not instructions of the IR; they are a side table
    /// the lowering reads.
    MemBlockRelease { owner: ValueId },
    /// `list.new [%a, ...] -> dynamic`: builds a list whose elements are the
    /// boxes `%a`, ... on the managed heap through R23 (AZ-0099, slice 4b);
    /// the result is the box `AZVK_LIST` of a handle the function releases
    /// on every exit. Raises: the error edge of a failed creation.
    ListNew { elements: Vec<ValueId> },
    /// `tuple.new [%a, ...] -> dynamic`: builds a tuple whose elements are the
    /// boxes `%a`, ... on the managed heap through R45 (AZ-0159); the result is
    /// the box `AZVK_TUPLE` of a handle the function releases on every exit.
    /// A tuple is never stored into: the list forms that change a list refuse
    /// its box, and `list.len` and `list.get` read it as they read a list.
    /// Raises: the error edge of a failed creation.
    TupleNew { elements: Vec<ValueId> },
    /// `list.len %l -> int`: the number of elements of the list `%l`, a box,
    /// through R24. Raises.
    ListLen { list: ValueId },
    /// `list.get %l, %i -> dynamic`: the element at the index `%i` of the
    /// list `%l` through R25; an index whose type is not `int` is checked by
    /// R16 first. Raises.
    ListGet { list: ValueId, index: ValueId },
    /// `list.set %l, %i, %v`: stores the box `%v` at the index `%i` of the
    /// list `%l` through R26. Raises.
    ListSet {
        list: ValueId,
        index: ValueId,
        value: ValueId,
    },
    /// `list.append %l, %v`: appends the box `%v` to the list `%l` through
    /// R27, which may grow the list. Raises.
    ListAppend { list: ValueId, value: ValueId },
    /// `dict.new [%k, ...], [%v, ...] -> dynamic`: builds a dict whose
    /// entries are the pairs of the key boxes `%k`, ... and the value boxes
    /// `%v`, ... on the managed heap through R28 (AZ-0099, slice 4d); the
    /// two lists have the same length, and a key equal to an earlier one
    /// keeps the last value. The result is the box `AZVK_DICT` of a handle
    /// the function releases on every exit. Raises: the error edge of a
    /// failed creation.
    DictNew {
        keys: Vec<ValueId>,
        values: Vec<ValueId>,
    },
    /// `dict.len %d -> int`: the number of entries of the dict `%d`, a box,
    /// through R29. Raises.
    DictLen { dict: ValueId },
    /// `dict.get %d, %k -> dynamic`: the value of the entry of the dict `%d`
    /// whose key equals the key box `%k`, through R30; an absent key raises
    /// the error 18. Raises.
    DictGet { dict: ValueId, key: ValueId },
    /// `dict.set %d, %k, %v`: stores the value box `%v` in the dict `%d`
    /// under the key box `%k` through R31, which may grow the dict. Raises.
    DictSet {
        dict: ValueId,
        key: ValueId,
        value: ValueId,
    },
    /// `dict.has %d, %k -> bool`: whether the dict `%d` holds an entry whose
    /// key equals the key box `%k`, through R32: the `in` of the language on
    /// a dict, which raises nothing for an absent key. Raises.
    DictHas { dict: ValueId, key: ValueId },
    /// `fn.ref @g -> function`: the value of the function `@g` of the module
    /// (AZ-0066, slice 1): a box `AZVK_FUNCTION` whose payload is the address
    /// of the static descriptor of `@g` (RUNTIME_ABI 4.4), with no
    /// environment: a function of the module or a lambda without captures,
    /// lifted into a function of the module by the translation. The callee
    /// is not evaluated and nothing runs. Raises nothing.
    FnRef { callee: FnName },
    /// `list.map %l, %f -> dynamic`: the list of the results of the callback
    /// `%f` called once per element of the list `%l`, from left to right,
    /// through R38: a new list on the managed heap, whose handle the function
    /// releases on every exit, as `list.new` does. The callback is a
    /// `function` value or a box; a value that is not callable raises the
    /// error 11 before any element is read, and an error of a call ends the
    /// instruction with the error edge, the calls that ran keeping their
    /// effects. Raises.
    ListMap { list: ValueId, callback: ValueId },
    /// `list.filter %l, %f -> dynamic`: the list of the elements of `%l`,
    /// from left to right, whose callback `%f` answers a truthy value,
    /// through R38 with the flag of a filter: a new list on the managed heap,
    /// released as `list.map` is. Raises.
    ListFilter { list: ValueId, callback: ValueId },
    /// `fn.closure @f, [%a, ...] -> function`: the value of a lambda that
    /// captures (AZ-0066, slice 2). The lambda is lifted into the function
    /// `@f` of the module, whose first parameter is its environment; the
    /// captured values are the boxes `%a`, ..., read where the lambda is
    /// written and copied into an environment object on the managed heap
    /// through R39, which the collector scans (the captured boxes are rooted
    /// through it). The result is a box `AZVK_FUNCTION` whose `meta` carries
    /// the flag of a closure and whose payload is a rooted handle to that
    /// environment, a handle the function releases on every exit (the rule of
    /// the handle), unless the value leaves with a returned box. A call
    /// through the value is a `dyn.call`: R13 hands the environment to the
    /// entry of `@f` as its first argument. The callee is not evaluated and
    /// nothing runs. Raises: the error edge of a failed creation.
    FnClosure {
        callee: FnName,
        captured: Vec<ValueId>,
    },
    /// `closure.get %c, i -> dynamic`: the captured value at `i` of the
    /// environment of the closure `%c`, a `function` value, read through R40
    /// inside the lifted function `@f` whose first parameter is `%c`. A value
    /// that carries a reference comes back as a box with a new handle of the
    /// reading frame, which releases it on every exit, as a `dict.get` does.
    /// Raises: the error edge of a failed read.
    ClosureGet { env: ValueId, index: u32 },
    /// `class.new @K, [%b] -> dynamic` (AZ-0158; the decision (448)): the
    /// class object of the class `@K` of the module, created on the managed
    /// heap through R46 over the static class descriptor the lowering emits
    /// for `@K`; `%b` is the box of the base class, or nothing for a class
    /// without a base. The result is the box `AZVK_CLASS` of a handle the
    /// function releases on every exit, unless a module-level binding
    /// registers it. Raises: the error edge of a failed creation.
    ClassNew {
        class: ClassName,
        base: Option<ValueId>,
    },
    /// `instance.new %c, [%a, ...] -> dynamic`: an instance of the class the
    /// box `%c` names, created on the managed heap through R47 with one slot
    /// per field of the class, whose constructor `__init__` runs with the
    /// instance and the boxes `%a`, ... as its arguments. The result is the
    /// box `AZVK_INSTANCE` of a handle the function releases on every exit.
    /// Raises: the error edge of a failed creation or of the constructor.
    InstanceNew { class: ValueId, args: Vec<ValueId> },
    /// `instance.get %p, "f" -> dynamic`: the attribute `"f"` of the instance
    /// box `%p` through R48: an assigned field, which comes back as a box
    /// with a new handle of the reading frame when it carries a reference,
    /// or the function value of a method. Raises: the error edge of the code
    /// 19 for a missing attribute.
    InstanceGet { instance: ValueId, name: String },
    /// `instance.set %p, "f", %v`: stores the box `%v` into the field `"f"`
    /// of the instance box `%p` through R49, through the barrier of the
    /// collector. Raises: the error edge of the code 19 for a name outside
    /// the shape of the class.
    InstanceSet {
        instance: ValueId,
        name: String,
        value: ValueId,
    },
    /// `instance.call %p, "m", [%a, ...] -> dynamic`: calls the method `"m"`
    /// of the instance box `%p` through R50 with the boxes `%a`, ... as its
    /// arguments, the instance first; the box the method returns may carry a
    /// handle of the calling frame. Raises: the error edge of the code 19 for
    /// a name that is no method, and those of the call.
    InstanceCall {
        instance: ValueId,
        name: String,
        args: Vec<ValueId>,
    },
    /// `err.take -> dynamic`: the text of the pending error, the error a
    /// guarded call left pending, as a managed string box `AZVK_STR` built
    /// through R42, which clears the slot; the handle is released on every
    /// exit of the function, as the result of a concatenation is. Raises: the
    /// error edge when no error is pending or the string cannot be built.
    ErrTake,
    /// `err.code -> int`: the code of the pending error, a load at offset 0
    /// of the thread state. Raises nothing.
    ErrCode,
    /// `value.text %v -> dynamic` (AZ-0161): the text of the box `%v` as the
    /// print spells it, built on the managed heap through R51 as a managed
    /// string box `AZVK_STR`, whose handle the function releases on every
    /// exit, as a concatenation result does. The operand is any box. Raises:
    /// the error edge of a box the runtime cannot spell, of a text over the
    /// limit of a string, of an exhausted heap or of a target without a heap.
    ValueText { operand: ValueId },
    /// `str.get %s, %i -> dynamic` (AZ-0164): the one scalar value of the
    /// string box `%s` at the index `%i`, a negative one counting from the
    /// end, as a new managed string box `AZVK_STR` built through R52 as R18
    /// builds its result; the handle is released on every exit of the
    /// function, as a concatenation result is. Raises: the error edge of the
    /// error 17 for an index out of range, of a box of another kind and of
    /// the errors of R18.
    StrGet { string: ValueId, index: ValueId },
    /// `str.slice %s, %a, %b, %c -> dynamic` (AZ-0164): the scalar values of
    /// the string box `%s` from the index `%a` included to the stop `%b`
    /// excluded in the direction of the step `%c`, as the reference walks a
    /// slice, with the bounds settled as the translation settles them for a
    /// list (`slice_bounds`: an omitted stop is `n` for a positive step and
    /// `-1` for a negative one), as a new managed string box `AZVK_STR`
    /// built through R53. A step of zero is `AZ_ERR_VALUE` (9), `value error:
    /// slice step cannot be zero`, raised by R53 at run time since AZ-0180,
    /// the translation refusing it by name no longer. A slice never raises
    /// the error 17. Raises: the error edge of the error 9 for a step of
    /// zero, of a box of another kind and of the errors of R18 (AZ-0195).
    StrSlice {
        string: ValueId,
        start: ValueId,
        stop: ValueId,
        step: ValueId,
    },
    /// `str.len %s -> int` (AZ-0164): the count of scalar values of the
    /// string box `%s` through R54, a read that allocates nothing and never
    /// collects; `len("héllo")` is 5. Raises: the error edge of the refusal
    /// of a box of another kind, as `len` of the retired interpreter.
    StrLen { string: ValueId },
    /// `str.repeat %s, %n -> dynamic` (AZ-0164): the string box `%s`
    /// repeated `%n` times, an `int` below 0 giving the empty string, as a
    /// new managed string box `AZVK_STR` built through R55; the limit of a
    /// string is tested before any allocation (the error 13). Raises: the
    /// error edge of the errors of R18.
    StrRepeat { string: ValueId, count: ValueId },
    /// `str.upper %s -> dynamic` (AZ-0171): the string box `%s` with the
    /// case of every scalar value mapped to its uppercase, as a new managed
    /// string box `AZVK_STR` built through R60 as R18 builds its result; the
    /// handle is released on every exit of the function. Raises: the error
    /// edge of a box of another kind, of a result over the limit of a string
    /// (the error 13) and of the errors of R18.
    StrUpper { string: ValueId },
    /// `str.split %s, %sep -> dynamic` (AZ-0171): the parts of the string
    /// box `%s` between the occurrences of the non-empty string box `%sep`,
    /// each a new managed string box, as a new list box `AZVK_LIST` built
    /// through R61; the handle of the list is released on every exit of the
    /// function, as `list.new` does. Raises: the error edge of a box of
    /// another kind for either operand, of more than 1,000,000 parts (the
    /// error 13), of an exhausted heap and of a target without a heap.
    StrSplit { string: ValueId, separator: ValueId },
    /// `str.find %s, %needle -> int` (AZ-0171): the index in scalar values
    /// of the first occurrence of the string box `%needle` in the string box
    /// `%s`, or -1, through R62, a read that allocates nothing and never
    /// collects. Raises: the error edge of the refusal of a box of another
    /// kind, for either operand.
    StrFind { string: ValueId, needle: ValueId },
    /// `dict.keys %d -> dynamic` (AZ-0165): the new list of the keys of the
    /// dict box `%d`, built on the managed heap through R56 before a `for`
    /// loop reads it, the snapshot the loop iterates; a key that carries a
    /// handle comes back, through `list.get`, under a new handle of the
    /// reading frame. The result is a list box `AZVK_LIST` whose handle the
    /// function releases on every exit, as `list.new` does. Raises: the error
    /// edge of a box of another kind, of an exhausted heap or of a target
    /// without a heap.
    DictKeys { dict: ValueId },
    /// `type.name %v -> dynamic` (AZ-0165): the name of the kind of the box
    /// `%v`, as the retired interpreter spelled it, built on the managed
    /// heap through R57 as a managed string box `AZVK_STR`, whose handle the
    /// function releases on every exit, as `value.text` does. The operand is
    /// any box. Raises: the error edge of an exhausted heap or of a target
    /// without a heap.
    TypeName { operand: ValueId },
    /// `str.parse_int %s -> dynamic` (AZ-0165): the conversion of the box
    /// `%s` to an `int` through R58, as the built-in `int` of the retired
    /// interpreter converts a value: a string by its parse, a `float` by its
    /// truncation. The result is a box `AZVK_INT` that carries no handle.
    /// Allocates nothing. Raises: the error edge of the error 8 for a text
    /// that names no number or a box of a kind the conversion refuses.
    StrParseInt { operand: ValueId },
    /// `str.parse_float %s -> dynamic` (AZ-0165): the conversion of the box
    /// `%s` to a `float` through R59, as the built-in `float` of the retired
    /// interpreter converts a value: a string by its parse, an `int` by its
    /// `float`. The result is a box `AZVK_FLOAT` that carries no handle.
    /// Allocates nothing. Raises: the error edge of the error 8 for a text
    /// that names no number or a box of a kind the conversion refuses.
    StrParseFloat { operand: ValueId },
    /// `str.ord %s -> int` (AZ-0325): the code point of the first scalar
    /// value of the string box `%s` through R63, as the built-in `ord` of the
    /// retired interpreter answers, a read that allocates nothing and never
    /// collects. Raises: the error edge of the error 17 for an empty string
    /// and of the refusal of a box of another kind.
    StrOrd { string: ValueId },
    /// `int.chr %n -> dynamic` (AZ-0342): the string box of the UTF-8 encoding
    /// of the code point of the `int` box `%n`, through R64, as a new managed
    /// string box `AZVK_STR` built as `type.name` builds its result; the handle
    /// is released on every exit of the function. Raises: the error edge of the
    /// refusal of a box of another kind, of the error 9 for a code point outside
    /// `0..=0x10FFFF` or a surrogate, of an exhausted heap and of a target
    /// without a heap.
    IntChr { operand: ValueId },
    /// `int.hex %n -> dynamic` (AZ-0342): `0x` and the lowercase hexadecimal of
    /// the magnitude of the `int` box `%n`, a leading `-` for a negative value,
    /// through R65, as a new managed string box `AZVK_STR` whose handle is
    /// released on every exit of the function. Raises: the error edge of the
    /// refusal of a box of another kind, of an exhausted heap and of a target
    /// without a heap.
    IntHex { operand: ValueId },
}

impl Op {
    /// The function a `fn.ref` or a `fn.closure` names, when `self` is one
    /// of the two forms.
    #[must_use]
    pub fn referenced_function(&self) -> Option<&FnName> {
        match self {
            Op::FnRef { callee } | Op::FnClosure { callee, .. } => Some(callee),
            _ => None,
        }
    }

    /// The class a `class.new` names, when `self` is the form.
    #[must_use]
    pub fn referenced_class(&self) -> Option<&ClassName> {
        match self {
            Op::ClassNew { class, .. } => Some(class),
            _ => None,
        }
    }
}

/// The opcodes with one operand.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum UnaryOp {
    /// `ineg`: unary `-` on an `int`, wrapping.
    INeg,
    /// `bnot`: `~` on an `int`.
    BNot,
    /// `i2f`: an `int` converted to a `float`.
    I2F,
    /// `b2i`: a `bool` converted to an `int`.
    B2I,
    /// `fneg`: unary `-` on a `float`.
    FNeg,
    /// `fsqrt`: the square root of a `float` (4.7), the `math.sqrt` of the
    /// language: IEEE 754, so the square root of a negative value is `nan`
    /// and the one of `-0.0` is `-0.0`. Raises nothing.
    FSqrt,
}

impl fmt::Display for UnaryOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let name = match self {
            Self::INeg => "ineg",
            Self::BNot => "bnot",
            Self::I2F => "i2f",
            Self::B2I => "b2i",
            Self::FNeg => "fneg",
            Self::FSqrt => "fsqrt",
        };
        f.write_str(name)
    }
}

/// The opcodes with two operands. `BAnd`, `BOr` and `BXor` are the row of
/// 4.5 on two `int` and the row of 4.6 on two `bool`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum BinaryOp {
    /// `iadd`.
    IAdd,
    /// `isub`.
    ISub,
    /// `imul`.
    IMul,
    /// `band`.
    BAnd,
    /// `bor`.
    BOr,
    /// `bxor`.
    BXor,
    /// `ishl`.
    IShl,
    /// `ishr`.
    IShr,
    /// `itrue_div`.
    ITrueDiv,
    /// `ifloor_div`.
    IFloorDiv,
    /// `imod`.
    IMod,
    /// `ipow`.
    IPow,
    /// `beq`.
    BEq,
    /// `bne`.
    BNe,
    /// `fadd`.
    FAdd,
    /// `fsub`.
    FSub,
    /// `fmul`.
    FMul,
    /// `fpow`.
    FPow,
    /// `fdiv`.
    FDiv,
    /// `ffloor_div`.
    FFloorDiv,
    /// `fmod`.
    FMod,
    /// `ieq`.
    IEq,
    /// `ine`.
    INe,
    /// `ilt`.
    ILt,
    /// `ile`.
    ILe,
    /// `igt`.
    IGt,
    /// `ige`.
    IGe,
    /// `feq`.
    FEq,
    /// `fne`.
    FNe,
    /// `flt`.
    FLt,
    /// `fle`.
    FLe,
    /// `fgt`.
    FGt,
    /// `fge`.
    FGe,
    /// `seq`.
    SEq,
    /// `sne`.
    SNe,
    /// `slt`.
    SLt,
    /// `sle`.
    SLe,
    /// `sgt`.
    SGt,
    /// `sge`.
    SGe,
}

impl fmt::Display for BinaryOp {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let name = match self {
            Self::IAdd => "iadd",
            Self::ISub => "isub",
            Self::IMul => "imul",
            Self::BAnd => "band",
            Self::BOr => "bor",
            Self::BXor => "bxor",
            Self::IShl => "ishl",
            Self::IShr => "ishr",
            Self::ITrueDiv => "itrue_div",
            Self::IFloorDiv => "ifloor_div",
            Self::IMod => "imod",
            Self::IPow => "ipow",
            Self::BEq => "beq",
            Self::BNe => "bne",
            Self::FAdd => "fadd",
            Self::FSub => "fsub",
            Self::FMul => "fmul",
            Self::FPow => "fpow",
            Self::FDiv => "fdiv",
            Self::FFloorDiv => "ffloor_div",
            Self::FMod => "fmod",
            Self::IEq => "ieq",
            Self::INe => "ine",
            Self::ILt => "ilt",
            Self::ILe => "ile",
            Self::IGt => "igt",
            Self::IGe => "ige",
            Self::FEq => "feq",
            Self::FNe => "fne",
            Self::FLt => "flt",
            Self::FLe => "fle",
            Self::FGt => "fgt",
            Self::FGe => "fge",
            Self::SEq => "seq",
            Self::SNe => "sne",
            Self::SLt => "slt",
            Self::SLe => "sle",
            Self::SGt => "sgt",
            Self::SGe => "sge",
        };
        f.write_str(name)
    }
}

/// The terminator of a block: the last line of the block (tables 4.9 and
/// 4.12). Every terminator ends with its source location, except `ret_err`,
/// which has none.
#[derive(Debug, Clone, PartialEq)]
pub enum Terminator {
    /// `jump b(%a, ...)`: an unconditional edge.
    Jump {
        /// The target block.
        target: Label,
        /// One argument per parameter of the target block.
        args: Vec<ValueId>,
        /// The source location.
        loc: SourceLoc,
    },
    /// `br %c, b1(...), b2(...)`: the first edge when the condition is true,
    /// the second otherwise.
    Br {
        /// The condition, of type `bool`.
        cond: ValueId,
        /// The edge taken when the condition is true.
        then_edge: Edge,
        /// The edge taken otherwise.
        else_edge: Edge,
        /// The source location.
        loc: SourceLoc,
    },
    /// `ret %v`, or `ret` alone when the result type of the function is
    /// `none`.
    Ret {
        /// The value returned, when the function returns one.
        value: Option<ValueId>,
        /// The source location.
        loc: SourceLoc,
    },
    /// `ret_err`: the error return, which has no source location.
    RetErr,
    /// `raise C => err()`.
    Raise {
        /// The error code.
        code: ErrorCode,
        /// The source location.
        loc: SourceLoc,
    },
    /// `raise.type O %a, %b => err()`, or `raise.type O %a => err()` for a
    /// unary operator (`rhs` is then `None`).
    RaiseType {
        /// The operator code.
        op: OperatorCode,
        /// The left operand, or the single operand of a unary operator.
        lhs: ValueId,
        /// The right operand, absent for a unary operator.
        rhs: Option<ValueId>,
        /// The source location.
        loc: SourceLoc,
    },
    /// `raise.undefined "x" => err()`.
    RaiseUndefined {
        /// The undefined name.
        name: String,
        /// The source location.
        loc: SourceLoc,
    },
    /// `raise.err %c, %e => err()`: restores the error of the code `%c`, an
    /// `int`, and of the text `%e`, a string box, through R43, then takes the
    /// error edge: the re-raise of an error `err.take` took.
    RaiseErr {
        /// The code of the error, an `int`.
        code: ValueId,
        /// The text of the error, a string box.
        text: ValueId,
        /// The source location.
        loc: SourceLoc,
    },
    /// `raise.value %v => err()`: the `raise` of the box `%v` through R44,
    /// which stores the code 8 and `type error: <v>`, then the error edge.
    RaiseValue {
        /// The raised value, a box.
        value: ValueId,
        /// The source location.
        loc: SourceLoc,
    },
}

/// A block: its label, the parameters its predecessors pass on each edge,
/// its instructions in execution order and its terminator.
#[derive(Debug, Clone, PartialEq)]
pub struct Block {
    /// The label, unique inside its function.
    pub label: Label,
    /// The parameters of the block.
    ///
    /// The parameters of the entry block of a function are the parameters of
    /// the function ([`Function::params`]); the `params` of that block is
    /// left empty and the printer does not read it.
    pub params: Vec<Param>,
    /// The instructions, in execution order.
    pub instrs: Vec<Instruction>,
    /// The last line of the block.
    pub term: Terminator,
}

/// A function `fn @name(%p: T, ...) -> R @l:c { ... }` (section 5).
#[derive(Debug, Clone, PartialEq)]
pub struct Function {
    /// The name of the function.
    pub name: FnName,
    /// The parameters of the function. They are the parameters of its entry
    /// block, the first of [`Function::blocks`], and are printed on the `fn`
    /// line and on the label line of that block.
    pub params: Vec<Param>,
    /// The result type `R`.
    pub result: Type,
    /// The location of the `fn` keyword.
    pub loc: Option<SourceLoc>,
    /// The function-local slots, declared before the blocks.
    pub slots: Vec<SlotDecl>,
    /// The blocks. The first is the entry block; at most one is named `err`.
    /// A function without blocks is a declaration (AZ-0303, V17): it names a
    /// function of another unit of the program by its mangled symbol, has no
    /// slot, and is reached by `call` alone.
    pub blocks: Vec<Block>,
}

/// A class of the module (AZ-0158; the design D-C): its shape and its
/// methods, as the translation records them at the declaration and as the
/// verifier ties them over the module (V16) and the lowering emits them into
/// a static class descriptor.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ClassDesc {
    /// The name of the class, as `class.new @K` names it.
    pub name: ClassName,
    /// The base class, a class of the module declared before this one, or
    /// `None` for a class without a base.
    pub base: Option<ClassName>,
    /// The fields, in shape order: the names assigned through `self.f = ...`
    /// in the methods of the class, those of the base first. The slot of a
    /// field keeps its index in every subclass.
    pub fields: Vec<String>,
    /// The methods: the name of each and the function of the module that
    /// lifts it, whose first parameter is `self`, a `dynamic` box. The table
    /// is flat: the methods of the base are those of the class, replaced by
    /// its own where a name is defined again.
    pub methods: Vec<(String, FnName)>,
}

/// A module: its slots, its classes, its functions and, through its name,
/// the header comment of its textual form.
#[derive(Debug, Clone, PartialEq)]
pub struct Module {
    /// The name written in the header comment of the textual form.
    pub name: String,
    /// The module-level slots.
    pub slots: Vec<SlotDecl>,
    /// The functions. The module body is the function `@module`.
    pub functions: Vec<Function>,
    /// The classes of the module (AZ-0158), in declaration order. The
    /// textual form writes them before the functions.
    pub classes: Vec<ClassDesc>,
}

impl Module {
    /// The class of the module whose name is `name`.
    #[must_use]
    pub fn class(&self, name: &ClassName) -> Option<&ClassDesc> {
        self.classes.iter().find(|class| class.name == *name)
    }
}

pub mod kinds;
pub mod managed;
pub mod printer;
pub mod strings;
pub mod verify;
