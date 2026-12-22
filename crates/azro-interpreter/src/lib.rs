// azro-interpreter — tree-walking interpreter for the azro language.
//
// Features:
//   * Full azro language surface (functions, classes, try/catch/finally,
//     raise, import, await, lambdas, list/dict/tuple comprehensions, etc.)
//   * Per-execution `RuntimeLimits` for resource budgeting. These are
//     stability guardrails, not a security boundary.
//   * A thread-local MODULE_REGISTRY used by `import` / `from ... import`.
//   * Wrapping arithmetic — never panics on overflow.
//   * Rich builtins (print, input, len, range, int, float, str, bool, type,
//     assert, min, max, abs, sum, sorted, reversed, ord, chr, hex).

use std::cell::RefCell;
use std::collections::{HashMap, HashSet, VecDeque};
use std::fmt;
use std::rc::{Rc, Weak};
use std::sync::OnceLock;

use azro_ast::*;
pub use azro_diagnostics::RuntimeError;

pub type AzResult<T> = Result<T, RuntimeError>;
pub type NativeFn = Rc<dyn Fn(Vec<Value>, Vec<(String, Value)>) -> AzResult<Value>>;

/// The call function that the interpreter hands to a callback native: it calls
/// a function value on the call path of the interpreter (depth bracket, default
/// values, errors), with positional arguments only.
pub type CallFn<'a> = &'a mut dyn FnMut(Value, Vec<Value>) -> AzResult<Value>;
/// A native that calls back into the interpreter. Beside its arguments it
/// receives the call function of the running interpreter, so that it can call
/// a function value of the program; `list.map` and `list.filter` are the first two.
pub type CallbackNativeFn =
    Rc<dyn Fn(Vec<Value>, Vec<(String, Value)>, CallFn<'_>) -> AzResult<Value>>;

// =========================================================================
// OrdKey — hashable, ordered dictionary keys (Int | Str | Bool | None)
// =========================================================================
#[derive(Debug, Clone, PartialEq, Eq, Hash)]
pub enum OrdKey {
    Int(i64),
    Str(String),
    Bool(bool),
    None,
}

impl OrdKey {
    pub fn from_value(v: &Value) -> AzResult<Self> {
        match v {
            Value::Int(i) => Ok(OrdKey::Int(*i)),
            Value::Str(s) => Ok(OrdKey::Str(s.clone())),
            Value::Bool(b) => Ok(OrdKey::Bool(*b)),
            Value::None => Ok(OrdKey::None),
            _ => Err(RuntimeError::TypeError {
                msg: format!("unhashable type: {}", type_name(v)),
            }),
        }
    }
    pub fn to_value(&self) -> Value {
        match self {
            OrdKey::Int(i) => Value::Int(*i),
            OrdKey::Str(s) => Value::Str(s.clone()),
            OrdKey::Bool(b) => Value::Bool(*b),
            OrdKey::None => Value::None,
        }
    }
}

impl fmt::Display for OrdKey {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            OrdKey::Int(i) => write!(f, "{}", i),
            OrdKey::Str(s) => write!(f, "{}", s),
            OrdKey::Bool(b) => write!(f, "{}", b),
            OrdKey::None => write!(f, "null"),
        }
    }
}

impl PartialOrd for OrdKey {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for OrdKey {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        use OrdKey::*;
        fn tag(o: &OrdKey) -> u8 {
            match o {
                Int(_) => 0,
                Bool(_) => 1,
                Str(_) => 2,
                None => 3,
            }
        }
        match (self, other) {
            (Int(a), Int(b)) => a.cmp(b),
            (Bool(a), Bool(b)) => a.cmp(b),
            (Str(a), Str(b)) => a.cmp(b),
            (None, None) => std::cmp::Ordering::Equal,
            _ => tag(self).cmp(&tag(other)),
        }
    }
}

// =========================================================================
// Value
// =========================================================================
#[derive(Clone)]
pub enum Value {
    Int(i64),
    Float(f64),
    Bool(bool),
    Str(String),
    None,
    List(Rc<RefCell<Vec<Value>>>),
    Dict(Rc<RefCell<HashMap<OrdKey, Value>>>),
    Tuple(Rc<Vec<Value>>),
    Function(Rc<Function>),
    NativeFunction {
        name: String,
        func: NativeFn,
    },
    /// A native that calls function values of the program: `call_value` hands it
    /// the call function of the interpreter ([`CallbackNativeFn`]).
    CallbackNative {
        name: String,
        func: CallbackNativeFn,
    },
    Class(Rc<Class>),
    Instance(Rc<RefCell<Instance>>),
}

pub struct Function {
    pub name: String,
    pub params: Vec<Param>,
    pub body: Vec<Stmt>,
    pub closure: Scope,
    pub is_async: bool,
}

pub struct Class {
    pub name: String,
    pub base: Option<Rc<Class>>,
    pub methods: HashMap<String, Value>,
    pub fields: HashMap<String, Value>,
}

pub struct Instance {
    pub class: Rc<Class>,
    pub fields: HashMap<String, Value>,
}

pub fn type_name(v: &Value) -> String {
    match v {
        Value::Int(_) => "int".into(),
        Value::Float(_) => "float".into(),
        Value::Bool(_) => "bool".into(),
        Value::Str(_) => "str".into(),
        Value::None => "NoneType".into(),
        Value::List(_) => "list".into(),
        Value::Dict(_) => "dict".into(),
        Value::Tuple(_) => "tuple".into(),
        Value::Function(f) => format!("function {}", f.name),
        Value::NativeFunction { name, .. } | Value::CallbackNative { name, .. } => {
            format!("builtin_function {}", name)
        }
        Value::Class(c) => c.name.clone(),
        Value::Instance(i) => i
            .try_borrow()
            .map(|instance| instance.class.name.clone())
            .unwrap_or_else(|_| "instance".into()),
    }
}

impl fmt::Display for Value {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt_value(self, f, &mut HashSet::new(), 0, false)
    }
}

fn fmt_value(
    value: &Value,
    formatter: &mut fmt::Formatter<'_>,
    active: &mut HashSet<usize>,
    depth: usize,
    nested: bool,
) -> fmt::Result {
    const MAX_FORMAT_DEPTH: usize = 128;
    if depth > MAX_FORMAT_DEPTH {
        return formatter.write_str("<...>");
    }

    match value {
        Value::Int(number) => write!(formatter, "{}", number),
        Value::Float(number) => {
            if number.is_nan() {
                formatter.write_str("nan")
            } else if number.is_infinite() {
                write!(formatter, "{}inf", if *number < 0.0 { "-" } else { "" })
            } else if number.fract() == 0.0 {
                write!(formatter, "{:.1}", number)
            } else {
                write!(formatter, "{}", number)
            }
        }
        Value::Bool(boolean) => formatter.write_str(if *boolean { "true" } else { "false" }),
        Value::Str(text) => {
            if nested {
                write_repr_string(text, formatter)
            } else {
                formatter.write_str(text)
            }
        }
        Value::None => formatter.write_str("null"),
        Value::List(items) => {
            let identity = Rc::as_ptr(items) as usize;
            if !active.insert(identity) {
                return formatter.write_str("[...]");
            }
            let result = match items.try_borrow() {
                Ok(values) => {
                    formatter.write_str("[")?;
                    for (index, item) in values.iter().enumerate() {
                        if index > 0 {
                            formatter.write_str(", ")?;
                        }
                        fmt_value(item, formatter, active, depth + 1, true)?;
                    }
                    formatter.write_str("]")
                }
                Err(_) => formatter.write_str("[<borrowed>]"),
            };
            active.remove(&identity);
            result
        }
        Value::Dict(map) => {
            let identity = Rc::as_ptr(map) as usize;
            if !active.insert(identity) {
                return formatter.write_str("{...}");
            }
            let result = match map.try_borrow() {
                Ok(values) => {
                    formatter.write_str("{")?;
                    for (index, (key, item)) in values.iter().enumerate() {
                        if index > 0 {
                            formatter.write_str(", ")?;
                        }
                        fmt_value(&key.to_value(), formatter, active, depth + 1, true)?;
                        formatter.write_str(": ")?;
                        fmt_value(item, formatter, active, depth + 1, true)?;
                    }
                    formatter.write_str("}")
                }
                Err(_) => formatter.write_str("{<borrowed>}"),
            };
            active.remove(&identity);
            result
        }
        Value::Tuple(items) => {
            let identity = Rc::as_ptr(items) as usize;
            if !active.insert(identity) {
                return formatter.write_str("(...)");
            }
            let result = (|| {
                if items.len() == 1 {
                    formatter.write_str("(")?;
                    fmt_value(&items[0], formatter, active, depth + 1, true)?;
                    return formatter.write_str(",)");
                }
                formatter.write_str("(")?;
                for (index, item) in items.iter().enumerate() {
                    if index > 0 {
                        formatter.write_str(", ")?;
                    }
                    fmt_value(item, formatter, active, depth + 1, true)?;
                }
                formatter.write_str(")")
            })();
            active.remove(&identity);
            result
        }
        Value::Function(function) => write!(formatter, "<function {}>", function.name),
        Value::NativeFunction { name, .. } | Value::CallbackNative { name, .. } => {
            write!(formatter, "<builtin function {}>", name)
        }
        Value::Class(class) => write!(formatter, "<class {}>", class.name),
        Value::Instance(instance) => match instance.try_borrow() {
            Ok(instance) => write!(formatter, "<{} instance>", instance.class.name),
            Err(_) => formatter.write_str("<instance <borrowed>>"),
        },
    }
}

fn write_repr_string(value: &str, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
    formatter.write_str("'")?;
    for character in value.chars() {
        match character {
            '\\' => formatter.write_str("\\\\")?,
            '\'' => formatter.write_str("\\'")?,
            '\n' => formatter.write_str("\\n")?,
            '\r' => formatter.write_str("\\r")?,
            '\t' => formatter.write_str("\\t")?,
            '\0' => formatter.write_str("\\0")?,
            character if character.is_control() => {
                write!(formatter, "\\u{{{:x}}}", character as u32)?;
            }
            character => write!(formatter, "{}", character)?,
        }
    }
    formatter.write_str("'")
}

pub fn repr(value: &Value) -> String {
    struct DisplayRepr<'a>(&'a Value);
    impl fmt::Display for DisplayRepr<'_> {
        fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
            fmt_value(self.0, formatter, &mut HashSet::new(), 0, true)
        }
    }
    DisplayRepr(value).to_string()
}

// =========================================================================
// Scope — lexically-scoped environment with parent chain
// =========================================================================
#[derive(Clone)]
pub struct Scope {
    vars: Rc<RefCell<HashMap<String, Value>>>,
    parent: Option<Rc<Scope>>,
}

impl Default for Scope {
    fn default() -> Self {
        Self::new()
    }
}

impl Scope {
    pub fn new() -> Self {
        Self {
            vars: Rc::new(RefCell::new(HashMap::new())),
            parent: None,
        }
    }
    pub fn child(parent: &Scope) -> Self {
        let child = Self {
            vars: Rc::new(RefCell::new(HashMap::new())),
            parent: Some(Rc::new(parent.clone())),
        };
        #[cfg(test)]
        LIVE_FRAME_ENVIRONMENTS.with(|registry| {
            registry.borrow_mut().push(Rc::downgrade(&child.vars));
        });
        child
    }
    pub fn get(&self, name: &str) -> Option<Value> {
        if let Some(v) = self.vars.borrow().get(name) {
            return Some(v.clone());
        }
        self.parent.as_ref().and_then(|p| p.get(name))
    }
    /// Get all variables in this scope (not parent scopes).
    pub fn all_vars(&self) -> HashMap<String, Value> {
        self.vars.borrow().clone()
    }
    pub fn set(&self, name: &str, val: Value) -> bool {
        if self.vars.borrow().contains_key(name) {
            self.vars.borrow_mut().insert(name.to_string(), val);
            return true;
        }
        if let Some(p) = &self.parent {
            return p.set(name, val);
        }
        false
    }
    pub fn define(&self, name: &str, val: Value) {
        self.vars.borrow_mut().insert(name.to_string(), val);
    }
}

// Test-only observation hook: weak references to every variable map created by
// `Scope::child` on this thread, so tests can count live call-frame
// environments.  It is not part of the public API and is absent from
// non-test builds.
#[cfg(test)]
thread_local! {
    static LIVE_FRAME_ENVIRONMENTS: RefCell<Vec<Weak<FrameVars>>> =
        const { RefCell::new(Vec::new()) };
}

/// Test-only: number of call-frame variable maps that are still alive on this
/// thread.  A map is alive while some scope, closure or call still refers to it.
#[cfg(test)]
pub(crate) fn live_frame_environments() -> usize {
    LIVE_FRAME_ENVIRONMENTS.with(|registry| {
        let mut registry = registry.borrow_mut();
        registry.retain(|weak| weak.strong_count() > 0);
        registry.len()
    })
}

// =========================================================================
// Call-frame retention
// =========================================================================
/// The variable map of a call frame.
type FrameVars = RefCell<HashMap<String, Value>>;

/// The variable map of a call frame, as the scopes share it.
type FrameMap = Rc<FrameVars>;

/// Variable maps of returned calls that were still shared with the values they
/// handed to their caller are kept here and re-checked when later calls return.
type RetiredFrames = VecDeque<Weak<FrameVars>>;

/// How many queued call frames are checked together whenever a call returns.
/// Frames that are still in use go to the back of the queue, so the work per
/// call stays bounded no matter how many frames are queued.
const RETIRED_FRAME_SWEEP_BUDGET: usize = 16;

/// Empty every map in `frames` that is kept alive only by its own content and
/// by content of the other maps in `frames`, and report for each map whether
/// it is still in use.
///
/// A function or lambda defined inside a call captures the call's scope, and
/// the call's map holds that function: a reference cycle that reference
/// counting never breaks.  The caller holds exactly one strong reference to
/// each map: the scope of the returning call, or a queued reference it
/// upgraded.  A map can be emptied once every further reference to it comes
/// from a function that is stored in one of the maps and referenced from
/// nowhere else (these functions are released together with the maps), or from
/// a parent link that only such functions share.  Any other reference (an
/// escaped closure, a function inside a list, a class method, a running call)
/// keeps the frame alive.  The maps are checked together because a function
/// defined in one frame is often stored in another one, as in `let inc = make()`.
fn release_orphaned_frames(frames: &[FrameMap]) -> Vec<bool> {
    let mut positions = HashMap::with_capacity(frames.len());
    for (index, vars) in frames.iter().enumerate() {
        positions.insert(Rc::as_ptr(vars), index);
    }

    // Functions stored in the maps: how many entries hold each function and
    // in which maps.
    let mut stored: Vec<(Rc<Function>, usize, Vec<usize>)> = Vec::new();
    let mut by_address: HashMap<*const Function, usize> = HashMap::new();
    for (index, vars) in frames.iter().enumerate() {
        let Ok(map) = vars.try_borrow() else {
            return vec![true; frames.len()];
        };
        for value in map.values() {
            let Value::Function(function) = value else {
                continue;
            };
            let entry = *by_address.entry(Rc::as_ptr(function)).or_insert_with(|| {
                stored.push((function.clone(), 0, Vec::new()));
                stored.len() - 1
            });
            let (_, entries, holders) = &mut stored[entry];
            *entries += 1;
            if !holders.contains(&index) {
                holders.push(index);
            }
        }
    }

    // A function is released with the maps when nothing else references it
    // (the reference held by `stored` is not counted).  `links` counts, per
    // parent link that wraps a checked map, how many of those functions share it.
    let mut released: Vec<bool> = stored
        .iter()
        .map(|(function, entries, _)| Rc::strong_count(function) == *entries + 1)
        .collect();
    let mut links: HashMap<*const Scope, usize> = HashMap::new();
    for ((function, _, _), is_released) in stored.iter().zip(&released) {
        if *is_released {
            count_shared_links(function, &positions, &mut links, true);
        }
    }

    // A map is in use when a reference comes from anywhere else.  Functions it
    // holds are then not released either, which may put further maps in use.
    let mut in_use = vec![false; frames.len()];
    loop {
        let mut expected = vec![1usize; frames.len()];
        // A parent link holds one reference to the map it wraps, however many
        // of the released functions share it.
        let mut counted_links: HashSet<*const Scope> = HashSet::new();
        for ((function, _, _), &is_released) in stored.iter().zip(&released) {
            if !is_released {
                continue;
            }
            if let Some(&index) = positions.get(&Rc::as_ptr(&function.closure.vars)) {
                expected[index] += 1;
            }
            let mut link = function.closure.parent.as_ref();
            while let Some(node) = link {
                if let Some(&index) = positions.get(&Rc::as_ptr(&node.vars)) {
                    let shared = links.get(&Rc::as_ptr(node)).copied().unwrap_or(0);
                    if Rc::strong_count(node) == shared && counted_links.insert(Rc::as_ptr(node)) {
                        expected[index] += 1;
                    }
                }
                link = node.parent.as_ref();
            }
        }

        let mut changed = false;
        for (index, vars) in frames.iter().enumerate() {
            if !in_use[index] && Rc::strong_count(vars) != expected[index] {
                in_use[index] = true;
                changed = true;
            }
        }
        if !changed {
            break;
        }
        for ((function, _, holders), is_released) in stored.iter().zip(&mut released) {
            if *is_released && holders.iter().any(|index| in_use[*index]) {
                *is_released = false;
                count_shared_links(function, &positions, &mut links, false);
            }
        }
    }

    // Dropping the entries releases the functions, whose scopes are the last
    // references to the maps.  Values referenced from outside the maps only
    // lose this one reference and stay alive.
    for (index, vars) in frames.iter().enumerate() {
        if !in_use[index] {
            vars.borrow_mut().clear();
        }
    }
    in_use
}

/// Count or stop counting the parent links of `function` that wrap a checked
/// map.
fn count_shared_links(
    function: &Rc<Function>,
    positions: &HashMap<*const FrameVars, usize>,
    links: &mut HashMap<*const Scope, usize>,
    add: bool,
) {
    let mut link = function.closure.parent.as_ref();
    while let Some(node) = link {
        if positions.contains_key(&Rc::as_ptr(&node.vars)) {
            let count = links.entry(Rc::as_ptr(node)).or_insert(0);
            if add {
                *count += 1;
            } else {
                *count -= 1;
            }
        }
        link = node.parent.as_ref();
    }
}

// =========================================================================
// RuntimeLimits
// =========================================================================
/// Per-execution resource budgets. These limits keep accidental runaway
/// programs from consuming unbounded interpreter resources; they do not
/// isolate code from the host operating system or make untrusted code safe.
#[derive(Debug, Clone)]
pub struct RuntimeLimits {
    pub max_call_depth: usize,
    pub max_instructions: u64,
    pub max_collection_size: usize,
    pub max_string_length: usize,
}
impl Default for RuntimeLimits {
    fn default() -> Self {
        Self {
            max_call_depth: 1000,
            max_instructions: 50_000_000,
            max_collection_size: 1_000_000,
            max_string_length: 10_000_000,
        }
    }
}
const MAX_MODULE_LOAD_DEPTH: usize = 256;

thread_local! {
    static MODULE_REGISTRY: RefCell<HashMap<String, HashMap<String, Value>>> = RefCell::new(HashMap::new());
    static CURRENT_RUNTIME_LIMITS: RefCell<RuntimeLimits> = RefCell::new(RuntimeLimits::default());
    static ACTIVE_MODULE_PATHS: RefCell<Vec<std::path::PathBuf>> = const { RefCell::new(Vec::new()) };
}
pub fn register_module(name: &str, members: HashMap<String, Value>) {
    MODULE_REGISTRY.with(|registry| registry.borrow_mut().insert(name.to_string(), members));
}

/// Remove a partially loaded module after its wrapper fails to initialize.
pub fn unregister_module(name: &str) {
    MODULE_REGISTRY.with(|registry| {
        registry.borrow_mut().remove(name);
    });
}

pub fn register_all() {}
pub fn current_runtime_limits() -> RuntimeLimits {
    CURRENT_RUNTIME_LIMITS.with(|limits| limits.borrow().clone())
}
struct RuntimeLimitsScope {
    previous: RuntimeLimits,
}
impl RuntimeLimitsScope {
    fn enter(limits: RuntimeLimits) -> Self {
        let previous = CURRENT_RUNTIME_LIMITS
            .with(|current| std::mem::replace(&mut *current.borrow_mut(), limits));
        Self { previous }
    }
}
impl Drop for RuntimeLimitsScope {
    fn drop(&mut self) {
        CURRENT_RUNTIME_LIMITS.with(|current| *current.borrow_mut() = self.previous.clone());
    }
}

// =========================================================================
// Helpers
// =========================================================================
fn discard_input_line<R: std::io::BufRead>(reader: &mut R) -> std::io::Result<()> {
    loop {
        let (consumed, found_newline) = {
            let available = reader.fill_buf()?;
            if available.is_empty() {
                return Ok(());
            }
            match available.iter().position(|byte| *byte == b'\n') {
                Some(position) => (position + 1, true),
                None => (available.len(), false),
            }
        };
        reader.consume(consumed);
        if found_newline {
            return Ok(());
        }
    }
}

fn read_input_line_from<R: std::io::BufRead>(reader: &mut R, limit: usize) -> AzResult<String> {
    let mut bytes = Vec::new();

    {
        // Two extra bytes allow a maximum-sized UTF-8 line followed by CRLF.
        let read_limit = <u64 as std::convert::TryFrom<usize>>::try_from(limit.saturating_add(2))
            .unwrap_or(u64::MAX);
        let mut bounded = std::io::Read::take(&mut *reader, read_limit);
        std::io::BufRead::read_until(&mut bounded, b'\n', &mut bytes).map_err(|error| {
            RuntimeError::OperationFailed {
                msg: format!("input: read failed: {}", error),
            }
        })?;
    }

    if bytes.is_empty() {
        return Err(RuntimeError::OperationFailed {
            msg: "input: EOF when reading a line".into(),
        });
    }

    let found_newline = bytes.last() == Some(&b'\n');
    if found_newline {
        bytes.pop();
        if bytes.last() == Some(&b'\r') {
            bytes.pop();
        }
    } else if bytes.len() > limit {
        // Consume the remainder of an oversized line. Otherwise the next
        // input() call could mistake the rejected tail for a fresh value.
        discard_input_line(reader).map_err(|error| RuntimeError::OperationFailed {
            msg: format!("input: failed to discard oversized line: {}", error),
        })?;
    }

    if bytes.len() > limit {
        return Err(RuntimeError::SizeLimitExceeded { limit });
    }

    String::from_utf8(bytes).map_err(|error| RuntimeError::OperationFailed {
        msg: format!("input: invalid UTF-8: {}", error),
    })
}

fn read_input_line() -> AzResult<String> {
    let limit = current_runtime_limits().max_string_length;
    let stdin = std::io::stdin();
    let mut input = stdin.lock();
    read_input_line_from(&mut input, limit)
}
fn input_retry_message(error: RuntimeError) -> Result<String, RuntimeError> {
    match error {
        error @ (RuntimeError::ValueError { .. }
        | RuntimeError::TypeError { .. }
        | RuntimeError::ArithmeticError { .. }) => Ok(error.to_string()),
        other => Err(other),
    }
}

pub fn format_value(v: &Value) -> String {
    match v {
        Value::Str(s) => s.clone(),
        Value::Instance(rc) => match rc.try_borrow() {
            Ok(instance) => {
                let class_name = instance.class.name.clone();
                if lookup_class_method(&instance.class, "__str__").is_some() {
                    // Can't call __str__ here without &mut self.
                    class_name
                } else {
                    format!("<{}>", class_name)
                }
            }
            Err(_) => "<instance <borrowed>>".into(),
        },
        _ => format!("{}", v),
    }
}

pub fn truthy(v: &Value) -> AzResult<bool> {
    Ok(match v {
        Value::Bool(b) => *b,
        Value::Int(i) => *i != 0,
        Value::Float(f) => *f != 0.0,
        Value::Str(s) => !s.is_empty(),
        Value::List(rc) => !rc
            .try_borrow()
            .map_err(|_| RuntimeError::TypeError {
                msg: "cannot test the truth value of a mutably borrowed list".into(),
            })?
            .is_empty(),
        Value::Dict(rc) => !rc
            .try_borrow()
            .map_err(|_| RuntimeError::TypeError {
                msg: "cannot test the truth value of a mutably borrowed dictionary".into(),
            })?
            .is_empty(),
        Value::Tuple(rc) => !rc.is_empty(),
        Value::None => false,
        _ => true,
    })
}

/// Whether `call_value` can call `v`: a function, a native, a callback native
/// or a class. Any other value raises `RuntimeError::NotCallable` there.
pub fn is_callable(v: &Value) -> bool {
    matches!(
        v,
        Value::Function(_)
            | Value::NativeFunction { .. }
            | Value::CallbackNative { .. }
            | Value::Class(_)
    )
}

pub fn as_int(v: &Value) -> AzResult<i64> {
    match v {
        Value::Int(i) => Ok(*i),
        Value::Bool(b) => Ok(if *b { 1 } else { 0 }),
        _ => Err(RuntimeError::TypeError {
            msg: format!("expected int, got {}", type_name(v)),
        }),
    }
}

/// The operand of a slice that supports slicing: its list or its string.
enum SliceSource<'a> {
    List(&'a Rc<RefCell<Vec<Value>>>),
    Str(&'a str),
}

/// The first index and the exclusive stop of a slice of `n` elements for a
/// step that is not 0, as the table of the slice defines them: an omitted
/// start is 0 or `n - 1` and an omitted end is `n` or `-1`; a written bound
/// counts from the end when it is negative, then is clamped to `0..=n` for a
/// positive step and to `-1..=n - 1` for a negative one. So a start at or
/// past the end, an end at or below the start, and a bound far outside the
/// operand select nothing and raise nothing.
pub fn slice_bounds(n: i64, start: Option<i64>, end: Option<i64>, step: i64) -> (i64, i64) {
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

/// The list of the integers from `start` by `step` while the walk has not
/// passed `stop`: `stop` is exclusive unless `inclusive` is set, which is the
/// literal `a..b` (design AZ-0027, section 4). The walk stops when the
/// increment overflows, as the design requires, so
/// `9223372036854775806..9223372036854775807` gives both integers where
/// `stop + 1` would wrap. The size limit of a collection applies.
pub fn integer_range(start: i64, stop: i64, step: i64, inclusive: bool) -> AzResult<Value> {
    let limits = current_runtime_limits();
    let mut out = Vec::new();
    let mut i = start;
    loop {
        let done = if inclusive {
            if step > 0 { i > stop } else { i < stop }
        } else if step > 0 {
            i >= stop
        } else {
            i <= stop
        };
        if done {
            break;
        }
        if out.len() >= limits.max_collection_size {
            return Err(RuntimeError::SizeLimitExceeded {
                limit: limits.max_collection_size,
            });
        }
        out.try_reserve(1)
            .map_err(|_| RuntimeError::SizeLimitExceeded {
                limit: limits.max_collection_size,
            })?;
        out.push(Value::Int(i));
        let Some(next) = i.checked_add(step) else {
            break;
        };
        i = next;
    }
    Ok(Value::List(Rc::new(RefCell::new(out))))
}

pub fn as_f64(v: &Value) -> AzResult<f64> {
    match v {
        Value::Int(i) => Ok(*i as f64),
        Value::Float(f) => Ok(*f),
        Value::Bool(b) => Ok(if *b { 1.0 } else { 0.0 }),
        _ => Err(RuntimeError::TypeError {
            msg: format!("expected number, got {}", type_name(v)),
        }),
    }
}

pub fn iter_to_vec(v: &Value) -> AzResult<Vec<Value>> {
    let limit = current_runtime_limits().max_collection_size;
    match v {
        Value::List(rc) => {
            let values = rc.try_borrow().map_err(|_| RuntimeError::TypeError {
                msg: "cannot iterate a mutably borrowed list".into(),
            })?;
            if values.len() > limit {
                return Err(RuntimeError::SizeLimitExceeded { limit });
            }
            let mut out = Vec::new();
            out.try_reserve_exact(values.len())
                .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
            out.extend(values.iter().cloned());
            Ok(out)
        }
        Value::Tuple(values) => {
            if values.len() > limit {
                return Err(RuntimeError::SizeLimitExceeded { limit });
            }
            let mut out = Vec::new();
            out.try_reserve_exact(values.len())
                .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
            out.extend(values.iter().cloned());
            Ok(out)
        }
        Value::Dict(rc) => {
            let values = rc.try_borrow().map_err(|_| RuntimeError::TypeError {
                msg: "cannot iterate a mutably borrowed dictionary".into(),
            })?;
            if values.len() > limit {
                return Err(RuntimeError::SizeLimitExceeded { limit });
            }
            let mut out = Vec::new();
            out.try_reserve_exact(values.len())
                .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
            out.extend(values.keys().map(|key| key.to_value()));
            Ok(out)
        }
        Value::Str(value) => {
            let len = value.chars().count();
            if len > limit {
                return Err(RuntimeError::SizeLimitExceeded { limit });
            }
            let mut out = Vec::new();
            out.try_reserve_exact(len)
                .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
            out.extend(
                value
                    .chars()
                    .map(|character| Value::Str(character.to_string())),
            );
            Ok(out)
        }
        _ => Err(RuntimeError::TypeError {
            msg: format!("{} is not iterable", type_name(v)),
        }),
    }
}

fn collect_string_values<I, S>(parts: I, limit: usize) -> AzResult<Vec<Value>>
where
    I: IntoIterator<Item = S>,
    S: AsRef<str>,
{
    let mut values = Vec::new();
    for part in parts {
        if values.len() >= limit {
            return Err(RuntimeError::SizeLimitExceeded { limit });
        }
        values
            .try_reserve(1)
            .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
        values.push(Value::Str(part.as_ref().to_string()));
    }
    Ok(values)
}

fn map_string_case(value: &str, uppercase: bool, limit: usize) -> AzResult<String> {
    let output_chars = value.chars().try_fold(0usize, |total, character| {
        let mapped = if uppercase {
            character.to_uppercase().count()
        } else {
            character.to_lowercase().count()
        };
        total
            .checked_add(mapped)
            .ok_or(RuntimeError::SizeLimitExceeded { limit })
    })?;
    if output_chars > limit {
        return Err(RuntimeError::SizeLimitExceeded { limit });
    }

    let output = if uppercase {
        value.to_uppercase()
    } else {
        value.to_lowercase()
    };
    Ok(output)
}

fn replace_string_with_limit(source: &str, from: &str, to: &str, limit: usize) -> AzResult<String> {
    let source_chars = source.chars().count();
    let replacements = if from.is_empty() {
        source_chars
            .checked_add(1)
            .ok_or(RuntimeError::SizeLimitExceeded { limit })?
    } else {
        source.matches(from).count()
    };
    let removed_chars = if from.is_empty() {
        0
    } else {
        replacements
            .checked_mul(from.chars().count())
            .ok_or(RuntimeError::SizeLimitExceeded { limit })?
    };
    let inserted_chars = replacements
        .checked_mul(to.chars().count())
        .ok_or(RuntimeError::SizeLimitExceeded { limit })?;
    let output_chars = source_chars
        .checked_sub(removed_chars)
        .and_then(|count| count.checked_add(inserted_chars))
        .ok_or(RuntimeError::SizeLimitExceeded { limit })?;
    if output_chars > limit {
        return Err(RuntimeError::SizeLimitExceeded { limit });
    }

    let removed_bytes = if from.is_empty() {
        0
    } else {
        replacements
            .checked_mul(from.len())
            .ok_or(RuntimeError::SizeLimitExceeded { limit })?
    };
    let inserted_bytes = replacements
        .checked_mul(to.len())
        .ok_or(RuntimeError::SizeLimitExceeded { limit })?;
    let output_bytes = source
        .len()
        .checked_sub(removed_bytes)
        .and_then(|count| count.checked_add(inserted_bytes))
        .ok_or(RuntimeError::SizeLimitExceeded { limit })?;

    let mut output = String::new();
    output
        .try_reserve_exact(output_bytes)
        .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
    if from.is_empty() {
        output.push_str(to);
        for character in source.chars() {
            output.push(character);
            output.push_str(to);
        }
    } else {
        let mut pieces = source.split(from);
        if let Some(first) = pieces.next() {
            output.push_str(first);
        }
        for piece in pieces {
            output.push_str(to);
            output.push_str(piece);
        }
    }
    Ok(output)
}

fn compare_int_float(integer: i64, float: f64) -> Option<std::cmp::Ordering> {
    use std::cmp::Ordering;

    if float.is_nan() {
        return None;
    }
    const I64_UPPER_EXCLUSIVE: f64 = 9_223_372_036_854_775_808.0;
    let i64_min = i64::MIN as f64;
    if float < i64_min {
        return Some(Ordering::Greater);
    }
    if float >= I64_UPPER_EXCLUSIVE {
        return Some(Ordering::Less);
    }

    let truncated = float.trunc() as i64;
    match integer.cmp(&truncated) {
        Ordering::Equal => {
            let truncated_float = truncated as f64;
            if float == truncated_float {
                Some(Ordering::Equal)
            } else if float > truncated_float {
                Some(Ordering::Less)
            } else {
                Some(Ordering::Greater)
            }
        }
        ordering => Some(ordering),
    }
}

fn floor_div_rem_i64(dividend: i64, divisor: i64) -> Option<(i64, i64)> {
    let quotient = dividend.checked_div(divisor)?;
    let remainder = dividend.checked_rem(divisor)?;
    if remainder != 0 && (remainder < 0) != (divisor < 0) {
        Some((quotient.checked_sub(1)?, remainder.checked_add(divisor)?))
    } else {
        Some((quotient, remainder))
    }
}

fn wrapping_pow_i64(base: i64, exponent: u64) -> i64 {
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

pub fn values_equal(left: &Value, right: &Value) -> bool {
    values_equal_inner(left, right, &mut HashSet::new())
}

fn values_equal_inner(
    left: &Value,
    right: &Value,
    active_pairs: &mut HashSet<(u8, usize, usize)>,
) -> bool {
    use Value::*;
    match (left, right) {
        (Int(a), Int(b)) => a == b,
        (Float(a), Float(b)) => a == b,
        (Int(integer), Float(float)) => {
            compare_int_float(*integer, *float) == Some(std::cmp::Ordering::Equal)
        }
        (Float(float), Int(integer)) => {
            compare_int_float(*integer, *float) == Some(std::cmp::Ordering::Equal)
        }
        (Bool(a), Bool(b)) => a == b,
        (Str(a), Str(b)) => a == b,
        (None, None) => true,
        (List(a), List(b)) => {
            if Rc::ptr_eq(a, b) {
                return true;
            }
            let pair = (0, Rc::as_ptr(a) as usize, Rc::as_ptr(b) as usize);
            if !active_pairs.insert(pair) {
                return true;
            }
            let equal = match (a.try_borrow(), b.try_borrow()) {
                (Ok(left), Ok(right)) => {
                    left.len() == right.len()
                        && left
                            .iter()
                            .zip(right.iter())
                            .all(|(a, b)| values_equal_inner(a, b, active_pairs))
                }
                _ => false,
            };
            active_pairs.remove(&pair);
            equal
        }
        (Dict(a), Dict(b)) => {
            if Rc::ptr_eq(a, b) {
                return true;
            }
            let pair = (1, Rc::as_ptr(a) as usize, Rc::as_ptr(b) as usize);
            if !active_pairs.insert(pair) {
                return true;
            }
            let equal = match (a.try_borrow(), b.try_borrow()) {
                (Ok(left), Ok(right)) if left.len() == right.len() => {
                    left.iter().all(|(key, value)| {
                        right
                            .get(key)
                            .is_some_and(|other| values_equal_inner(value, other, active_pairs))
                    })
                }
                _ => false,
            };
            active_pairs.remove(&pair);
            equal
        }
        (Tuple(a), Tuple(b)) => {
            if Rc::ptr_eq(a, b) {
                return true;
            }
            let pair = (2, Rc::as_ptr(a) as usize, Rc::as_ptr(b) as usize);
            if !active_pairs.insert(pair) {
                return true;
            }
            let equal = a.len() == b.len()
                && a.iter()
                    .zip(b.iter())
                    .all(|(a, b)| values_equal_inner(a, b, active_pairs));
            active_pairs.remove(&pair);
            equal
        }
        _ => false,
    }
}

pub fn compare_values(a: &Value, b: &Value) -> std::cmp::Ordering {
    use Value::*;
    use std::cmp::Ordering;
    match (a, b) {
        (Int(x), Int(y)) => x.cmp(y),
        (Float(x), Float(y)) => x.total_cmp(y),
        (Int(x), Float(y)) => compare_int_float(*x, *y).unwrap_or(Ordering::Greater),
        (Float(x), Int(y)) => compare_int_float(*y, *x)
            .map(std::cmp::Ordering::reverse)
            .unwrap_or(Ordering::Less),
        (Str(x), Str(y)) => x.cmp(y),
        (Bool(x), Bool(y)) => x.cmp(y),
        _ => Ordering::Equal,
    }
}

fn native(
    name: &str,
    f: impl Fn(Vec<Value>, Vec<(String, Value)>) -> AzResult<Value> + 'static,
) -> Value {
    Value::NativeFunction {
        name: name.to_string(),
        func: Rc::new(f),
    }
}

/// Public constructor for a `NativeFunction` value.
///
/// Used by the native library loader (`azro-pkg::load_native_module`) to
/// wrap raw FFI function pointers into azro `Value`s. Embeddings that
/// want to register Rust callbacks from outside the interpreter can
/// also use this.
pub fn native_function(
    name: &str,
    f: impl Fn(Vec<Value>, Vec<(String, Value)>) -> AzResult<Value> + 'static,
) -> Value {
    native(name, f)
}

// =========================================================================
// Interpreter
// =========================================================================
pub struct Interpreter {
    pub globals: Scope,
    pub limits: RuntimeLimits,
    pub call_depth: usize,
    pub instruction_count: u64,
    return_value: Value,
    /// Directory of the script being executed (for local import resolution).
    pub script_dir: Option<std::path::PathBuf>,
    /// Variable maps of returned calls that were still shared with the values
    /// they handed to their caller; re-checked when later calls return.
    retired_frames: RetiredFrames,
}

impl Interpreter {
    pub fn new() -> Self {
        let limits = RuntimeLimits::default();
        let mut interp = Self {
            globals: Scope::new(),
            limits,
            call_depth: 0,
            instruction_count: 0,
            return_value: Value::None,
            script_dir: None,
            retired_frames: RetiredFrames::new(),
        };
        interp.register_builtins();
        interp
    }

    pub fn with_runtime_limits(limits: RuntimeLimits) -> Self {
        let mut interp = Self {
            globals: Scope::new(),
            limits,
            call_depth: 0,
            instruction_count: 0,
            return_value: Value::None,
            script_dir: None,
            retired_frames: RetiredFrames::new(),
        };
        interp.register_builtins();
        interp
    }

    fn tick(&mut self) -> AzResult<()> {
        self.instruction_count = self.instruction_count.saturating_add(1);
        if self.instruction_count > self.limits.max_instructions {
            return Err(RuntimeError::InstructionLimitExceeded {
                limit: self.limits.max_instructions,
            });
        }
        Ok(())
    }

    pub fn exec_module(&mut self, module: &Module) -> AzResult<()> {
        let _limits_scope = RuntimeLimitsScope::enter(self.limits.clone());
        let g = self.globals.clone();
        let result = (|| {
            for stmt in &module.stmts {
                self.exec_stmt(stmt, &g)?;
            }
            Ok(())
        })();
        // No call is running now, so this is the last chance to release frames
        // whose last user was dropped after the call that queued them.
        self.sweep_retired_frames(usize::MAX);
        result
    }

    fn exec_block(&mut self, stmts: &[Stmt], scope: &Scope) -> AzResult<()> {
        for s in stmts {
            self.exec_stmt(s, scope)?;
        }
        Ok(())
    }

    // ---------------- statements ----------------
    fn exec_stmt(&mut self, stmt: &Stmt, scope: &Scope) -> AzResult<()> {
        self.tick()?;
        match &stmt.node {
            StmtKind::Let { name, value, .. } => {
                let v = self.eval_expr(value, scope)?;
                scope.define(name, v);
            }
            StmtKind::LetDestruct { pattern, value } => {
                let v = self.eval_expr(value, scope)?;
                self.bind_destructure(pattern, v, scope)?;
            }
            StmtKind::Export { name } => {
                // For v0.1.0, `export` is a no-op marker — all module-level
                // bindings are importable. Future versions may restrict
                // imports to only `export`-ed bindings.
                // Verify the name exists to catch typos.
                if scope.get(name).is_none() && self.globals.get(name).is_none() {
                    return Err(RuntimeError::UndefinedName { name: name.clone() });
                }
            }
            StmtKind::Assign { target, value } => {
                let v = self.eval_expr(value, scope)?;
                self.assign_target(target, v, scope)?;
            }
            StmtKind::AugAssign { target, op, value } => {
                let cur = scope
                    .get(target)
                    .ok_or_else(|| RuntimeError::UndefinedName {
                        name: target.clone(),
                    })?;
                let rhs = self.eval_expr(value, scope)?;
                let new_val = self.apply_binop(*op, &cur, &rhs)?;
                if !scope.set(target, new_val) {
                    scope.define(target, scope.get(target).unwrap_or(Value::None));
                }
            }
            StmtKind::Return(expr) => {
                let v = match expr {
                    Some(e) => self.eval_expr(e, scope)?,
                    None => Value::None,
                };
                self.return_value = v;
                return Err(RuntimeError::Return);
            }
            StmtKind::Expr(e) => {
                self.eval_expr(e, scope)?;
            }
            StmtKind::FnDef(f) => {
                let func = Function {
                    name: f.name.clone(),
                    params: f.params.clone(),
                    body: f.body.clone(),
                    closure: scope.clone(),
                    is_async: f.is_async,
                };
                scope.define(&f.name, Value::Function(Rc::new(func)));
            }
            StmtKind::ClassDef(c) => {
                let class = self.build_class(c, scope)?;
                scope.define(&c.name, Value::Class(Rc::new(class)));
            }
            StmtKind::If {
                condition,
                then_body,
                elif_clauses,
                else_body,
            } => {
                let cond = self.eval_expr(condition, scope)?;
                if truthy(&cond)? {
                    self.exec_block(then_body, scope)?;
                } else {
                    let mut done = false;
                    for (ec, eb) in elif_clauses {
                        let v = self.eval_expr(ec, scope)?;
                        if truthy(&v)? {
                            self.exec_block(eb, scope)?;
                            done = true;
                            break;
                        }
                    }
                    if !done && let Some(eb) = else_body {
                        self.exec_block(eb, scope)?;
                    }
                }
            }
            StmtKind::While { condition, body } => loop {
                let c = self.eval_expr(condition, scope)?;
                if !truthy(&c)? {
                    break;
                }
                match self.exec_block(body, scope) {
                    Ok(()) => {}
                    Err(RuntimeError::Break) => break,
                    Err(RuntimeError::Continue) => continue,
                    Err(e) => return Err(e),
                }
            },
            StmtKind::Until { condition, body } => loop {
                let c = self.eval_expr(condition, scope)?;
                if truthy(&c)? {
                    break;
                }
                match self.exec_block(body, scope) {
                    Ok(()) => {}
                    Err(RuntimeError::Break) => break,
                    Err(RuntimeError::Continue) => continue,
                    Err(e) => return Err(e),
                }
            },
            StmtKind::Unless {
                condition,
                body,
                else_body,
            } => {
                let c = self.eval_expr(condition, scope)?;
                if !truthy(&c)? {
                    self.exec_block(body, scope)?;
                } else if let Some(eb) = else_body {
                    self.exec_block(eb, scope)?;
                }
            }
            StmtKind::Repeat { count, body } => {
                let cv = self.eval_expr(count, scope)?;
                let n = match cv {
                    Value::Int(n) => n,
                    _ => {
                        return Err(RuntimeError::TypeError {
                            msg: "repeat count must be int".into(),
                        });
                    }
                };
                for _ in 0..n {
                    match self.exec_block(body, scope) {
                        Ok(()) => {}
                        Err(RuntimeError::Break) => break,
                        Err(RuntimeError::Continue) => continue,
                        Err(e) => return Err(e),
                    }
                }
            }
            StmtKind::Match {
                expr,
                arms,
                else_body,
            } => {
                let val = self.eval_expr(expr, scope)?;
                let mut matched = false;
                for arm in arms {
                    let pv = self.eval_expr(&arm.pattern, scope)?;
                    if values_equal(&val, &pv) {
                        self.exec_block(&arm.body, scope)?;
                        matched = true;
                        break;
                    }
                }
                if !matched && let Some(eb) = else_body {
                    self.exec_block(eb, scope)?;
                }
            }
            StmtKind::For { name, iter, body } => {
                let iv = self.eval_expr(iter, scope)?;
                let items = iter_to_vec(&iv)?;
                for item in items {
                    scope.define(name, item);
                    match self.exec_block(body, scope) {
                        Ok(()) => {}
                        Err(RuntimeError::Break) => break,
                        Err(RuntimeError::Continue) => continue,
                        Err(e) => return Err(e),
                    }
                }
            }
            StmtKind::Break => return Err(RuntimeError::Break),
            StmtKind::Continue => return Err(RuntimeError::Continue),
            StmtKind::Pass => {}
            StmtKind::Try {
                body,
                catch_clause,
                finally_body,
            } => {
                let result = self.exec_block(body, scope);
                let result = match result {
                    Err(e)
                        if matches!(
                            e,
                            RuntimeError::Break
                                | RuntimeError::Continue
                                | RuntimeError::Return
                                | RuntimeError::ProcessExit { .. }
                        ) =>
                    {
                        if let Some(fin) = finally_body {
                            self.exec_block(fin, scope)?;
                        }
                        return Err(e);
                    }
                    Err(e) => {
                        if let Some(catch) = catch_clause {
                            if let Some(var) = &catch.err_var {
                                scope.define(var, Value::Str(e.to_string()));
                            }
                            self.exec_block(&catch.body, scope)
                        } else {
                            Err(e)
                        }
                    }
                    Ok(()) => Ok(()),
                };
                if let Some(fin) = finally_body {
                    self.exec_block(fin, scope)?;
                }
                return result;
            }
            StmtKind::Raise(expr) => {
                let v = self.eval_expr(expr, scope)?;
                let msg = match &v {
                    Value::Str(s) => s.clone(),
                    _ => v.to_string(),
                };
                return Err(RuntimeError::TypeError { msg });
            }
            StmtKind::Import { path, alias } => {
                let module_name = path.join(".");
                let alias_name = alias
                    .clone()
                    .unwrap_or_else(|| path.last().cloned().unwrap_or_default());
                let module = self.load_module(&module_name)?;
                scope.define(&alias_name, module);
            }
            StmtKind::FromImport { path, name, alias } => {
                let module_name = path.join(".");
                let module = self.load_module(&module_name)?;
                if let Value::Dict(map) = &module {
                    let key = OrdKey::Str(name.clone());
                    if let Some(v) = map.borrow().get(&key).cloned() {
                        let alias_name = alias.clone().unwrap_or_else(|| name.clone());
                        scope.define(&alias_name, v);
                        return Ok(());
                    }
                }
                return Err(RuntimeError::AttributeNotFound {
                    attr: name.clone(),
                    ty: module_name,
                });
            }
        }
        Ok(())
    }

    fn build_class(&mut self, c: &ClassDef, scope: &Scope) -> AzResult<Class> {
        let mut methods = HashMap::new();
        let mut fields = HashMap::new();
        let class_scope = Scope::child(scope);
        for stmt in &c.body {
            match &stmt.node {
                StmtKind::FnDef(f) => {
                    let func = Function {
                        name: f.name.clone(),
                        params: f.params.clone(),
                        body: f.body.clone(),
                        closure: class_scope.clone(),
                        is_async: f.is_async,
                    };
                    methods.insert(f.name.clone(), Value::Function(Rc::new(func)));
                }
                StmtKind::Let { name, value, .. } => {
                    let v = self.eval_expr(value, &class_scope)?;
                    fields.insert(name.clone(), v);
                }
                _ => {}
            }
        }
        let base = c.base.as_ref().and_then(|n| match scope.get(n) {
            Some(Value::Class(bc)) => Some(bc),
            _ => None,
        });
        Ok(Class {
            name: c.name.clone(),
            base,
            methods,
            fields,
        })
    }

    fn assign_target(&mut self, target: &AssignTarget, val: Value, scope: &Scope) -> AzResult<()> {
        match target {
            AssignTarget::Name(n) => {
                // Direct assignment always defines/updates the variable in the
                // current scope. This makes `let` truly optional — `x = 5`
                // works exactly like `let x = 5` (similar to Python locals).
                //
                // If the variable already exists in the current scope, we
                // update it. If it exists only in a parent scope, we create
                // a new local binding (shadowing the parent — like Python
                // locals, NOT like Python's `nonlocal`).
                //
                // To explicitly mutate a parent-scope variable, use `let`
                // at the parent level and then assign through a mutable
                // container (list/dict).
                scope.define(n, val);
            }
            AssignTarget::Index { object, index } => {
                let obj = self.eval_expr(object, scope)?;
                let idx = self.eval_expr(index, scope)?;
                match &obj {
                    Value::List(rc) => {
                        let i = as_int(&idx)?;
                        let mut list = rc.borrow_mut();
                        let len = list.len() as i64;
                        let real_i = if i < 0 { i + len } else { i };
                        if real_i < 0 || real_i >= len {
                            return Err(RuntimeError::IndexOutOfRange {
                                index: i,
                                len: len as usize,
                            });
                        }
                        list[real_i as usize] = val;
                    }
                    Value::Dict(rc) => {
                        let key = OrdKey::from_value(&idx)?;
                        let limits = self.limits.clone();
                        if rc.borrow().len() >= limits.max_collection_size
                            && !rc.borrow().contains_key(&key)
                        {
                            return Err(RuntimeError::SizeLimitExceeded {
                                limit: limits.max_collection_size,
                            });
                        }
                        rc.borrow_mut().insert(key, val);
                    }
                    _ => {
                        return Err(RuntimeError::TypeError {
                            msg: format!("{} does not support item assignment", type_name(&obj)),
                        });
                    }
                }
            }
            AssignTarget::Attr { object, field } => {
                let obj = self.eval_expr(object, scope)?;
                if let Value::Instance(rc) = &obj {
                    rc.borrow_mut().fields.insert(field.clone(), val);
                } else {
                    return Err(RuntimeError::TypeError {
                        msg: format!("{} does not support attribute assignment", type_name(&obj)),
                    });
                }
            }
        }
        Ok(())
    }

    /// Bind a destructuring pattern: `let [a, b] = list` or `let {k, k2} = dict`.
    fn bind_destructure(
        &mut self,
        pattern: &DestructPattern,
        val: Value,
        scope: &Scope,
    ) -> AzResult<()> {
        match pattern {
            DestructPattern::List { names, rest } => {
                let list = match &val {
                    Value::List(rc) => rc
                        .try_borrow()
                        .map_err(|_| RuntimeError::TypeError {
                            msg: "cannot destructure a mutably borrowed list".into(),
                        })?
                        .clone(),
                    Value::Tuple(rc) => rc.as_ref().clone(),
                    _ => {
                        return Err(RuntimeError::TypeError {
                            msg: format!("cannot destructure {} as a list", type_name(&val)),
                        });
                    }
                };
                if list.len() < names.len() || (rest.is_none() && list.len() != names.len()) {
                    return Err(RuntimeError::ValueError {
                        msg: format!(
                            "list destructuring expected {} value(s), got {}",
                            if rest.is_some() {
                                format!("at least {}", names.len())
                            } else {
                                names.len().to_string()
                            },
                            list.len()
                        ),
                    });
                }
                for (name, value) in names.iter().zip(list.iter()) {
                    scope.define(name, value.clone());
                }
                if let Some(rest_name) = rest {
                    let remaining = list[names.len()..].to_vec();
                    scope.define(rest_name, Value::List(Rc::new(RefCell::new(remaining))));
                }
            }
            DestructPattern::Dict { entries, rest } => {
                let dict = match &val {
                    Value::Dict(rc) => rc
                        .try_borrow()
                        .map_err(|_| RuntimeError::TypeError {
                            msg: "cannot destructure a mutably borrowed dictionary".into(),
                        })?
                        .clone(),
                    _ => {
                        return Err(RuntimeError::TypeError {
                            msg: format!("cannot destructure {} as a dict", type_name(&val)),
                        });
                    }
                };
                let mut consumed: std::collections::HashSet<OrdKey> =
                    std::collections::HashSet::new();
                for (key, alias) in entries {
                    let ok = OrdKey::Str(key.clone());
                    let value = dict
                        .get(&ok)
                        .cloned()
                        .ok_or_else(|| RuntimeError::KeyNotFound { key: key.clone() })?;
                    scope.define(alias, value);
                    consumed.insert(ok);
                }
                if let Some(rest_name) = rest {
                    let mut remaining: HashMap<OrdKey, Value> = HashMap::new();
                    for (k, v) in dict {
                        if !consumed.contains(&k) {
                            remaining.insert(k, v);
                        }
                    }
                    scope.define(rest_name, Value::Dict(Rc::new(RefCell::new(remaining))));
                }
            }
        }
        Ok(())
    }

    // ---------------- expressions ----------------
    pub fn eval_expr(&mut self, expr: &Expr, scope: &Scope) -> AzResult<Value> {
        self.tick()?;
        match &expr.node {
            ExprKind::Int(i) => Ok(Value::Int(*i)),
            ExprKind::Float(f) => Ok(Value::Float(*f)),
            ExprKind::Bool(b) => Ok(Value::Bool(*b)),
            ExprKind::Str(s) => Ok(Value::Str(s.clone())),
            ExprKind::InterpStr(parts) => {
                let mut result = String::new();
                let limits = self.limits.clone();
                for part in parts {
                    match part {
                        InterpPart::Lit(text) => result.push_str(text),
                        InterpPart::Var(name) => {
                            let segments = name.split('.').collect::<Vec<_>>();
                            let is_identifier_path = !segments.is_empty()
                                && segments.iter().all(|segment| {
                                    let mut chars = segment.chars();
                                    chars.next().is_some_and(|first| {
                                        unicode_ident::is_xid_start(first) || first == '_'
                                    }) && chars.all(|character| {
                                        unicode_ident::is_xid_continue(character)
                                            || character == '_'
                                    })
                                });

                            let value = if is_identifier_path {
                                let mut value = scope.get(segments[0]).ok_or_else(|| {
                                    RuntimeError::UndefinedName {
                                        name: segments[0].to_string(),
                                    }
                                })?;
                                for field in &segments[1..] {
                                    value = self.get_attr_value(&value, field)?;
                                }
                                value
                            } else {
                                let source = format!("__interp_expr__ = {}", name);
                                let module = parse_interpolation(name, &source)?;
                                let statement = module.stmts.first().ok_or_else(|| {
                                    RuntimeError::TypeError {
                                        msg: "interpolation expression is empty".into(),
                                    }
                                })?;
                                let expression = match &statement.node {
                                    StmtKind::Let { value, .. }
                                    | StmtKind::Assign { value, .. } => value,
                                    _ => {
                                        return Err(RuntimeError::TypeError {
                                            msg: "invalid interpolation expression".into(),
                                        });
                                    }
                                };
                                self.eval_expr(expression, scope)?
                            };

                            result.push_str(&format_value(&value));
                        }
                    }

                    if result.chars().count() > limits.max_string_length {
                        return Err(RuntimeError::SizeLimitExceeded {
                            limit: limits.max_string_length,
                        });
                    }
                }
                Ok(Value::Str(result))
            }
            ExprKind::None => Ok(Value::None),
            ExprKind::Name(n) => scope
                .get(n)
                .ok_or_else(|| RuntimeError::UndefinedName { name: n.clone() }),
            ExprKind::BinOp { left, op, right } => {
                if matches!(op, BinOp::And) {
                    let l = self.eval_expr(left, scope)?;
                    if !truthy(&l)? {
                        return Ok(l);
                    }
                    return self.eval_expr(right, scope);
                }
                if matches!(op, BinOp::Or) {
                    let l = self.eval_expr(left, scope)?;
                    if truthy(&l)? {
                        return Ok(l);
                    }
                    return self.eval_expr(right, scope);
                }
                let l = self.eval_expr(left, scope)?;
                let r = self.eval_expr(right, scope)?;
                self.apply_binop(*op, &l, &r)
            }
            ExprKind::UnaryOp { op, operand } => {
                let v = self.eval_expr(operand, scope)?;
                self.apply_unaryop(*op, &v)
            }
            ExprKind::Call {
                callee,
                args,
                kwargs,
            } => self.eval_call(callee, args, kwargs, scope),
            ExprKind::Attr { object, field } => {
                let obj = self.eval_expr(object, scope)?;
                self.get_attr(&obj, field)
            }
            ExprKind::Index { object, index } => {
                let obj = self.eval_expr(object, scope)?;
                let idx = self.eval_expr(index, scope)?;
                self.do_index(&obj, &idx)
            }
            ExprKind::Slice {
                object,
                start,
                end,
                step,
            } => {
                // Left to right, each once, before any check.
                let obj = self.eval_expr(object, scope)?;
                let start = match start {
                    Some(bound) => Some(self.eval_expr(bound, scope)?),
                    None => None,
                };
                let end = match end {
                    Some(bound) => Some(self.eval_expr(bound, scope)?),
                    None => None,
                };
                let step = match step {
                    Some(bound) => Some(self.eval_expr(bound, scope)?),
                    None => None,
                };
                self.do_slice(&obj, start.as_ref(), end.as_ref(), step.as_ref())
            }
            ExprKind::Range { start, end } => {
                // Left to right, once each, then the two conversions in that
                // order: a range of a float raises after both were evaluated.
                let start = self.eval_expr(start, scope)?;
                let end = self.eval_expr(end, scope)?;
                let start = as_int(&start)?;
                let end = as_int(&end)?;
                integer_range(start, end, 1, true)
            }
            ExprKind::List(items) => {
                let limits = self.limits.clone();
                if items.len() > limits.max_collection_size {
                    return Err(RuntimeError::SizeLimitExceeded {
                        limit: limits.max_collection_size,
                    });
                }
                let mut out = Vec::new();
                out.try_reserve_exact(items.len()).map_err(|_| {
                    RuntimeError::SizeLimitExceeded {
                        limit: limits.max_collection_size,
                    }
                })?;
                for e in items {
                    out.push(self.eval_expr(e, scope)?);
                }
                Ok(Value::List(Rc::new(RefCell::new(out))))
            }
            ExprKind::Tuple(items) => {
                let limits = self.limits.clone();
                if items.len() > limits.max_collection_size {
                    return Err(RuntimeError::SizeLimitExceeded {
                        limit: limits.max_collection_size,
                    });
                }
                let mut out = Vec::new();
                out.try_reserve_exact(items.len()).map_err(|_| {
                    RuntimeError::SizeLimitExceeded {
                        limit: limits.max_collection_size,
                    }
                })?;
                for e in items {
                    out.push(self.eval_expr(e, scope)?);
                }
                Ok(Value::Tuple(Rc::new(out)))
            }
            ExprKind::Dict(pairs) => {
                let limits = self.limits.clone();
                if pairs.len() > limits.max_collection_size {
                    return Err(RuntimeError::SizeLimitExceeded {
                        limit: limits.max_collection_size,
                    });
                }
                let mut map = HashMap::new();
                map.try_reserve(pairs.len())
                    .map_err(|_| RuntimeError::SizeLimitExceeded {
                        limit: limits.max_collection_size,
                    })?;
                for (k, v) in pairs {
                    let kv = self.eval_expr(k, scope)?;
                    let vv = self.eval_expr(v, scope)?;
                    let ok = OrdKey::from_value(&kv)?;
                    map.insert(ok, vv);
                }
                Ok(Value::Dict(Rc::new(RefCell::new(map))))
            }
            ExprKind::Lambda { params, body } => {
                let func = Function {
                    name: "<lambda>".into(),
                    params: params.clone(),
                    body: vec![Spanned::new(
                        StmtKind::Return(Some((**body).clone())),
                        body.span,
                    )],
                    closure: scope.clone(),
                    is_async: false,
                };
                Ok(Value::Function(Rc::new(func)))
            }
            ExprKind::IfExpr {
                condition,
                then_expr,
                else_expr,
            } => {
                let c = self.eval_expr(condition, scope)?;
                if truthy(&c)? {
                    self.eval_expr(then_expr, scope)
                } else {
                    self.eval_expr(else_expr, scope)
                }
            }
            ExprKind::Await(inner) => self.eval_expr(inner, scope),
            ExprKind::Pipeline {
                input,
                callee,
                extra_args,
            } => {
                // `input |> callee` desugars to `callee(input, ...extra_args)`.
                let input_val = self.eval_expr(input, scope)?;
                let callee_val = self.eval_expr(callee, scope)?;
                let mut arg_vals = vec![input_val];
                for a in extra_args {
                    arg_vals.push(self.eval_expr(a, scope)?);
                }
                self.call_value(callee_val, arg_vals, vec![])
            }
            ExprKind::NullCoalesce { left, right } => {
                let l = self.eval_expr(left, scope)?;
                match &l {
                    Value::None => self.eval_expr(right, scope),
                    _ => Ok(l),
                }
            }
        }
    }

    fn eval_call(
        &mut self,
        callee: &Expr,
        args: &[Expr],
        kwargs: &[(String, Expr)],
        scope: &Scope,
    ) -> AzResult<Value> {
        // Method-call on an instance: bind `self` automatically.
        if let ExprKind::Attr { object, field } = &callee.node {
            let obj = self.eval_expr(object, scope)?;
            match &obj {
                Value::Instance(_) => {
                    if let Some(method) = self.lookup_instance_attr(&obj, field)? {
                        let mut all = vec![obj];
                        for a in args {
                            all.push(self.eval_expr(a, scope)?);
                        }
                        let mut kw = Vec::with_capacity(kwargs.len());
                        for (k, v) in kwargs {
                            kw.push((k.clone(), self.eval_expr(v, scope)?));
                        }
                        return self.call_value(method, all, kw);
                    }
                    return Err(RuntimeError::AttributeNotFound {
                        attr: field.clone(),
                        ty: type_name(&obj),
                    });
                }
                _ => {
                    let f = self.get_attr(&obj, field)?;
                    let mut arg_vals = Vec::with_capacity(args.len());
                    for a in args {
                        arg_vals.push(self.eval_expr(a, scope)?);
                    }
                    let mut kw_vals = Vec::with_capacity(kwargs.len());
                    for (k, v) in kwargs {
                        kw_vals.push((k.clone(), self.eval_expr(v, scope)?));
                    }
                    return self.call_value(f, arg_vals, kw_vals);
                }
            }
        }
        let f = self.eval_expr(callee, scope)?;
        let mut arg_vals = Vec::with_capacity(args.len());
        for a in args {
            arg_vals.push(self.eval_expr(a, scope)?);
        }
        let mut kw_vals = Vec::with_capacity(kwargs.len());
        for (k, v) in kwargs {
            kw_vals.push((k.clone(), self.eval_expr(v, scope)?));
        }
        self.call_value(f, arg_vals, kw_vals)
    }

    fn call_value(
        &mut self,
        val: Value,
        args: Vec<Value>,
        kwargs: Vec<(String, Value)>,
    ) -> AzResult<Value> {
        match val {
            Value::Function(f) => self.call_function(f, args, kwargs),
            Value::NativeFunction { name, .. } if name == "__azro_input__" => {
                self.call_input(args, kwargs)
            }
            Value::NativeFunction { func, .. } => func(args, kwargs),
            Value::CallbackNative { func, .. } => {
                // The native calls function values through the call path of
                // this interpreter: the closure holds the only borrow of it.
                let mut call = |callee: Value, call_args: Vec<Value>| {
                    self.call_value(callee, call_args, Vec::new())
                };
                func(args, kwargs, &mut call)
            }
            Value::Class(c) => self.call_class(c, args, kwargs),
            _ => Err(RuntimeError::NotCallable {
                name: type_name(&val),
            }),
        }
    }

    fn call_input(&mut self, args: Vec<Value>, kwargs: Vec<(String, Value)>) -> AzResult<Value> {
        if args.len() > 2 {
            return Err(RuntimeError::WrongArgCount {
                expected: 2,
                got: args.len(),
            });
        }
        if let Some((key, _)) = kwargs.first() {
            return Err(RuntimeError::TypeError {
                msg: format!(
                    "input() accepts a rule map as its second argument; unexpected option '{}'",
                    key
                ),
            });
        }

        let prompt = args.first().map(format_value).unwrap_or_default();
        let mut rules = HashMap::<String, Value>::new();

        if let Some(config) = args.get(1) {
            let Value::Dict(values) = config else {
                return Err(RuntimeError::TypeError {
                    msg: "input() rule configuration must be a dictionary".into(),
                });
            };
            let values = values.try_borrow().map_err(|_| RuntimeError::TypeError {
                msg: "input() cannot read a mutably borrowed rule map".into(),
            })?;
            for (key, value) in values.iter() {
                let OrdKey::Str(name) = key else {
                    return Err(RuntimeError::TypeError {
                        msg: "input() rule names must be strings".into(),
                    });
                };
                if !matches!(
                    name.as_str(),
                    "trim"
                        | "required"
                        | "default"
                        | "normalize"
                        | "convert"
                        | "validate"
                        | "attempts"
                ) {
                    return Err(RuntimeError::TypeError {
                        msg: format!("input() does not recognize rule '{}'", name),
                    });
                }
                rules.insert(name.clone(), value.clone());
            }
        }

        let trim = match rules.get("trim") {
            Some(Value::Bool(value)) => *value,
            Some(_) => {
                return Err(RuntimeError::TypeError {
                    msg: "input rule 'trim' must be a boolean".into(),
                });
            }
            None => false,
        };
        let required = match rules.get("required") {
            Some(Value::Bool(value)) => *value,
            Some(_) => {
                return Err(RuntimeError::TypeError {
                    msg: "input rule 'required' must be a boolean".into(),
                });
            }
            None => false,
        };
        let attempts = match rules.get("attempts") {
            Some(Value::Int(value)) if *value >= 0 && *value <= 100_000 => *value as usize,
            Some(Value::Int(_)) => {
                return Err(RuntimeError::ValueError {
                    msg: "input rule 'attempts' must be between 0 and 100000".into(),
                });
            }
            Some(_) => {
                return Err(RuntimeError::TypeError {
                    msg: "input rule 'attempts' must be an integer".into(),
                });
            }
            None => 1,
        };

        let default = rules.get("default").cloned();
        let normalize = rules.get("normalize").cloned();
        let convert = rules.get("convert").cloned();
        let validate = rules.get("validate").cloned();

        for (name, callback) in [
            ("normalize", normalize.as_ref()),
            ("convert", convert.as_ref()),
            ("validate", validate.as_ref()),
        ] {
            if let Some(callback) = callback
                && !is_callable(callback)
            {
                return Err(RuntimeError::TypeError {
                    msg: format!("input rule '{}' must be callable", name),
                });
            }
        }

        let mut attempt = 0usize;
        loop {
            attempt = attempt.saturating_add(1);
            print!("{}", prompt);
            use std::io::Write;
            std::io::stdout()
                .flush()
                .map_err(|error| RuntimeError::OperationFailed {
                    msg: format!("input: failed to flush prompt: {}", error),
                })?;

            let raw = read_input_line()?;
            let raw = if trim { raw.trim().to_owned() } else { raw };
            let use_default = raw.is_empty() && default.is_some();

            let result = (|| -> AzResult<Value> {
                let mut value = if use_default {
                    default.clone().unwrap_or(Value::Str(raw.clone()))
                } else {
                    Value::Str(raw.clone())
                };

                if required && matches!(&value, Value::Str(text) if text.is_empty()) {
                    return Err(RuntimeError::ValueError {
                        msg: "a value is required".into(),
                    });
                }

                // Generic rule pipeline:
                // raw text -> normalize -> convert -> validate.
                // A default is already a value, so it skips text-only stages.
                if !use_default {
                    if let Some(normalizer) = &normalize {
                        value = self.call_value(normalizer.clone(), vec![value], Vec::new())?;
                        if !matches!(&value, Value::Str(_)) {
                            return Err(RuntimeError::OperationFailed {
                                msg: "input: rule 'normalize' must return text".into(),
                            });
                        }
                    }
                    if required && matches!(&value, Value::Str(text) if text.is_empty()) {
                        return Err(RuntimeError::ValueError {
                            msg: "a value is required".into(),
                        });
                    }
                    if let Some(converter) = &convert {
                        value = self.call_value(converter.clone(), vec![value], Vec::new())?;
                    }
                }

                if let Some(validator) = &validate {
                    match self.call_value(validator.clone(), vec![value.clone()], Vec::new())? {
                        Value::None | Value::Bool(true) => {}
                        Value::Bool(false) => {
                            return Err(RuntimeError::ValueError {
                                msg: "value rejected by input validator".into(),
                            });
                        }
                        Value::Str(message) if message.is_empty() => {}
                        Value::Str(message) => {
                            return Err(RuntimeError::ValueError { msg: message });
                        }
                        other => {
                            return Err(RuntimeError::OperationFailed {
                                msg: format!(
                                    "input: validator must return null, bool, or an error message; got {}",
                                    type_name(&other)
                                ),
                            });
                        }
                    }
                }

                Ok(value)
            })();

            match result {
                Ok(value) => return Ok(value),
                Err(error) => {
                    let message = input_retry_message(error)?;
                    if attempts != 0 && attempt >= attempts {
                        return Err(RuntimeError::ValueError {
                            msg: format!(
                                "input rejected after {} attempt(s): {}",
                                attempts, message
                            ),
                        });
                    }
                    println!("  {}", message);
                }
            }
        }
    }

    /// Called when a call returns, with the scope of the call that just ended.
    /// The frame is queued unless this call held its last reference, and the
    /// queued frames are then checked together.
    fn release_call_frame(&mut self, scope: Scope) {
        let frame = Rc::downgrade(&scope.vars);
        drop(scope);
        if frame.strong_count() > 0 {
            self.retired_frames.push_back(frame);
        }
        self.sweep_retired_frames(RETIRED_FRAME_SWEEP_BUDGET);
    }

    /// Check up to `budget` queued frames together, oldest first.  A frame
    /// that is still in use goes to the back of the queue.
    fn sweep_retired_frames(&mut self, budget: usize) {
        let checks = budget.min(self.retired_frames.len());
        let mut frames: Vec<FrameMap> = Vec::new();
        for _ in 0..checks {
            if let Some(vars) = self
                .retired_frames
                .pop_front()
                .and_then(|weak| weak.upgrade())
            {
                frames.push(vars);
            }
        }
        let in_use = release_orphaned_frames(&frames);
        for (vars, in_use) in frames.into_iter().zip(in_use) {
            if in_use {
                self.retired_frames.push_back(Rc::downgrade(&vars));
            }
        }
    }

    fn call_function(
        &mut self,
        func: Rc<Function>,
        args: Vec<Value>,
        kwargs: Vec<(String, Value)>,
    ) -> AzResult<Value> {
        self.call_depth += 1;
        if self.call_depth > self.limits.max_call_depth {
            self.call_depth -= 1;
            return Err(RuntimeError::StackOverflow {
                max: self.limits.max_call_depth,
            });
        }
        let prev_return = std::mem::replace(&mut self.return_value, Value::None);
        // The scope outlives the call so that it can be released afterwards.
        let scope = Scope::child(&func.closure);
        let result = (|| {
            if args.len() > func.params.len() {
                return Err(RuntimeError::WrongArgCount {
                    expected: func.params.len(),
                    got: args.len(),
                });
            }

            let mut keyword_values = HashMap::new();
            for (name, value) in &kwargs {
                if keyword_values.insert(name.as_str(), value).is_some() {
                    return Err(RuntimeError::TypeError {
                        msg: format!("keyword argument '{}' was supplied more than once", name),
                    });
                }
                if !func.params.iter().any(|param| param.name == *name) {
                    return Err(RuntimeError::TypeError {
                        msg: format!(
                            "{}() got an unexpected keyword argument '{}'",
                            func.name, name
                        ),
                    });
                }
            }

            for (index, param) in func.params.iter().take(args.len()).enumerate() {
                if keyword_values.contains_key(param.name.as_str()) {
                    return Err(RuntimeError::TypeError {
                        msg: format!(
                            "{}() got multiple values for argument '{}'",
                            func.name, param.name
                        ),
                    });
                }
                let _ = index;
            }

            for (index, param) in func.params.iter().enumerate() {
                let value = if let Some(positional) = args.get(index) {
                    positional.clone()
                } else if let Some(keyword) = keyword_values.get(param.name.as_str()) {
                    (*keyword).clone()
                } else if let Some(default) = &param.default {
                    self.eval_expr(default, &scope)?
                } else {
                    return Err(RuntimeError::WrongArgCount {
                        expected: func.params.len(),
                        got: args.len() + kwargs.len(),
                    });
                };
                scope.define(&param.name, value);
            }
            match self.exec_block(&func.body, &scope) {
                Ok(()) => Ok(Value::None),
                Err(RuntimeError::Return) => {
                    Ok(std::mem::replace(&mut self.return_value, Value::None))
                }
                Err(error) => Err(error),
            }
        })();
        self.release_call_frame(scope);
        self.return_value = prev_return;
        self.call_depth -= 1;
        result
    }

    fn call_class(
        &mut self,
        class: Rc<Class>,
        args: Vec<Value>,
        kwargs: Vec<(String, Value)>,
    ) -> AzResult<Value> {
        let inst = Instance {
            class: class.clone(),
            fields: HashMap::new(),
        };
        let inst_val = Value::Instance(Rc::new(RefCell::new(inst)));
        if let Some(init) = lookup_class_method(&class, "__init__") {
            let mut all = vec![inst_val.clone()];
            all.extend(args);
            self.call_value(init, all, kwargs)?;
        } else if !args.is_empty() || !kwargs.is_empty() {
            return Err(RuntimeError::WrongArgCount {
                expected: 0,
                got: args.len() + kwargs.len(),
            });
        }
        Ok(inst_val)
    }

    // ---------------- binary / unary ops ----------------
    fn apply_binop(&mut self, op: BinOp, l: &Value, r: &Value) -> AzResult<Value> {
        use Value::*;
        // `in` / `not in`
        if matches!(op, BinOp::In | BinOp::NotIn) {
            let contains = match r {
                List(rc) => rc.borrow().iter().any(|v| values_equal(v, l)),
                Tuple(rc) => rc.iter().any(|v| values_equal(v, l)),
                Dict(rc) => {
                    let k = OrdKey::from_value(l)?;
                    rc.borrow().contains_key(&k)
                }
                Str(s) => {
                    if let Str(needle) = l {
                        s.contains(needle.as_str())
                    } else {
                        return Err(RuntimeError::TypeError {
                            msg: "'in <str>' requires str operand".into(),
                        });
                    }
                }
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: format!("cannot use 'in' on {}", type_name(r)),
                    });
                }
            };
            return Ok(Bool(if matches!(op, BinOp::In) {
                contains
            } else {
                !contains
            }));
        }
        if matches!(op, BinOp::Is | BinOp::IsNot) {
            let same = match (l, r) {
                (None, None) => true,
                (List(a), List(b)) => Rc::ptr_eq(a, b),
                (Dict(a), Dict(b)) => Rc::ptr_eq(a, b),
                (Tuple(a), Tuple(b)) => Rc::ptr_eq(a, b),
                (Function(a), Function(b)) => Rc::ptr_eq(a, b),
                (Instance(a), Instance(b)) => Rc::ptr_eq(a, b),
                (Class(a), Class(b)) => Rc::ptr_eq(a, b),
                (Int(a), Int(b)) => a == b,
                (Bool(a), Bool(b)) => a == b,
                (Str(a), Str(b)) => a == b,
                _ => false,
            };
            return Ok(Bool(if matches!(op, BinOp::Is) { same } else { !same }));
        }
        // numeric ops
        match (l, r) {
            (Int(a), Int(b)) => Ok(match op {
                BinOp::Add => Int(a.wrapping_add(*b)),
                BinOp::Sub => Int(a.wrapping_sub(*b)),
                BinOp::Mul => Int(a.wrapping_mul(*b)),
                BinOp::Div => {
                    if *b == 0 {
                        return Err(RuntimeError::ArithmeticError {
                            msg: "division by zero".into(),
                        });
                    }
                    Float(*a as f64 / *b as f64)
                }
                BinOp::FloorDiv => {
                    let Some((quotient, _)) = floor_div_rem_i64(*a, *b) else {
                        return Err(RuntimeError::ArithmeticError {
                            msg: if *b == 0 {
                                "division by zero".into()
                            } else {
                                "integer division overflow".into()
                            },
                        });
                    };
                    Int(quotient)
                }
                BinOp::Mod => {
                    let Some((_, remainder)) = floor_div_rem_i64(*a, *b) else {
                        return Err(RuntimeError::ArithmeticError {
                            msg: if *b == 0 {
                                "modulo by zero".into()
                            } else {
                                "integer modulo overflow".into()
                            },
                        });
                    };
                    Int(remainder)
                }
                BinOp::Pow => {
                    if *b < 0 {
                        Float((*a as f64).powf(*b as f64))
                    } else {
                        Int(wrapping_pow_i64(*a, *b as u64))
                    }
                }
                BinOp::BitAnd => Int(a & b),
                BinOp::BitOr => Int(a | b),
                BinOp::BitXor => Int(a ^ b),
                BinOp::Shl | BinOp::Shr => {
                    if !(0..64).contains(b) {
                        return Err(RuntimeError::ValueError {
                            msg: format!("shift count must be in 0..64, got {}", b),
                        });
                    }
                    if matches!(op, BinOp::Shl) {
                        Int(a.wrapping_shl(*b as u32))
                    } else {
                        Int(a.wrapping_shr(*b as u32))
                    }
                }
                BinOp::Eq => Bool(a == b),
                BinOp::Ne => Bool(a != b),
                BinOp::Lt => Bool(a < b),
                BinOp::Le => Bool(a <= b),
                BinOp::Gt => Bool(a > b),
                BinOp::Ge => Bool(a >= b),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: format!("unsupported operator on int: {:?}", op),
                    });
                }
            }),
            (Float(a), Float(b)) => Ok(match op {
                BinOp::Add => Float(a + b),
                BinOp::Sub => Float(a - b),
                BinOp::Mul => Float(a * b),
                BinOp::Div => {
                    if *b == 0.0 {
                        return Err(RuntimeError::ArithmeticError {
                            msg: "division by zero".into(),
                        });
                    }
                    Float(a / b)
                }
                BinOp::FloorDiv => {
                    if *b == 0.0 {
                        return Err(RuntimeError::ArithmeticError {
                            msg: "division by zero".into(),
                        });
                    }
                    Float((a / b).floor())
                }
                BinOp::Mod => {
                    if *b == 0.0 {
                        return Err(RuntimeError::ArithmeticError {
                            msg: "modulo by zero".into(),
                        });
                    }
                    Float(a - b * (a / b).floor())
                }
                BinOp::Pow => Float(a.powf(*b)),
                BinOp::Eq => Bool(a == b),
                BinOp::Ne => Bool(a != b),
                BinOp::Lt => Bool(a < b),
                BinOp::Le => Bool(a <= b),
                BinOp::Gt => Bool(a > b),
                BinOp::Ge => Bool(a >= b),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: format!("unsupported operator on float: {:?}", op),
                    });
                }
            }),
            (Int(a), Float(b)) => Ok(match op {
                BinOp::Add => Float(*a as f64 + b),
                BinOp::Sub => Float(*a as f64 - b),
                BinOp::Mul => Float(*a as f64 * b),
                BinOp::Div => {
                    if *b == 0.0 {
                        return Err(RuntimeError::ArithmeticError {
                            msg: "division by zero".into(),
                        });
                    }
                    Float(*a as f64 / b)
                }
                BinOp::FloorDiv => {
                    if *b == 0.0 {
                        return Err(RuntimeError::ArithmeticError {
                            msg: "division by zero".into(),
                        });
                    }
                    Float((*a as f64 / b).floor())
                }
                BinOp::Mod => {
                    if *b == 0.0 {
                        return Err(RuntimeError::ArithmeticError {
                            msg: "modulo by zero".into(),
                        });
                    }
                    Float(*a as f64 - b * (*a as f64 / b).floor())
                }
                BinOp::Pow => Float((*a as f64).powf(*b)),
                BinOp::Eq => Bool((*a as f64) == *b),
                BinOp::Ne => Bool((*a as f64) != *b),
                BinOp::Lt => Bool((*a as f64) < *b),
                BinOp::Le => Bool((*a as f64) <= *b),
                BinOp::Gt => Bool((*a as f64) > *b),
                BinOp::Ge => Bool((*a as f64) >= *b),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: format!("unsupported operator on int/float: {:?}", op),
                    });
                }
            }),
            (Float(a), Int(b)) => Ok(match op {
                BinOp::Add => Float(a + *b as f64),
                BinOp::Sub => Float(a - *b as f64),
                BinOp::Mul => Float(a * *b as f64),
                BinOp::Div => {
                    if *b == 0 {
                        return Err(RuntimeError::ArithmeticError {
                            msg: "division by zero".into(),
                        });
                    }
                    Float(a / *b as f64)
                }
                BinOp::FloorDiv => {
                    if *b == 0 {
                        return Err(RuntimeError::ArithmeticError {
                            msg: "division by zero".into(),
                        });
                    }
                    Float((a / *b as f64).floor())
                }
                BinOp::Mod => {
                    if *b == 0 {
                        return Err(RuntimeError::ArithmeticError {
                            msg: "modulo by zero".into(),
                        });
                    }
                    Float(a - (*b as f64) * (a / *b as f64).floor())
                }
                BinOp::Pow => Float(a.powf(*b as f64)),
                BinOp::Eq => Bool(*a == *b as f64),
                BinOp::Ne => Bool(*a != *b as f64),
                BinOp::Lt => Bool(*a < *b as f64),
                BinOp::Le => Bool(*a <= *b as f64),
                BinOp::Gt => Bool(*a > *b as f64),
                BinOp::Ge => Bool(*a >= *b as f64),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: format!("unsupported operator on float/int: {:?}", op),
                    });
                }
            }),
            (Bool(a), Bool(b)) => Ok(match op {
                BinOp::Eq => Bool(a == b),
                BinOp::Ne => Bool(a != b),
                BinOp::BitAnd => Bool(*a & *b),
                BinOp::BitOr => Bool(*a | *b),
                BinOp::BitXor => Bool(*a ^ *b),
                _ => {
                    let l = Int(if *a { 1 } else { 0 });
                    let r = Int(if *b { 1 } else { 0 });
                    return self.apply_binop(op, &l, &r);
                }
            }),
            (Str(a), Str(b)) => Ok(match op {
                BinOp::Add => {
                    let limits = self.limits.clone();
                    let new_len = a.chars().count().checked_add(b.chars().count()).ok_or(
                        RuntimeError::SizeLimitExceeded {
                            limit: limits.max_string_length,
                        },
                    )?;
                    if new_len > limits.max_string_length {
                        return Err(RuntimeError::SizeLimitExceeded {
                            limit: limits.max_string_length,
                        });
                    }
                    let byte_len =
                        a.len()
                            .checked_add(b.len())
                            .ok_or(RuntimeError::SizeLimitExceeded {
                                limit: limits.max_string_length,
                            })?;
                    let mut s = String::new();
                    s.try_reserve_exact(byte_len)
                        .map_err(|_| RuntimeError::SizeLimitExceeded {
                            limit: limits.max_string_length,
                        })?;
                    s.push_str(a);
                    s.push_str(b);
                    Str(s)
                }
                BinOp::Eq => Bool(a == b),
                BinOp::Ne => Bool(a != b),
                BinOp::Lt => Bool(a < b),
                BinOp::Le => Bool(a <= b),
                BinOp::Gt => Bool(a > b),
                BinOp::Ge => Bool(a >= b),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: format!("unsupported operator on str: {:?}", op),
                    });
                }
            }),
            // String repetition: "abc" * 3 → "abcabcabc"
            (Str(a), Int(n)) => Ok(match op {
                BinOp::Mul => {
                    let limits = self.limits.clone();
                    if a.is_empty() || *n <= 0 {
                        Str(String::new())
                    } else {
                        let count =
                            usize::try_from(*n).map_err(|_| RuntimeError::SizeLimitExceeded {
                                limit: limits.max_string_length,
                            })?;
                        let new_len = a.chars().count().checked_mul(count).ok_or(
                            RuntimeError::SizeLimitExceeded {
                                limit: limits.max_string_length,
                            },
                        )?;
                        if new_len > limits.max_string_length {
                            return Err(RuntimeError::SizeLimitExceeded {
                                limit: limits.max_string_length,
                            });
                        }
                        let byte_len =
                            a.len()
                                .checked_mul(count)
                                .ok_or(RuntimeError::SizeLimitExceeded {
                                    limit: limits.max_string_length,
                                })?;
                        let mut s = String::new();
                        s.try_reserve_exact(byte_len).map_err(|_| {
                            RuntimeError::SizeLimitExceeded {
                                limit: limits.max_string_length,
                            }
                        })?;
                        for _ in 0..count {
                            s.push_str(a);
                        }
                        Str(s)
                    }
                }
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: format!("unsupported operator on str and int: {:?}", op),
                    });
                }
            }),
            // String repetition (commutative): 3 * "abc" → "abcabcabc"
            (Int(n), Str(a)) => Ok(match op {
                BinOp::Mul => {
                    let limits = self.limits.clone();
                    if a.is_empty() || *n <= 0 {
                        Str(String::new())
                    } else {
                        let count =
                            usize::try_from(*n).map_err(|_| RuntimeError::SizeLimitExceeded {
                                limit: limits.max_string_length,
                            })?;
                        let new_len = a.chars().count().checked_mul(count).ok_or(
                            RuntimeError::SizeLimitExceeded {
                                limit: limits.max_string_length,
                            },
                        )?;
                        if new_len > limits.max_string_length {
                            return Err(RuntimeError::SizeLimitExceeded {
                                limit: limits.max_string_length,
                            });
                        }
                        let byte_len =
                            a.len()
                                .checked_mul(count)
                                .ok_or(RuntimeError::SizeLimitExceeded {
                                    limit: limits.max_string_length,
                                })?;
                        let mut s = String::new();
                        s.try_reserve_exact(byte_len).map_err(|_| {
                            RuntimeError::SizeLimitExceeded {
                                limit: limits.max_string_length,
                            }
                        })?;
                        for _ in 0..count {
                            s.push_str(a);
                        }
                        Str(s)
                    }
                }
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: format!("unsupported operator on int and str: {:?}", op),
                    });
                }
            }),
            (List(a), List(b)) => Ok(match op {
                BinOp::Add => {
                    let limits = self.limits.clone();
                    let left = a.try_borrow().map_err(|_| RuntimeError::TypeError {
                        msg: "cannot concatenate a mutably borrowed list".into(),
                    })?;
                    let right = b.try_borrow().map_err(|_| RuntimeError::TypeError {
                        msg: "cannot concatenate a mutably borrowed list".into(),
                    })?;
                    let combined_len = left.len().checked_add(right.len()).ok_or(
                        RuntimeError::SizeLimitExceeded {
                            limit: limits.max_collection_size,
                        },
                    )?;
                    if combined_len > limits.max_collection_size {
                        return Err(RuntimeError::SizeLimitExceeded {
                            limit: limits.max_collection_size,
                        });
                    }
                    let mut combined = Vec::new();
                    combined.try_reserve_exact(combined_len).map_err(|_| {
                        RuntimeError::SizeLimitExceeded {
                            limit: limits.max_collection_size,
                        }
                    })?;
                    combined.extend(left.iter().cloned());
                    combined.extend(right.iter().cloned());
                    List(Rc::new(RefCell::new(combined)))
                }
                BinOp::Eq => Bool(values_equal(l, r)),
                BinOp::Ne => Bool(!values_equal(l, r)),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: format!("unsupported operator on list: {:?}", op),
                    });
                }
            }),
            // List repetition: [1,2] * 3 → [1,2,1,2,1,2]
            (List(a), Int(n)) => Ok(match op {
                BinOp::Mul => {
                    let limits = self.limits.clone();
                    let src = a.try_borrow().map_err(|_| RuntimeError::TypeError {
                        msg: "cannot repeat a mutably borrowed list".into(),
                    })?;
                    if src.is_empty() || *n <= 0 {
                        List(Rc::new(RefCell::new(Vec::new())))
                    } else {
                        let count =
                            usize::try_from(*n).map_err(|_| RuntimeError::SizeLimitExceeded {
                                limit: limits.max_collection_size,
                            })?;
                        let new_len = src.len().checked_mul(count).ok_or(
                            RuntimeError::SizeLimitExceeded {
                                limit: limits.max_collection_size,
                            },
                        )?;
                        if new_len > limits.max_collection_size {
                            return Err(RuntimeError::SizeLimitExceeded {
                                limit: limits.max_collection_size,
                            });
                        }
                        let mut out = Vec::new();
                        out.try_reserve_exact(new_len).map_err(|_| {
                            RuntimeError::SizeLimitExceeded {
                                limit: limits.max_collection_size,
                            }
                        })?;
                        for _ in 0..count {
                            out.extend(src.iter().cloned());
                        }
                        List(Rc::new(RefCell::new(out)))
                    }
                }
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: format!("unsupported operator on list and int: {:?}", op),
                    });
                }
            }),
            // List repetition (commutative): 3 * [1,2] → [1,2,1,2,1,2]
            (Int(n), List(a)) => Ok(match op {
                BinOp::Mul => {
                    let limits = self.limits.clone();
                    let src = a.try_borrow().map_err(|_| RuntimeError::TypeError {
                        msg: "cannot repeat a mutably borrowed list".into(),
                    })?;
                    if src.is_empty() || *n <= 0 {
                        List(Rc::new(RefCell::new(Vec::new())))
                    } else {
                        let count =
                            usize::try_from(*n).map_err(|_| RuntimeError::SizeLimitExceeded {
                                limit: limits.max_collection_size,
                            })?;
                        let new_len = src.len().checked_mul(count).ok_or(
                            RuntimeError::SizeLimitExceeded {
                                limit: limits.max_collection_size,
                            },
                        )?;
                        if new_len > limits.max_collection_size {
                            return Err(RuntimeError::SizeLimitExceeded {
                                limit: limits.max_collection_size,
                            });
                        }
                        let mut out = Vec::new();
                        out.try_reserve_exact(new_len).map_err(|_| {
                            RuntimeError::SizeLimitExceeded {
                                limit: limits.max_collection_size,
                            }
                        })?;
                        for _ in 0..count {
                            out.extend(src.iter().cloned());
                        }
                        List(Rc::new(RefCell::new(out)))
                    }
                }
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: format!("unsupported operator on int and list: {:?}", op),
                    });
                }
            }),
            _ => Err(RuntimeError::TypeError {
                msg: format!(
                    "unsupported operand types for {:?}: {} and {}",
                    op,
                    type_name(l),
                    type_name(r)
                ),
            }),
        }
    }

    fn apply_unaryop(&mut self, op: UnaryOp, v: &Value) -> AzResult<Value> {
        match (op, v) {
            (UnaryOp::Neg, Value::Int(i)) => Ok(Value::Int(i.wrapping_neg())),
            (UnaryOp::Neg, Value::Float(f)) => Ok(Value::Float(-f)),
            (UnaryOp::Neg, Value::Bool(b)) => Ok(Value::Int(if *b { -1 } else { 0 })),
            (UnaryOp::Not, _) => Ok(Value::Bool(!truthy(v)?)),
            (UnaryOp::BitNot, Value::Int(i)) => Ok(Value::Int(!*i)),
            (UnaryOp::BitNot, Value::Bool(b)) => Ok(Value::Int(!if *b { 1 } else { 0 })),
            _ => Err(RuntimeError::TypeError {
                msg: format!("bad operand for unary {:?}: {}", op, type_name(v)),
            }),
        }
    }

    // ---------------- indexing & attribute access ----------------
    fn do_index(&self, obj: &Value, idx: &Value) -> AzResult<Value> {
        match obj {
            Value::List(rc) => {
                let i = as_int(idx)?;
                let list = rc.borrow();
                let len = list.len() as i64;
                let real = if i < 0 { i + len } else { i };
                if real < 0 || real >= len {
                    return Err(RuntimeError::IndexOutOfRange {
                        index: i,
                        len: len as usize,
                    });
                }
                Ok(list[real as usize].clone())
            }
            Value::Tuple(rc) => {
                let i = as_int(idx)?;
                let len = rc.len() as i64;
                let real = if i < 0 { i + len } else { i };
                if real < 0 || real >= len {
                    return Err(RuntimeError::IndexOutOfRange {
                        index: i,
                        len: len as usize,
                    });
                }
                Ok(rc[real as usize].clone())
            }
            Value::Str(s) => {
                let i = as_int(idx)?;
                let chars: Vec<char> = s.chars().collect();
                let len = chars.len() as i64;
                let real = if i < 0 { i + len } else { i };
                if real < 0 || real >= len {
                    return Err(RuntimeError::IndexOutOfRange {
                        index: i,
                        len: len as usize,
                    });
                }
                Ok(Value::Str(chars[real as usize].to_string()))
            }
            Value::Dict(rc) => {
                let key = OrdKey::from_value(idx)?;
                rc.borrow()
                    .get(&key)
                    .cloned()
                    .ok_or_else(|| RuntimeError::KeyNotFound {
                        key: key.to_string(),
                    })
            }
            _ => Err(RuntimeError::TypeError {
                msg: format!("{} does not support indexing", type_name(obj)),
            }),
        }
    }

    /// `xs[start:end:step]`: a new list or a new string holding `xs[i]`,
    /// `xs[i + step]`, ... while `i < end` for a positive step and `i > end`
    /// for a negative one. The operand, the step, the start and the end are
    /// checked in this order, once they were all evaluated. No bound raises: a
    /// negative bound counts from the end and the bounds are clamped
    /// ([`slice_bounds`]). The walk stops when `i + step` overflows, as the
    /// loop of `range` does. Nested lists are shared, as `list.copy` shares
    /// them.
    fn do_slice(
        &self,
        obj: &Value,
        start: Option<&Value>,
        end: Option<&Value>,
        step: Option<&Value>,
    ) -> AzResult<Value> {
        let (n, source) = match obj {
            Value::List(list) => (list.borrow().len() as i64, SliceSource::List(list)),
            // The unit of a string is its Unicode scalar values.
            Value::Str(s) => (s.chars().count() as i64, SliceSource::Str(s)),
            _ => {
                return Err(RuntimeError::TypeError {
                    msg: format!("{} does not support slicing", type_name(obj)),
                });
            }
        };
        let step = match step {
            Some(value) => as_int(value)?,
            None => 1,
        };
        if step == 0 {
            return Err(RuntimeError::ValueError {
                msg: "slice step cannot be zero".into(),
            });
        }
        let start = match start {
            Some(value) => Some(as_int(value)?),
            None => None,
        };
        let end = match end {
            Some(value) => Some(as_int(value)?),
            None => None,
        };
        let (first, stop) = slice_bounds(n, start, end, step);
        let mut next = Some(first);
        let indices = std::iter::from_fn(move || {
            let i = next?;
            if (step > 0 && i >= stop) || (step < 0 && i <= stop) {
                return None;
            }
            next = i.checked_add(step);
            Some(i as usize)
        });
        match source {
            SliceSource::List(list) => {
                let list = list.borrow();
                Ok(Value::List(Rc::new(RefCell::new(
                    indices.map(|k| list[k].clone()).collect(),
                ))))
            }
            SliceSource::Str(s) => {
                let chars: Vec<char> = s.chars().collect();
                Ok(Value::Str(indices.map(|k| chars[k]).collect()))
            }
        }
    }

    fn get_attr_value(&mut self, obj: &Value, field: &str) -> AzResult<Value> {
        match obj {
            Value::Instance(rc) => {
                let inst = rc.borrow();
                // First check instance fields
                if let Some(v) = inst.fields.get(field) {
                    return Ok(v.clone());
                }
                // Then check class methods
                if let Some(v) = lookup_class_method(&inst.class, field) {
                    return Ok(v.clone());
                }
                Err(RuntimeError::AttributeNotFound {
                    attr: field.to_string(),
                    ty: inst.class.name.clone(),
                })
            }
            Value::Dict(rc) => {
                let key = OrdKey::Str(field.to_string());
                rc.borrow()
                    .get(&key)
                    .cloned()
                    .ok_or_else(|| RuntimeError::KeyNotFound {
                        key: field.to_string(),
                    })
            }
            _ => {
                // Try string/list methods
                self.get_attr(obj, field)
            }
        }
    }

    fn get_attr(&self, obj: &Value, field: &str) -> AzResult<Value> {
        match obj {
            Value::Instance(rc) => {
                if let Some(v) = self.lookup_instance_attr(obj, field)? {
                    return Ok(v);
                }
                Err(RuntimeError::AttributeNotFound {
                    attr: field.to_string(),
                    ty: rc.borrow().class.name.clone(),
                })
            }
            Value::Dict(rc) => {
                let key = OrdKey::Str(field.to_string());
                rc.borrow()
                    .get(&key)
                    .cloned()
                    .ok_or_else(|| RuntimeError::KeyNotFound {
                        key: field.to_string(),
                    })
            }
            Value::Str(s) => self.string_method(s, field),
            Value::List(rc) => self.list_method(rc.clone(), field),
            Value::Class(c) => {
                if let Some(v) = c.fields.get(field) {
                    return Ok(v.clone());
                }
                if let Some(v) = c.methods.get(field) {
                    return Ok(v.clone());
                }
                let mut base = c.base.clone();
                while let Some(b) = base {
                    if let Some(v) = b.fields.get(field) {
                        return Ok(v.clone());
                    }
                    if let Some(v) = b.methods.get(field) {
                        return Ok(v.clone());
                    }
                    base = b.base.clone();
                }
                Err(RuntimeError::AttributeNotFound {
                    attr: field.to_string(),
                    ty: c.name.clone(),
                })
            }
            _ => Err(RuntimeError::AttributeNotFound {
                attr: field.to_string(),
                ty: type_name(obj),
            }),
        }
    }

    fn lookup_instance_attr(&self, obj: &Value, name: &str) -> AzResult<Option<Value>> {
        if let Value::Instance(rc) = obj {
            let inst = rc.borrow();
            if let Some(v) = inst.fields.get(name) {
                return Ok(Some(v.clone()));
            }
            let mut class = Some(inst.class.clone());
            while let Some(c) = class {
                if let Some(v) = c.methods.get(name) {
                    return Ok(Some(v.clone()));
                }
                if let Some(v) = c.fields.get(name) {
                    return Ok(Some(v.clone()));
                }
                class = c.base.clone();
            }
        }
        Ok(None)
    }

    fn load_module(&self, name: &str) -> AzResult<Value> {
        // 1. Check stdlib registry first
        let members = MODULE_REGISTRY.with(|r| r.borrow().get(name).cloned());
        if let Some(m) = members {
            let mut map = HashMap::new();
            for (k, v) in m {
                map.insert(OrdKey::Str(k), v);
            }
            return Ok(Value::Dict(Rc::new(RefCell::new(map))));
        }

        // 2. Resolve local files before installed packages so a project-local
        // module intentionally shadows a globally installed package.
        if let Some(path) = resolve_local_import(name, self.script_dir.as_deref()) {
            // An error of the lexer or of the parser of the module keeps its kind.
            let exports = load_module_file(&path).map_err(module_error)?;
            let mut map = HashMap::new();
            for (key, value) in exports {
                map.insert(OrdKey::Str(key), value);
            }
            return Ok(Value::Dict(Rc::new(RefCell::new(map))));
        }

        // 3. Resolve the canonical installed package directory. Native modules
        // must be loaded before their optional lib.az wrapper is executed:
        // otherwise the global source lookup would bypass native registration.
        if let Some(package_dir) = global_package_dir(name) {
            let meta = match read_minimal_package_meta(&package_dir) {
                Ok(meta) => Some(meta),
                Err(error) if error.kind() == std::io::ErrorKind::NotFound => None,
                Err(error) => {
                    return Err(RuntimeError::TypeError {
                        msg: format!(
                            "cannot read installed package '{}' manifest: {}",
                            name, error
                        ),
                    });
                }
            };

            if let Some(metadata) = meta.as_ref()
                && (metadata.name.is_empty() || metadata.name != name)
            {
                return Err(RuntimeError::TypeError {
                    msg: format!(
                        "installed package identity mismatch: requested '{}', manifest declares '{}'",
                        name,
                        if metadata.name.is_empty() {
                            "<missing name>"
                        } else {
                            metadata.name.as_str()
                        }
                    ),
                });
            }

            if let Some(meta) = meta.as_ref().filter(|meta| meta.is_native) {
                let Some(hook) = native_loader_hook() else {
                    return Err(RuntimeError::TypeError {
                        msg: format!(
                            "installed package '{}' requires a native loader, but the host did not register one",
                            name
                        ),
                    });
                };
                let library_path = if meta.native_library.is_empty() {
                    let base = format!("lib{}", name);
                    package_dir
                        .join("native")
                        .join(native_library_filename(&base))
                } else {
                    package_dir
                        .join("native")
                        .join(native_library_filename(&meta.native_library))
                };

                // The CLI hook re-reads the full manifest and revalidates the
                // canonical package/library paths immediately before loading.
                hook(&package_dir, &library_path, &meta.entry_symbol, name)
                    .map_err(|error| RuntimeError::TypeError { msg: error })?;

                // The native module is now in MODULE_REGISTRY. A package may
                // provide a source wrapper that imports the same package name
                // to access those registered native exports.
                let wrapper_path =
                    global_package_source_file(&package_dir, name, Some(meta.entry.as_str()));
                if !meta.entry.is_empty() && wrapper_path.is_none() {
                    unregister_module(name);
                    return Err(RuntimeError::TypeError {
                        msg: format!(
                            "native package '{}' declares entry '{}' but the file is missing or unsafe",
                            name, meta.entry
                        ),
                    });
                }
                if let Some(source_path) = wrapper_path {
                    let exports = match load_module_file(&source_path) {
                        Ok(exports) => exports,
                        Err(error) => {
                            unregister_module(name);
                            return Err(RuntimeError::TypeError { msg: error });
                        }
                    };
                    register_module(name, exports.clone());
                    let mut map = HashMap::new();
                    for (key, value) in exports {
                        map.insert(OrdKey::Str(key), value);
                    }
                    return Ok(Value::Dict(Rc::new(RefCell::new(map))));
                }

                // No wrapper declared: expose the native module directly.
                return self.load_module(name);
            }

            // Source-only installed packages may omit package.toml. If a
            // manifest exists, it must parse successfully (handled above).
            // Preserve legacy source-package lookup order when package.toml
            // does not explicitly declare an entry. Native and hybrid packages
            // keep their explicit/default wrapper semantics.
            let declared_entry = meta.as_ref().and_then(|metadata| {
                if metadata.is_native || metadata.entry_declared {
                    Some(metadata.entry.as_str())
                } else {
                    None
                }
            });
            let source_path = global_package_source_file(&package_dir, name, declared_entry);
            if declared_entry.is_some_and(|entry| !entry.is_empty()) && source_path.is_none() {
                return Err(RuntimeError::TypeError {
                    msg: format!(
                        "installed package '{}' declares an entry that is missing or unsafe",
                        name
                    ),
                });
            }
            if let Some(source_path) = source_path {
                let exports = load_module_file(&source_path)
                    .map_err(|error| RuntimeError::TypeError { msg: error })?;
                let mut map = HashMap::new();
                for (key, value) in exports {
                    map.insert(OrdKey::Str(key), value);
                }
                return Ok(Value::Dict(Rc::new(RefCell::new(map))));
            }
        }

        Err(RuntimeError::UndefinedName {
            name: format!("module {}", name),
        })
    }

    // ---------------- string / list method handles ----------------
    fn string_method(&self, s: &str, field: &str) -> AzResult<Value> {
        let owned = s.to_string();
        Ok(match field {
            "upper" => native("str.upper", move |_, _| {
                let limit = current_runtime_limits().max_string_length;
                Ok(Value::Str(map_string_case(&owned, true, limit)?))
            }),
            "lower" => native("str.lower", move |_, _| {
                let limit = current_runtime_limits().max_string_length;
                Ok(Value::Str(map_string_case(&owned, false, limit)?))
            }),
            "strip" => native("str.strip", move |_, _| {
                Ok(Value::Str(owned.trim().to_string()))
            }),
            "lstrip" => native("str.lstrip", move |_, _| {
                Ok(Value::Str(owned.trim_start().to_string()))
            }),
            "rstrip" => native("str.rstrip", move |_, _| {
                Ok(Value::Str(owned.trim_end().to_string()))
            }),
            "split" => {
                let s = owned.clone();
                native("str.split", move |args, _| {
                    if args.len() > 1 {
                        return Err(RuntimeError::WrongArgCount {
                            expected: 1,
                            got: args.len(),
                        });
                    }
                    let limit = current_runtime_limits().max_collection_size;
                    if args.is_empty() {
                        let parts = collect_string_values(s.split_whitespace(), limit)?;
                        return Ok(Value::List(Rc::new(RefCell::new(parts))));
                    }
                    match &args[0] {
                        Value::Str(sep) => {
                            let parts = if sep.is_empty() {
                                collect_string_values(
                                    s.chars().map(|character| character.to_string()),
                                    limit,
                                )?
                            } else {
                                collect_string_values(s.split(sep.as_str()), limit)?
                            };
                            Ok(Value::List(Rc::new(RefCell::new(parts))))
                        }
                        _ => Err(RuntimeError::TypeError {
                            msg: "split separator must be a string".into(),
                        }),
                    }
                })
            }
            "replace" => {
                let s = owned.clone();
                native("str.replace", move |args, _| {
                    if args.len() != 2 {
                        return Err(RuntimeError::WrongArgCount {
                            expected: 2,
                            got: args.len(),
                        });
                    }
                    let from = match &args[0] {
                        Value::Str(x) => x.clone(),
                        _ => {
                            return Err(RuntimeError::TypeError {
                                msg: "replace arg 1 must be str".into(),
                            });
                        }
                    };
                    let to = match &args[1] {
                        Value::Str(x) => x.clone(),
                        _ => {
                            return Err(RuntimeError::TypeError {
                                msg: "replace arg 2 must be str".into(),
                            });
                        }
                    };
                    let limit = current_runtime_limits().max_string_length;
                    Ok(Value::Str(replace_string_with_limit(
                        &s, &from, &to, limit,
                    )?))
                })
            }
            "find" => {
                let s = owned.clone();
                native("str.find", move |args, _| {
                    if args.is_empty() {
                        return Err(RuntimeError::WrongArgCount {
                            expected: 1,
                            got: 0,
                        });
                    }
                    if args.len() != 1 {
                        return Err(RuntimeError::WrongArgCount {
                            expected: 1,
                            got: args.len(),
                        });
                    }
                    if let Value::Str(needle) = &args[0] {
                        let position = s
                            .find(needle.as_str())
                            .map(|byte_index| s[..byte_index].chars().count() as i64)
                            .unwrap_or(-1);
                        Ok(Value::Int(position))
                    } else {
                        Err(RuntimeError::TypeError {
                            msg: "find expects str".into(),
                        })
                    }
                })
            }
            "contains" => {
                let s = owned.clone();
                native("str.contains", move |args, _| {
                    if args.is_empty() {
                        return Err(RuntimeError::WrongArgCount {
                            expected: 1,
                            got: 0,
                        });
                    }
                    if let Value::Str(needle) = &args[0] {
                        Ok(Value::Bool(s.contains(needle.as_str())))
                    } else {
                        Err(RuntimeError::TypeError {
                            msg: "contains expects str".into(),
                        })
                    }
                })
            }
            "starts_with" => {
                let s = owned.clone();
                native("str.starts_with", move |args, _| {
                    if args.is_empty() {
                        return Err(RuntimeError::WrongArgCount {
                            expected: 1,
                            got: 0,
                        });
                    }
                    if let Value::Str(p) = &args[0] {
                        Ok(Value::Bool(s.starts_with(p.as_str())))
                    } else {
                        Err(RuntimeError::TypeError {
                            msg: "starts_with expects str".into(),
                        })
                    }
                })
            }
            "ends_with" => {
                let s = owned.clone();
                native("str.ends_with", move |args, _| {
                    if args.is_empty() {
                        return Err(RuntimeError::WrongArgCount {
                            expected: 1,
                            got: 0,
                        });
                    }
                    if let Value::Str(p) = &args[0] {
                        Ok(Value::Bool(s.ends_with(p.as_str())))
                    } else {
                        Err(RuntimeError::TypeError {
                            msg: "ends_with expects str".into(),
                        })
                    }
                })
            }
            "count" => {
                let s = owned.clone();
                native("str.count", move |args, _| {
                    if args.is_empty() {
                        return Err(RuntimeError::WrongArgCount {
                            expected: 1,
                            got: 0,
                        });
                    }
                    if let Value::Str(p) = &args[0] {
                        Ok(Value::Int(s.matches(p.as_str()).count() as i64))
                    } else {
                        Err(RuntimeError::TypeError {
                            msg: "count expects str".into(),
                        })
                    }
                })
            }
            "repeat" => {
                let s = owned.clone();
                native("str.repeat", move |args, _| {
                    if args.len() != 1 {
                        return Err(RuntimeError::WrongArgCount {
                            expected: 1,
                            got: args.len(),
                        });
                    }
                    let limits = current_runtime_limits();
                    let requested = as_int(&args[0])?;
                    if s.is_empty() || requested <= 0 {
                        return Ok(Value::Str(String::new()));
                    }
                    let count = usize::try_from(requested).map_err(|_| {
                        RuntimeError::SizeLimitExceeded {
                            limit: limits.max_string_length,
                        }
                    })?;
                    let new_len = s.chars().count().checked_mul(count).ok_or(
                        RuntimeError::SizeLimitExceeded {
                            limit: limits.max_string_length,
                        },
                    )?;
                    if new_len > limits.max_string_length {
                        return Err(RuntimeError::SizeLimitExceeded {
                            limit: limits.max_string_length,
                        });
                    }
                    let byte_len =
                        s.len()
                            .checked_mul(count)
                            .ok_or(RuntimeError::SizeLimitExceeded {
                                limit: limits.max_string_length,
                            })?;
                    let mut output = String::new();
                    output.try_reserve_exact(byte_len).map_err(|_| {
                        RuntimeError::SizeLimitExceeded {
                            limit: limits.max_string_length,
                        }
                    })?;
                    for _ in 0..count {
                        output.push_str(&s);
                    }
                    Ok(Value::Str(output))
                })
            }
            "reverse" => native("str.reverse", move |_, _| {
                Ok(Value::Str(owned.chars().rev().collect()))
            }),
            _ => {
                return Err(RuntimeError::AttributeNotFound {
                    attr: field.to_string(),
                    ty: "str".into(),
                });
            }
        })
    }

    fn list_method(&self, rc: Rc<RefCell<Vec<Value>>>, field: &str) -> AzResult<Value> {
        Ok(match field {
            "append" => native("list.append", move |args, _| {
                if args.len() != 1 {
                    return Err(RuntimeError::WrongArgCount {
                        expected: 1,
                        got: args.len(),
                    });
                }
                let limits = current_runtime_limits();
                let mut list = rc.try_borrow_mut().map_err(|_| RuntimeError::TypeError {
                    msg: "list.append cannot mutate a borrowed list".into(),
                })?;
                if list.len() >= limits.max_collection_size {
                    return Err(RuntimeError::SizeLimitExceeded {
                        limit: limits.max_collection_size,
                    });
                }
                list.try_reserve(1)
                    .map_err(|_| RuntimeError::SizeLimitExceeded {
                        limit: limits.max_collection_size,
                    })?;
                list.push(args[0].clone());
                Ok(Value::None)
            }),
            "pop" => native("list.pop", move |args, _| {
                if args.len() > 1 {
                    return Err(RuntimeError::WrongArgCount {
                        expected: 1,
                        got: args.len(),
                    });
                }
                let mut list = rc.try_borrow_mut().map_err(|_| RuntimeError::TypeError {
                    msg: "list.pop cannot mutate a borrowed list".into(),
                })?;
                if list.is_empty() {
                    return Err(RuntimeError::IndexOutOfRange { index: 0, len: 0 });
                }
                let index = if args.is_empty() {
                    list.len() - 1
                } else {
                    let requested = as_int(&args[0])?;
                    let len =
                        i64::try_from(list.len()).map_err(|_| RuntimeError::SizeLimitExceeded {
                            limit: current_runtime_limits().max_collection_size,
                        })?;
                    let real = if requested < 0 {
                        requested.checked_add(len)
                    } else {
                        Some(requested)
                    };
                    let Some(real) = real.filter(|value| *value >= 0 && *value < len) else {
                        return Err(RuntimeError::IndexOutOfRange {
                            index: requested,
                            len: list.len(),
                        });
                    };
                    real as usize
                };
                Ok(list.remove(index))
            }),
            "extend" => native("list.extend", move |args, _| {
                if args.len() != 1 {
                    return Err(RuntimeError::WrongArgCount {
                        expected: 1,
                        got: args.len(),
                    });
                }
                let extra = iter_to_vec(&args[0])?;
                let limits = current_runtime_limits();
                let mut list = rc.try_borrow_mut().map_err(|_| RuntimeError::TypeError {
                    msg: "list.extend cannot mutate a borrowed list".into(),
                })?;
                let new_len =
                    list.len()
                        .checked_add(extra.len())
                        .ok_or(RuntimeError::SizeLimitExceeded {
                            limit: limits.max_collection_size,
                        })?;
                if new_len > limits.max_collection_size {
                    return Err(RuntimeError::SizeLimitExceeded {
                        limit: limits.max_collection_size,
                    });
                }
                list.try_reserve(extra.len())
                    .map_err(|_| RuntimeError::SizeLimitExceeded {
                        limit: limits.max_collection_size,
                    })?;
                list.extend(extra);
                Ok(Value::None)
            }),
            "insert" => native("list.insert", move |args, _| {
                if args.len() != 2 {
                    return Err(RuntimeError::WrongArgCount {
                        expected: 2,
                        got: args.len(),
                    });
                }
                let requested = as_int(&args[0])?;
                let limits = current_runtime_limits();
                let mut list = rc.try_borrow_mut().map_err(|_| RuntimeError::TypeError {
                    msg: "list.insert cannot mutate a borrowed list".into(),
                })?;
                if list.len() >= limits.max_collection_size {
                    return Err(RuntimeError::SizeLimitExceeded {
                        limit: limits.max_collection_size,
                    });
                }
                list.try_reserve(1)
                    .map_err(|_| RuntimeError::SizeLimitExceeded {
                        limit: limits.max_collection_size,
                    })?;
                let len =
                    i64::try_from(list.len()).map_err(|_| RuntimeError::SizeLimitExceeded {
                        limit: limits.max_collection_size,
                    })?;
                let index = if requested < 0 {
                    requested.checked_add(len).unwrap_or(i64::MIN).max(0) as usize
                } else {
                    usize::try_from(requested)
                        .unwrap_or(usize::MAX)
                        .min(list.len())
                };
                list.insert(index, args[1].clone());
                Ok(Value::None)
            }),
            "remove" => native("list.remove", move |args, _| {
                if args.len() != 1 {
                    return Err(RuntimeError::WrongArgCount {
                        expected: 1,
                        got: args.len(),
                    });
                }
                let mut list = rc.try_borrow_mut().map_err(|_| RuntimeError::TypeError {
                    msg: "list.remove cannot mutate a borrowed list".into(),
                })?;
                if let Some(position) = list.iter().position(|value| values_equal(value, &args[0]))
                {
                    list.remove(position);
                    Ok(Value::None)
                } else {
                    Err(RuntimeError::KeyNotFound {
                        key: args[0].to_string(),
                    })
                }
            }),
            "index" => native("list.index", move |args, _| {
                if args.len() != 1 {
                    return Err(RuntimeError::WrongArgCount {
                        expected: 1,
                        got: args.len(),
                    });
                }
                let list = rc.try_borrow().map_err(|_| RuntimeError::TypeError {
                    msg: "list.index cannot read a mutably borrowed list".into(),
                })?;
                if let Some(position) = list.iter().position(|value| values_equal(value, &args[0]))
                {
                    Ok(Value::Int(position as i64))
                } else {
                    Err(RuntimeError::KeyNotFound {
                        key: args[0].to_string(),
                    })
                }
            }),
            "count" => native("list.count", move |args, _| {
                if args.len() != 1 {
                    return Err(RuntimeError::WrongArgCount {
                        expected: 1,
                        got: args.len(),
                    });
                }
                let list = rc.try_borrow().map_err(|_| RuntimeError::TypeError {
                    msg: "list.count cannot read a mutably borrowed list".into(),
                })?;
                Ok(Value::Int(
                    list.iter()
                        .filter(|value| values_equal(value, &args[0]))
                        .count() as i64,
                ))
            }),
            "reverse" => native("list.reverse", move |args, _| {
                if !args.is_empty() {
                    return Err(RuntimeError::WrongArgCount {
                        expected: 0,
                        got: args.len(),
                    });
                }
                rc.try_borrow_mut()
                    .map_err(|_| RuntimeError::TypeError {
                        msg: "list.reverse cannot mutate a borrowed list".into(),
                    })?
                    .reverse();
                Ok(Value::None)
            }),
            "sort" => native("list.sort", move |args, _| {
                if !args.is_empty() {
                    return Err(RuntimeError::WrongArgCount {
                        expected: 0,
                        got: args.len(),
                    });
                }
                let mut list = rc.try_borrow_mut().map_err(|_| RuntimeError::TypeError {
                    msg: "list.sort cannot mutate a borrowed list".into(),
                })?;
                list.sort_by(compare_values);
                Ok(Value::None)
            }),
            "copy" => native("list.copy", move |args, _| {
                if !args.is_empty() {
                    return Err(RuntimeError::WrongArgCount {
                        expected: 0,
                        got: args.len(),
                    });
                }
                let copy = iter_to_vec(&Value::List(rc.clone()))?;
                Ok(Value::List(Rc::new(RefCell::new(copy))))
            }),
            _ => {
                return Err(RuntimeError::AttributeNotFound {
                    attr: field.to_string(),
                    ty: "list".into(),
                });
            }
        })
    }

    // ---------------- builtins ----------------
    fn register_builtins(&mut self) {
        let g = &self.globals;
        g.define(
            "print",
            native("print", |args, kwargs| {
                let sep = kwargs
                    .iter()
                    .rev()
                    .find(|(k, _)| k == "sep")
                    .and_then(|(_, v)| {
                        if let Value::Str(s) = v {
                            Some(s.clone())
                        } else {
                            None
                        }
                    })
                    .unwrap_or_else(|| " ".into());
                let end = kwargs
                    .iter()
                    .rev()
                    .find(|(k, _)| k == "end")
                    .and_then(|(_, v)| {
                        if let Value::Str(s) = v {
                            Some(s.clone())
                        } else {
                            None
                        }
                    })
                    .unwrap_or_else(|| "\n".into());
                let parts: Vec<String> = args.iter().map(|v| v.to_string()).collect();
                print!("{}{}", parts.join(&sep), end);
                use std::io::Write;
                let _ = std::io::stdout().flush();
                Ok(Value::None)
            }),
        );

        g.define(
            "input",
            native("__azro_input__", |_args, _kwargs| {
                Err(RuntimeError::OperationFailed {
                    msg: "input() must be dispatched by the language runtime".into(),
                })
            }),
        );

        g.define(
            "len",
            native("len", |args, _| {
                if args.len() != 1 {
                    return Err(RuntimeError::WrongArgCount {
                        expected: 1,
                        got: args.len(),
                    });
                }
                let n = match &args[0] {
                    Value::Str(s) => s.chars().count(),
                    Value::List(rc) => rc.borrow().len(),
                    Value::Dict(rc) => rc.borrow().len(),
                    Value::Tuple(rc) => rc.len(),
                    _ => {
                        return Err(RuntimeError::TypeError {
                            msg: format!("object of type {} has no len", type_name(&args[0])),
                        });
                    }
                };
                Ok(Value::Int(n as i64))
            }),
        );

        g.define(
            "range",
            native("range", |args, _| {
                let (start, stop, step) = match args.len() {
                    1 => (0, as_int(&args[0])?, 1),
                    2 => (as_int(&args[0])?, as_int(&args[1])?, 1),
                    3 => (as_int(&args[0])?, as_int(&args[1])?, as_int(&args[2])?),
                    n => {
                        return Err(RuntimeError::WrongArgCount {
                            expected: 3,
                            got: n,
                        });
                    }
                };
                if step == 0 {
                    return Err(RuntimeError::ArithmeticError {
                        msg: "range step cannot be zero".into(),
                    });
                }
                // The end of `range` is exclusive; the inclusive literal `a..b`
                // is the same walk with `inclusive` set.
                integer_range(start, stop, step, false)
            }),
        );

        g.define(
            "int",
            native("int", |args, _| {
                if args.is_empty() {
                    return Ok(Value::Int(0));
                }
                match &args[0] {
                    Value::Int(i) => Ok(Value::Int(*i)),
                    Value::Float(f) => Ok(Value::Int(*f as i64)),
                    Value::Bool(b) => Ok(Value::Int(if *b { 1 } else { 0 })),
                    Value::Str(s) => {
                        let t = s.trim();
                        if t.is_empty() {
                            return Ok(Value::Int(0));
                        }
                        if let Ok(i) = t.parse::<i64>() {
                            return Ok(Value::Int(i));
                        }
                        if let Ok(f) = t.parse::<f64>() {
                            return Ok(Value::Int(f as i64));
                        }
                        Err(RuntimeError::TypeError {
                            msg: format!("invalid literal for int: '{}'", s),
                        })
                    }
                    _ => Err(RuntimeError::TypeError {
                        msg: format!("cannot convert {} to int", type_name(&args[0])),
                    }),
                }
            }),
        );

        g.define(
            "float",
            native("float", |args, _| {
                if args.is_empty() {
                    return Ok(Value::Float(0.0));
                }
                match &args[0] {
                    Value::Int(i) => Ok(Value::Float(*i as f64)),
                    Value::Float(f) => Ok(Value::Float(*f)),
                    Value::Bool(b) => Ok(Value::Float(if *b { 1.0 } else { 0.0 })),
                    Value::Str(s) => s.trim().parse::<f64>().map(Value::Float).map_err(|_| {
                        RuntimeError::TypeError {
                            msg: format!("invalid literal for float: '{}'", s),
                        }
                    }),
                    _ => Err(RuntimeError::TypeError {
                        msg: format!("cannot convert {} to float", type_name(&args[0])),
                    }),
                }
            }),
        );

        g.define(
            "str",
            native("str", |args, _| {
                if args.is_empty() {
                    return Ok(Value::Str(String::new()));
                }
                Ok(Value::Str(args[0].to_string()))
            }),
        );

        g.define(
            "bool",
            native("bool", |args, _| {
                if args.is_empty() {
                    return Ok(Value::Bool(false));
                }
                Ok(Value::Bool(truthy(&args[0])?))
            }),
        );

        g.define(
            "type",
            native("type", |args, _| {
                if args.len() != 1 {
                    return Err(RuntimeError::WrongArgCount {
                        expected: 1,
                        got: args.len(),
                    });
                }
                Ok(Value::Str(type_name(&args[0])))
            }),
        );

        g.define(
            "assert",
            native("assert", |args, _| {
                if args.is_empty() {
                    return Err(RuntimeError::WrongArgCount {
                        expected: 1,
                        got: 0,
                    });
                }
                let cond = truthy(&args[0])?;
                if !cond {
                    let msg = if args.len() > 1 {
                        args[1].to_string()
                    } else {
                        "assertion failed".to_string()
                    };
                    return Err(RuntimeError::AssertionError { msg });
                }
                Ok(Value::None)
            }),
        );

        g.define(
            "min",
            native("min", |args, _| {
                let items = if args.len() == 1 {
                    iter_to_vec(&args[0])?
                } else {
                    args.clone()
                };
                if items.is_empty() {
                    return Err(RuntimeError::ArithmeticError {
                        msg: "min of empty sequence".into(),
                    });
                }
                let mut best = items[0].clone();
                for v in items.iter().skip(1) {
                    if compare_values(v, &best) == std::cmp::Ordering::Less {
                        best = v.clone();
                    }
                }
                Ok(best)
            }),
        );

        g.define(
            "max",
            native("max", |args, _| {
                let items = if args.len() == 1 {
                    iter_to_vec(&args[0])?
                } else {
                    args.clone()
                };
                if items.is_empty() {
                    return Err(RuntimeError::ArithmeticError {
                        msg: "max of empty sequence".into(),
                    });
                }
                let mut best = items[0].clone();
                for v in items.iter().skip(1) {
                    if compare_values(v, &best) == std::cmp::Ordering::Greater {
                        best = v.clone();
                    }
                }
                Ok(best)
            }),
        );

        g.define(
            "abs",
            native("abs", |args, _| {
                if args.len() != 1 {
                    return Err(RuntimeError::WrongArgCount {
                        expected: 1,
                        got: args.len(),
                    });
                }
                Ok(match &args[0] {
                    Value::Int(i) => Value::Int(i.wrapping_abs()),
                    Value::Float(f) => Value::Float(f.abs()),
                    Value::Bool(b) => Value::Int(if *b { 1 } else { 0 }),
                    _ => {
                        return Err(RuntimeError::TypeError {
                            msg: format!("bad operand for abs: {}", type_name(&args[0])),
                        });
                    }
                })
            }),
        );

        g.define(
            "sum",
            native("sum", |args, _| {
                if args.is_empty() {
                    return Err(RuntimeError::WrongArgCount {
                        expected: 1,
                        got: 0,
                    });
                }
                let items = iter_to_vec(&args[0])?;
                let mut acc = if args.len() > 1 {
                    args[1].clone()
                } else {
                    Value::Int(0)
                };
                for v in items {
                    acc = match (&acc, &v) {
                        (Value::Int(a), Value::Int(b)) => Value::Int(a.wrapping_add(*b)),
                        (Value::Float(a), Value::Float(b)) => Value::Float(a + b),
                        (Value::Int(a), Value::Float(b)) => Value::Float(*a as f64 + b),
                        (Value::Float(a), Value::Int(b)) => Value::Float(a + *b as f64),
                        _ => {
                            return Err(RuntimeError::TypeError {
                                msg: format!(
                                    "sum: cannot add {} and {}",
                                    type_name(&acc),
                                    type_name(&v)
                                ),
                            });
                        }
                    };
                }
                Ok(acc)
            }),
        );

        g.define(
            "sorted",
            native("sorted", |args, _| {
                if args.is_empty() {
                    return Err(RuntimeError::WrongArgCount {
                        expected: 1,
                        got: 0,
                    });
                }
                let mut items = iter_to_vec(&args[0])?;
                items.sort_by(compare_values);
                Ok(Value::List(Rc::new(RefCell::new(items))))
            }),
        );

        g.define(
            "reversed",
            native("reversed", |args, _| {
                if args.is_empty() {
                    return Err(RuntimeError::WrongArgCount {
                        expected: 1,
                        got: 0,
                    });
                }
                let mut items = iter_to_vec(&args[0])?;
                items.reverse();
                Ok(Value::List(Rc::new(RefCell::new(items))))
            }),
        );

        g.define(
            "ord",
            native("ord", |args, _| {
                if args.len() != 1 {
                    return Err(RuntimeError::WrongArgCount {
                        expected: 1,
                        got: args.len(),
                    });
                }
                if let Value::Str(s) = &args[0] {
                    let mut chars = s.chars();
                    let c = chars.next().ok_or_else(|| RuntimeError::TypeError {
                        msg: "ord() expected a non-empty string".into(),
                    })?;
                    if chars.next().is_some() {
                        return Err(RuntimeError::TypeError {
                            msg: "ord() expected a single character".into(),
                        });
                    }
                    return Ok(Value::Int(c as i64));
                }
                Err(RuntimeError::TypeError {
                    msg: "ord() expected a string".into(),
                })
            }),
        );

        g.define(
            "chr",
            native("chr", |args, _| {
                if args.len() != 1 {
                    return Err(RuntimeError::WrongArgCount {
                        expected: 1,
                        got: args.len(),
                    });
                }
                let i = as_int(&args[0])?;
                if !(0..=0x10FFFF).contains(&i) {
                    return Err(RuntimeError::ArithmeticError {
                        msg: format!("chr() arg out of range: {}", i),
                    });
                }
                match char::from_u32(i as u32) {
                    Some(c) => Ok(Value::Str(c.to_string())),
                    None => Err(RuntimeError::ArithmeticError {
                        msg: format!("chr() arg invalid: {}", i),
                    }),
                }
            }),
        );

        g.define(
            "hex",
            native("hex", |args, _| {
                if args.len() != 1 {
                    return Err(RuntimeError::WrongArgCount {
                        expected: 1,
                        got: args.len(),
                    });
                }
                let i = as_int(&args[0])?;
                Ok(Value::Str(format!("0x{:x}", i)))
            }),
        );

        g.define(
            "id",
            native("id", |args, _| {
                if args.len() != 1 {
                    return Err(RuntimeError::WrongArgCount {
                        expected: 1,
                        got: args.len(),
                    });
                }
                let ptr = match &args[0] {
                    Value::List(rc) => Rc::as_ptr(rc) as usize as i64,
                    Value::Dict(rc) => Rc::as_ptr(rc) as usize as i64,
                    Value::Tuple(rc) => Rc::as_ptr(rc) as usize as i64,
                    Value::Function(rc) => Rc::as_ptr(rc) as usize as i64,
                    Value::Class(rc) => Rc::as_ptr(rc) as usize as i64,
                    Value::Instance(rc) => Rc::as_ptr(rc) as usize as i64,
                    Value::NativeFunction { func, .. } => {
                        Rc::as_ptr(func) as *const () as usize as i64
                    }
                    Value::CallbackNative { func, .. } => {
                        Rc::as_ptr(func) as *const () as usize as i64
                    }
                    Value::Int(i) => *i,
                    Value::Str(s) => s.as_ptr() as usize as i64,
                    _ => 0,
                };
                Ok(Value::Int(ptr))
            }),
        );

        g.define(
            "isinstance",
            native("isinstance", |args, _| {
                if args.len() != 2 {
                    return Err(RuntimeError::WrongArgCount {
                        expected: 2,
                        got: args.len(),
                    });
                }
                let ty = match &args[1] {
                    Value::Str(s) => s.clone(),
                    _ => type_name(&args[1]),
                };
                Ok(Value::Bool(type_name(&args[0]) == ty))
            }),
        );
    }
}

fn lookup_class_method(class: &Rc<Class>, name: &str) -> Option<Value> {
    let mut c = Some(class.clone());
    while let Some(cls) = c {
        if let Some(v) = cls.methods.get(name) {
            return Some(v.clone());
        }
        c = cls.base.clone();
    }
    None
}

impl Default for Interpreter {
    fn default() -> Self {
        Self::new()
    }
}

// =========================================================================
// Top-level entry point
// =========================================================================

/// The failure of [`run`] or [`run_with`].
///
/// A diagnostic keeps the kind of the error that produced it: the text of this error is the
/// text of the error it holds, so a program that the lexer or the parser rejects is reported
/// as `lex error: ...` or `parse error: ...`, never as a type error, and a program that fails
/// while it runs is reported with the kind of its run-time error.
#[derive(Debug, Clone)]
pub enum ProgramError {
    /// The lexer or the parser rejected the program.
    Syntax(azro_diagnostics::AzroError),
    /// The program failed while it ran.
    Runtime(RuntimeError),
}

impl fmt::Display for ProgramError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ProgramError::Syntax(error) => write!(f, "{error}"),
            ProgramError::Runtime(error) => write!(f, "{error}"),
        }
    }
}

impl std::error::Error for ProgramError {}

/// Runs a program given as text; see [`ProgramError`] for the errors it can fail with.
pub fn run(src: &str) -> Result<Value, ProgramError> {
    let module = azro_parser::parse(src).map_err(ProgramError::Syntax)?;
    let mut interp = Interpreter::new();
    interp.exec_module(&module).map_err(ProgramError::Runtime)?;
    Ok(Value::None)
}

/// Runs a program given as text under the given limits; see [`ProgramError`].
pub fn run_with(src: &str, limits: RuntimeLimits) -> Result<Value, ProgramError> {
    let module = azro_parser::parse(src).map_err(ProgramError::Syntax)?;
    let mut interp = Interpreter::with_runtime_limits(limits);
    interp.exec_module(&module).map_err(ProgramError::Runtime)?;
    Ok(Value::None)
}

// =========================================================================
// Local import resolution (no external dependency on azro-pkg)
// =========================================================================

use std::path::{Path, PathBuf};

/// Resolve an import name to a .az file path.
/// Search order:
///   1. Current working directory: ./name.az or ./name/lib.az
///   2. Script's directory: <dir>/name.az or <dir>/name/lib.az
///   3. Global packages: ~/.azro/packages/name/lib.az
fn resolve_local_import(name: &str, script_dir: Option<&Path>) -> Option<PathBuf> {
    if !is_safe_module_name(name) {
        return None;
    }
    if let Some(path) = try_resolve_path(Path::new("."), name) {
        return Some(path);
    }
    script_dir.and_then(|directory| try_resolve_path(directory, name))
}

fn is_safe_module_name(name: &str) -> bool {
    !name.is_empty()
        && name.len() <= 128
        && !name.contains('/')
        && !name.contains('\\')
        && !name.contains('\0')
        && name != "."
        && name != ".."
        && !name.contains("..")
        && name
            .chars()
            .all(|c| c.is_alphanumeric() || matches!(c, '_' | '-' | '.'))
}
fn try_resolve_path(base: &Path, name: &str) -> Option<PathBuf> {
    for candidate in [
        format!("{}.az", name),
        format!("{}/lib.az", name),
        format!("{}/main.az", name),
    ] {
        let p = base.join(&candidate);
        if p.exists() {
            return Some(p);
        }
    }
    None
}

/// Prevent recursive import cycles from exhausting the host stack.
struct ModuleLoadGuard {
    canonical_path: std::path::PathBuf,
}

impl ModuleLoadGuard {
    fn enter(path: &Path) -> Result<Self, String> {
        let canonical_path = path
            .canonicalize()
            .map_err(|error| format!("cannot resolve module path {}: {}", path.display(), error))?;
        ACTIVE_MODULE_PATHS.with(|active| {
            let mut active = active.borrow_mut();
            if active.iter().any(|entry| entry == &canonical_path) {
                return Err(format!(
                    "cyclic module import detected while loading {}",
                    canonical_path.display()
                ));
            }
            if active.len() >= MAX_MODULE_LOAD_DEPTH {
                return Err(format!(
                    "module import depth exceeds the {}-module limit",
                    MAX_MODULE_LOAD_DEPTH
                ));
            }
            active.push(canonical_path.clone());
            Ok(())
        })?;
        Ok(Self { canonical_path })
    }
}

impl Drop for ModuleLoadGuard {
    fn drop(&mut self) {
        ACTIVE_MODULE_PATHS.with(|active| {
            let mut active = active.borrow_mut();
            if let Some(index) = active.iter().rposition(|path| path == &self.canonical_path) {
                active.remove(index);
            }
        });
    }
}

/// Execute a .az file and return its exports (global variables/functions).
fn read_module_source(path: &Path, max_bytes: usize) -> Result<String, String> {
    use std::io::Read;

    let file = std::fs::File::open(path)
        .map_err(|error| format!("cannot open {}: {}", path.display(), error))?;
    let read_limit = u64::try_from(max_bytes)
        .unwrap_or(u64::MAX)
        .saturating_add(1);
    let mut source = String::new();
    file.take(read_limit)
        .read_to_string(&mut source)
        .map_err(|error| format!("cannot read {}: {}", path.display(), error))?;
    if source.len() > max_bytes {
        return Err(format!(
            "source file {} exceeds the configured {}-byte string limit",
            path.display(),
            max_bytes
        ));
    }
    Ok(source)
}

/// Parses the synthesized source of the interpolation expression `name`. The error of the
/// lexer or of the parser is the error the program fails with: its kind comes first and
/// once, then the expression and the message. The location is left out: it is that of the
/// synthesized source, not of the program.
fn parse_interpolation(name: &str, source: &str) -> Result<Module, RuntimeError> {
    use azro_diagnostics::AzroError;
    let (kind, message) = match azro_parser::parse(source) {
        Ok(module) => return Ok(module),
        Err(AzroError::Lex(error)) => ("lex error", without_location(&error)),
        Err(AzroError::Parse(error)) => ("parse error", without_location(&error)),
        Err(AzroError::Runtime(error)) => ("runtime error", error.to_string()),
    };
    Err(RuntimeError::SyntaxError {
        text: format!("{kind}: invalid interpolation expression '{name}': {message}"),
    })
}

/// The message of an error of the lexer or of the parser, without the location that comes
/// first in its text (`1:7: message`).
fn without_location(error: &impl std::fmt::Display) -> String {
    let text = error.to_string();
    match text.split_once(": ") {
        Some((_, message)) => message.to_owned(),
        None => text,
    }
}

/// The failure of loading a module as the error the program fails with. A message of
/// `load_module_file` that is the diagnostic of an error of the lexer or of the parser
/// (`syntax_error_in`) keeps its kind; every other message is a type error, as before.
fn module_error(message: String) -> RuntimeError {
    if message.starts_with("parse error in ") || message.starts_with("lex error in ") {
        RuntimeError::SyntaxError { text: message }
    } else {
        RuntimeError::TypeError { msg: message }
    }
}

/// The diagnostic of an error of the lexer or of the parser in the source of the module
/// `path`: the kind comes first and once, then the module and the location in it
/// (`parse error in ./m.az: 2:1: ...`). `module_error` tells these messages apart.
fn syntax_error_in(path: &Path, error: azro_diagnostics::AzroError) -> String {
    use azro_diagnostics::AzroError;
    match error {
        AzroError::Lex(error) => format!("lex error in {}: {error}", path.display()),
        AzroError::Parse(error) => format!("parse error in {}: {error}", path.display()),
        AzroError::Runtime(error) => format!("runtime error in {}: {error}", path.display()),
    }
}

fn load_module_file(path: &Path) -> Result<HashMap<String, Value>, String> {
    let _load_guard = ModuleLoadGuard::enter(path)?;
    let limits = current_runtime_limits();
    let src = read_module_source(path, limits.max_string_length)?;
    let module = azro_parser::parse(&src).map_err(|error| syntax_error_in(path, error))?;
    let mut interp = Interpreter::with_runtime_limits(limits);
    // Set script_dir for nested imports
    interp.script_dir = path.parent().map(|p| p.to_path_buf());
    interp
        .exec_module(&module)
        .map_err(|e| format!("runtime error in {}: {}", path.display(), e))?;
    // Extract globals as exports
    let mut exports = HashMap::new();
    let globals = interp.globals.all_vars();
    for (name, value) in globals.iter() {
        // Skip builtins
        if let Value::NativeFunction { .. } = value {
            continue;
        }
        exports.insert(name.clone(), value.clone());
    }
    Ok(exports)
}

// =========================================================================
// Native module loading (Rust/C FFI via shared libraries)
// =========================================================================
//
// The interpreter itself cannot depend on `azro-pkg` (that would create a
// cyclic dependency), so native library loading is delegated through a
// function pointer hook. The azro-cli binary, which links both the
// interpreter and azro-pkg, sets the hook on startup via
// `set_native_loader_hook`.
//
// When the interpreter encounters `import foo` and:
//   1. `foo` is not in the stdlib registry, AND
//   2. `foo` is not a local .az file, AND
//   3. `foo` is a directory under ~/.azro/packages/foo/ containing
//      package.toml with kind = native or a [native] section,
//
// it calls the hook (if set) to load the shared library.

/// Minimal package metadata read from `package.toml` — only the fields
/// we need to decide whether to load a native library.
#[derive(Debug, Default)]
struct MinPackageMeta {
    /// The package name declared in the manifest.
    name: String,
    /// Whether the package declares a native module.
    is_native: bool,
    /// Whether the package combines a native module with an Azro wrapper.
    is_hybrid: bool,
    /// Path to the native library (empty = use default).
    native_library: String,
    /// The entry-point symbol (defaults to `azro_native_register`).
    entry_symbol: String,
    /// Azro source entry. Defaults to lib.az for source and hybrid packages.
    entry: String,
    /// Whether the manifest explicitly declared an entry field.
    entry_declared: bool,
}

/// Read just enough of `package.toml` to detect a native package.
///
/// We can't use azro_pkg::read_package_meta here (cyclic dep), so we
/// parse the few lines we care about directly.
fn read_minimal_package_meta(pkg_dir: &Path) -> Result<MinPackageMeta, std::io::Error> {
    use std::io::Read;

    const MAX_MANIFEST_BYTES: u64 = 1024 * 1024;
    let manifest_path = pkg_dir.join("package.toml");
    let metadata = std::fs::symlink_metadata(&manifest_path)?;
    if metadata.file_type().is_symlink() || !metadata.file_type().is_file() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "package manifest must be a regular file",
        ));
    }
    if metadata.len() > MAX_MANIFEST_BYTES {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "package manifest exceeds the 1 MiB limit",
        ));
    }
    let file = std::fs::File::open(&manifest_path)?;
    let mut content = String::new();
    file.take(MAX_MANIFEST_BYTES + 1)
        .read_to_string(&mut content)?;
    if content.len() as u64 > MAX_MANIFEST_BYTES {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "package manifest exceeds the 1 MiB limit",
        ));
    }

    let mut meta = MinPackageMeta {
        entry: "lib.az".to_string(),
        entry_symbol: "azro_native_register".to_string(),
        ..Default::default()
    };
    let mut in_native = false;
    let mut in_package = true;
    let mut saw_native_section = false;

    for line in content.lines() {
        let line = line.trim();
        if line.starts_with('#') || line.is_empty() {
            continue;
        }
        if line.starts_with('[') {
            in_package = false;
            // Match the canonical package parser: only these supported
            // native tables change package kind. An unrelated [native.*]
            // table must not turn a source package into executable native code.
            in_native = line == "[native]" || line == "[native.features]";
            if in_native {
                saw_native_section = true;
            }
            continue;
        }
        if let Some(eq_pos) = line.find('=') {
            let key = line[..eq_pos].trim();
            let val = line[eq_pos + 1..].trim();
            let s = parse_toml_str(val);
            if in_native {
                match key {
                    "library" => meta.native_library = s,
                    "entry_symbol" | "symbol" => meta.entry_symbol = s,
                    _ => {}
                }
            } else if in_package {
                match key {
                    "name" => meta.name = s,
                    "kind" => match s.to_lowercase().as_str() {
                        "native" | "rust" | "c" | "ffi" => {
                            meta.is_native = true;
                            meta.is_hybrid = false;
                        }
                        "hybrid" | "mixed" => {
                            meta.is_native = true;
                            meta.is_hybrid = true;
                        }
                        "az" => {
                            meta.is_native = false;
                            meta.is_hybrid = false;
                        }
                        _ => {}
                    },
                    "entry" => {
                        meta.entry = s;
                        meta.entry_declared = true;
                    }
                    _ => {}
                }
            }
        }
    }

    if saw_native_section {
        meta.is_native = true;
    }
    if meta.entry_declared && meta.entry.is_empty() {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "package manifest entry cannot be empty",
        ));
    }
    if meta.is_native && !meta.is_hybrid && !meta.entry_declared {
        meta.entry.clear();
    }
    Ok(meta)
}

fn parse_toml_str(val: &str) -> String {
    let v = val.trim();
    if v.starts_with('"') && v.ends_with('"') && v.len() >= 2 {
        v[1..v.len() - 1].to_string()
    } else {
        v.to_string()
    }
}

/// Return the path to a package directory in `~/.azro/packages/<name>/`,
/// or `None` if it doesn't exist.
fn global_package_dir(name: &str) -> Option<PathBuf> {
    if !is_safe_module_name(name) {
        return None;
    }
    let home = std::env::var("HOME")
        .or_else(|_| std::env::var("USERPROFILE"))
        .ok()?;
    let packages_dir = PathBuf::from(home).join(".azro").join("packages");
    let packages_root = packages_dir.canonicalize().ok()?;
    let pkg_dir = packages_dir.join(name);
    let metadata = std::fs::symlink_metadata(&pkg_dir).ok()?;
    if metadata.file_type().is_symlink() || !metadata.file_type().is_dir() {
        return None;
    }
    let canonical = pkg_dir.canonicalize().ok()?;
    if canonical.parent() != Some(packages_root.as_path())
        || canonical.file_name() != Some(std::ffi::OsStr::new(name))
    {
        return None;
    }
    Some(canonical)
}

/// Resolve one installed package source file, rejecting absolute paths,
/// traversal, symlinks in every component, and files outside the package root.
fn checked_global_package_source_file(package_dir: &Path, entry: &str) -> Option<PathBuf> {
    if entry.is_empty()
        || entry.len() > 1024
        || entry
            .chars()
            .any(|character| character == '\\' || character == '\0' || character.is_control())
    {
        return None;
    }

    let components: Vec<_> = Path::new(entry).components().collect();
    if components.is_empty()
        || components
            .iter()
            .any(|component| !matches!(component, std::path::Component::Normal(_)))
    {
        return None;
    }

    let mut current = package_dir.to_path_buf();
    for (index, component) in components.iter().enumerate() {
        let std::path::Component::Normal(part) = component else {
            return None;
        };
        current.push(part);
        let metadata = std::fs::symlink_metadata(&current).ok()?;
        if metadata.file_type().is_symlink() {
            return None;
        }

        let is_last = index + 1 == components.len();
        if is_last && !metadata.file_type().is_file() {
            return None;
        }
        if !is_last && !metadata.file_type().is_dir() {
            return None;
        }
    }

    let canonical = current.canonicalize().ok()?;
    canonical.starts_with(package_dir).then_some(canonical)
}

/// Resolve the manifest-declared entry first. Legacy packages without an
/// entry field retain the conventional lib.az/main.az/name.az fallback order.
fn global_package_source_file(
    package_dir: &Path,
    name: &str,
    declared_entry: Option<&str>,
) -> Option<PathBuf> {
    match declared_entry {
        // An empty entry in a manifest means native-only: do not discover an
        // incidental lib.az/main.az file and treat it as an undeclared wrapper.
        Some("") => return None,
        // An explicit manifest entry is authoritative. Never silently execute
        // a different conventional file if the declared file is invalid/missing.
        Some(entry) => return checked_global_package_source_file(package_dir, entry),
        // Only legacy source packages without a manifest use conventional names.
        None => {}
    }

    for entry in ["lib.az", "main.az", &format!("{}.az", name)] {
        if let Some(path) = checked_global_package_source_file(package_dir, entry) {
            return Some(path);
        }
    }
    None
}

#[cfg(test)]
mod installed_package_source_tests {
    use super::*;
    use std::fs;

    fn package_dir(label: &str) -> PathBuf {
        let path = std::env::temp_dir().join(format!(
            "azro-installed-source-{}-{}",
            std::process::id(),
            label
        ));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create package test directory");
        path.canonicalize().expect("canonical package directory")
    }

    #[test]
    fn prefers_a_manifest_declared_nested_entry() {
        let package = package_dir("declared-entry");
        let source = package.join("src");
        fs::create_dir(&source).expect("create src directory");
        let declared = source.join("main.az");
        fs::write(&declared, "export answer = 42").expect("write declared entry");
        fs::write(package.join("lib.az"), "export answer = 0").expect("write fallback");

        assert_eq!(
            global_package_source_file(&package, "demo", Some("src/main.az")),
            Some(declared.canonicalize().expect("canonical declared entry"))
        );

        fs::remove_dir_all(package).expect("cleanup");
    }

    #[test]
    fn does_not_discover_a_wrapper_for_native_only_manifest() {
        let package = package_dir("native-only-no-wrapper");
        fs::write(package.join("lib.az"), "export answer = 42").expect("write incidental file");

        assert_eq!(global_package_source_file(&package, "demo", Some("")), None);

        fs::remove_dir_all(package).expect("cleanup");
    }

    #[test]
    fn does_not_fallback_when_a_declared_entry_is_missing_or_invalid() {
        let package = package_dir("missing-declared-entry");
        fs::write(package.join("lib.az"), "export answer = 0").expect("write fallback");

        assert_eq!(
            global_package_source_file(&package, "demo", Some("missing/main.az")),
            None
        );
        assert_eq!(
            global_package_source_file(&package, "demo", Some("../outside.az")),
            None
        );

        fs::remove_dir_all(package).expect("cleanup");
    }

    #[test]
    fn minimal_manifest_defaults_source_packages_to_lib_az() {
        let package = package_dir("minimal-manifest-default-az-entry");
        fs::write(
            package.join("package.toml"),
            "name = \"demo\"\nkind = \"az\"\n",
        )
        .expect("write manifest");

        let metadata = read_minimal_package_meta(&package).expect("manifest should be readable");
        assert_eq!(metadata.entry, "lib.az");
        assert!(!metadata.is_native);
        assert!(!metadata.is_hybrid);

        fs::remove_dir_all(package).expect("cleanup");
    }

    #[test]
    fn unrelated_native_subtables_do_not_turn_source_packages_native() {
        let package = package_dir("unrelated-native-subtable");
        fs::write(
            package.join("package.toml"),
            "name = \"demo\"\nkind = \"az\"\n[native.metadata]\nlabel = \"documentation\"\n",
        )
        .expect("write manifest");

        let metadata = read_minimal_package_meta(&package).expect("manifest should be readable");
        assert!(!metadata.is_native);
        assert!(!metadata.is_hybrid);

        fs::remove_dir_all(package).expect("cleanup");
    }

    #[test]
    fn source_manifest_without_entry_preserves_legacy_main_file_fallback() {
        let package = package_dir("manifest-main-fallback");
        fs::write(
            package.join("package.toml"),
            "name = \"demo\"\nkind = \"az\"\n",
        )
        .expect("write manifest");
        let main = package.join("main.az");
        fs::write(&main, "export answer = 42").expect("write main entry");

        let metadata = read_minimal_package_meta(&package).expect("manifest should be readable");
        assert!(!metadata.entry_declared);
        let declared_entry = if metadata.is_native || metadata.entry_declared {
            Some(metadata.entry.as_str())
        } else {
            None
        };
        assert_eq!(
            global_package_source_file(&package, "demo", declared_entry),
            Some(main.canonicalize().expect("canonical main entry"))
        );

        fs::remove_dir_all(package).expect("cleanup");
    }

    #[test]
    fn minimal_manifest_defaults_hybrid_packages_to_lib_az() {
        let package = package_dir("minimal-manifest-default-hybrid-entry");
        fs::write(
            package.join("package.toml"),
            "name = \"demo\"\nkind = \"hybrid\"\n[native]\n",
        )
        .expect("write manifest");

        let metadata = read_minimal_package_meta(&package).expect("manifest should be readable");
        assert_eq!(metadata.entry, "lib.az");
        assert!(metadata.is_native);
        assert!(metadata.is_hybrid);

        fs::remove_dir_all(package).expect("cleanup");
    }

    #[test]
    fn minimal_manifest_leaves_native_only_entry_empty() {
        let package = package_dir("minimal-manifest-native-only");
        fs::write(
            package.join("package.toml"),
            "name = \"demo\"\nkind = \"native\"\n[native]\n",
        )
        .expect("write manifest");

        let metadata = read_minimal_package_meta(&package).expect("manifest should be readable");
        assert!(metadata.entry.is_empty());
        assert!(metadata.is_native);
        assert!(!metadata.is_hybrid);

        fs::remove_dir_all(package).expect("cleanup");
    }

    #[test]
    fn minimal_manifest_reader_extracts_package_name() {
        let package = package_dir("minimal-manifest-name");
        fs::write(
            package.join("package.toml"),
            "name = \"demo\"\nkind = \"az\"\nentry = \"main.az\"\n",
        )
        .expect("write manifest");

        let metadata = read_minimal_package_meta(&package).expect("manifest should be readable");
        assert_eq!(metadata.name, "demo");

        fs::remove_dir_all(package).expect("cleanup");
    }

    #[test]
    fn minimal_manifest_reader_extracts_declared_package_entry() {
        let package = package_dir("minimal-manifest-entry");
        fs::write(
            package.join("package.toml"),
            "name = \"demo\"\nkind = \"az\"\nentry = \"src/main.az\"\n",
        )
        .expect("write manifest");

        let metadata = read_minimal_package_meta(&package).expect("manifest should be readable");
        assert_eq!(metadata.entry, "src/main.az");

        fs::remove_dir_all(package).expect("cleanup");
    }

    #[test]
    fn resolves_a_regular_package_entry_file() {
        let package = package_dir("regular");
        let entry = package.join("lib.az");
        fs::write(&entry, "export answer = 42").expect("write entry file");

        assert_eq!(
            global_package_source_file(&package, "demo", None),
            Some(entry.canonicalize().expect("canonical entry"))
        );

        fs::remove_dir_all(package).expect("cleanup");
    }

    #[cfg(unix)]
    #[test]
    fn skips_symlinked_entry_files_and_uses_a_regular_fallback() {
        use std::os::unix::fs::symlink;

        let package = package_dir("symlink");
        let outside = package.parent().expect("temp parent").join(format!(
            "azro-outside-{}-{}.az",
            std::process::id(),
            "symlink"
        ));
        fs::write(&outside, "export secret = true").expect("write outside file");
        symlink(&outside, package.join("lib.az")).expect("create lib.az symlink");
        let fallback = package.join("main.az");
        fs::write(&fallback, "export answer = 42").expect("write fallback entry");

        assert_eq!(
            global_package_source_file(&package, "demo", None),
            Some(fallback.canonicalize().expect("canonical fallback"))
        );

        fs::remove_file(outside).expect("remove outside file");
        fs::remove_dir_all(package).expect("cleanup");
    }
}

/// Compute the platform-appropriate shared-library filename.
///
/// `libfoo` on Linux → `libfoo.so`
/// `libfoo` on macOS → `libfoo.dylib`
/// `foo`    on Windows → `foo.dll`
pub fn native_library_filename(base: &str) -> String {
    #[cfg(target_os = "windows")]
    {
        if base.ends_with(".dll") {
            base.to_string()
        } else {
            format!("{}.dll", base.trim_start_matches("lib"))
        }
    }
    #[cfg(target_os = "macos")]
    {
        if base.ends_with(".dylib") {
            base.to_string()
        } else {
            format!("lib{}.dylib", base.trim_start_matches("lib"))
        }
    }
    #[cfg(not(any(target_os = "windows", target_os = "macos")))]
    {
        if base.ends_with(".so") {
            base.to_string()
        } else {
            format!("lib{}.so", base.trim_start_matches("lib"))
        }
    }
}

/// Signature of the native-loader hook.
///
/// The hook is set by `azro-cli` (which links `azro-pkg`) on startup.
/// It loads the shared library, reads the entry-point symbol, and
/// registers the module with `MODULE_REGISTRY`.
pub type NativeLoaderHook = fn(
    pkg_dir: &Path,
    lib_path: &Path,
    entry_symbol: &str,
    module_name: &str,
) -> Result<String, String>;

/// Immutable one-time hook: safe to initialize from concurrent embedding threads.
static NATIVE_LOADER_HOOK: OnceLock<NativeLoaderHook> = OnceLock::new();

fn native_loader_hook() -> Option<NativeLoaderHook> {
    NATIVE_LOADER_HOOK.get().copied()
}

pub fn set_native_loader_hook(hook: NativeLoaderHook) {
    let _ = NATIVE_LOADER_HOOK.set(hook);
}

#[cfg(test)]
mod runtime_limits_regression_tests {
    use super::*;

    fn test_limits(max_instructions: u64) -> RuntimeLimits {
        RuntimeLimits {
            max_call_depth: 32,
            max_instructions,
            max_collection_size: 128,
            max_string_length: 4096,
        }
    }

    #[test]
    fn native_callbacks_observe_the_executing_interpreters_limits() {
        let mut interpreter = Interpreter::with_runtime_limits(test_limits(17));
        interpreter.globals.define(
            "read_budget",
            native_function("read_budget", |_, _| {
                Ok(Value::Int(current_runtime_limits().max_instructions as i64))
            }),
        );

        let module = azro_parser::parse("observed = read_budget()").unwrap();
        interpreter.exec_module(&module).unwrap();

        assert!(matches!(
            interpreter.globals.get("observed"),
            Some(Value::Int(17))
        ));
        assert_eq!(
            current_runtime_limits().max_instructions,
            RuntimeLimits::default().max_instructions,
            "execution context must be restored after the module finishes"
        );
    }

    #[test]
    fn execution_context_is_restored_when_a_native_callback_fails() {
        let mut interpreter = Interpreter::with_runtime_limits(test_limits(23));
        interpreter.globals.define(
            "fail",
            native_function("fail", |_, _| {
                Err(RuntimeError::ValueError {
                    msg: "intentional regression-test failure".into(),
                })
            }),
        );

        let module = azro_parser::parse("fail()").unwrap();
        assert!(matches!(
            interpreter.exec_module(&module),
            Err(RuntimeError::ValueError { .. })
        ));
        assert_eq!(
            current_runtime_limits().max_instructions,
            RuntimeLimits::default().max_instructions
        );
    }

    #[test]
    fn string_repeat_method_obeys_string_limit() {
        let mut interpreter = Interpreter::with_runtime_limits(test_limits(100));
        let module = azro_parser::parse("result = \"abcd\".repeat(4611686018427387904)").unwrap();

        assert!(matches!(
            interpreter.exec_module(&module),
            Err(RuntimeError::SizeLimitExceeded { limit: 4096 })
        ));
    }

    #[test]
    fn expanding_string_methods_obey_string_limit() {
        let mut interpreter = Interpreter::with_runtime_limits(test_limits(100));
        let module = azro_parser::parse("expanded_case = (\"ß\" * 2049).upper()").unwrap();
        assert!(matches!(
            interpreter.exec_module(&module),
            Err(RuntimeError::SizeLimitExceeded { limit: 4096 })
        ));

        let mut interpreter = Interpreter::with_runtime_limits(test_limits(100));
        let module = azro_parser::parse(
            "replacement = \"x\" * 2048\nexpanded = \"aaa\".replace(\"a\", replacement)",
        )
        .unwrap();
        assert!(matches!(
            interpreter.exec_module(&module),
            Err(RuntimeError::SizeLimitExceeded { limit: 4096 })
        ));
    }

    #[test]
    fn split_and_iterable_conversion_obey_collection_limit() {
        let mut interpreter = Interpreter::with_runtime_limits(test_limits(100));
        let text = "a".repeat(129);
        let source = format!("text = \"{text}\"\nparts = text.split(\"\")");
        let module = azro_parser::parse(&source).unwrap();

        assert!(matches!(
            interpreter.exec_module(&module),
            Err(RuntimeError::SizeLimitExceeded { limit: 128 })
        ));

        let mut interpreter = Interpreter::with_runtime_limits(test_limits(100));
        let source = format!("result = min(\"{text}\")");
        let module = azro_parser::parse(&source).unwrap();
        assert!(matches!(
            interpreter.exec_module(&module),
            Err(RuntimeError::SizeLimitExceeded { limit: 128 })
        ));
    }

    #[test]
    fn tuple_literal_obeys_collection_limit() {
        let mut interpreter = Interpreter::with_runtime_limits(test_limits(100));
        let values = (0..129).map(|_| "0").collect::<Vec<_>>().join(", ");
        let source = format!("result = ({values})");
        let module = azro_parser::parse(&source).unwrap();

        assert!(matches!(
            interpreter.exec_module(&module),
            Err(RuntimeError::SizeLimitExceeded { limit: 128 })
        ));
    }

    #[test]
    fn string_repetition_rejects_multiplication_overflow() {
        let mut interpreter = Interpreter::with_runtime_limits(test_limits(100));
        let module = azro_parser::parse("result = \"abcd\" * 4611686018427387904").unwrap();

        assert!(matches!(
            interpreter.exec_module(&module),
            Err(RuntimeError::SizeLimitExceeded { limit: 4096 })
        ));
    }

    #[test]
    fn list_repetition_rejects_multiplication_overflow() {
        let mut interpreter = Interpreter::with_runtime_limits(test_limits(100));
        let module = azro_parser::parse("result = [1, 2, 3, 4] * 4611686018427387904").unwrap();

        assert!(matches!(
            interpreter.exec_module(&module),
            Err(RuntimeError::SizeLimitExceeded { limit: 128 })
        ));
    }

    #[test]
    fn empty_string_and_list_repetition_do_not_loop_for_huge_counts() {
        let mut interpreter = Interpreter::with_runtime_limits(test_limits(100));
        let module = azro_parser::parse(
            "empty_text = \"\" * 9223372036854775807\nempty_list = [] * 9223372036854775807",
        )
        .unwrap();
        interpreter.exec_module(&module).unwrap();

        assert!(
            matches!(interpreter.globals.get("empty_text"), Some(Value::Str(value)) if value.is_empty())
        );
        assert!(
            matches!(interpreter.globals.get("empty_list"), Some(Value::List(value)) if value.borrow().is_empty())
        );
    }

    #[test]
    fn range_stops_cleanly_at_integer_boundaries() {
        let mut interpreter = Interpreter::with_runtime_limits(test_limits(100));
        let module = azro_parser::parse(
            "ascending = range(9223372036854775806, 9223372036854775807, 2)\ndescending = range(-9223372036854775807, -9223372036854775807 - 1, -2)",
        )
        .unwrap();
        interpreter.exec_module(&module).unwrap();

        for (name, expected) in [
            ("ascending", 9223372036854775806i64),
            ("descending", -9223372036854775807i64),
        ] {
            let Some(Value::List(values)) = interpreter.globals.get(name) else {
                panic!("{name} should be a list");
            };
            let values = values.borrow();
            assert_eq!(values.len(), 1);
            assert!(matches!(values.first(), Some(Value::Int(value)) if *value == expected));
        }
    }

    #[test]
    fn instruction_budget_returns_the_instruction_limit_error() {
        let mut interpreter = Interpreter::with_runtime_limits(test_limits(1));
        let module = azro_parser::parse("first = 1\nsecond = 2").unwrap();

        assert!(matches!(
            interpreter.exec_module(&module),
            Err(RuntimeError::InstructionLimitExceeded { limit: 1 })
        ));
    }
}

/// The slice of card AZ-0063 on the call path of the interpreter: the table
/// of section 3 of `docs/architecture/LANGUAGE_TRANSFORM.md`.
#[cfg(test)]
mod slice_tests {
    use super::{Interpreter, Value, slice_bounds};

    /// Runs the source and gives the value of the global `result`, written as
    /// `print` writes it.
    fn printed(source: &str) -> String {
        let mut interpreter = Interpreter::new();
        let module = azro_parser::parse(source).expect("the source parses");
        interpreter.exec_module(&module).expect("the source runs");
        interpreter
            .globals
            .get("result")
            .map(|value| value.to_string())
            .expect("`result` is defined")
    }

    /// The run-time error of the source, as the diagnostic prints its text.
    fn error_of(source: &str) -> String {
        let mut interpreter = Interpreter::new();
        let module = azro_parser::parse(source).expect("the source parses");
        match interpreter.exec_module(&module) {
            Err(error) => error.to_string(),
            Ok(()) => panic!("{source:?} must fail"),
        }
    }

    #[test]
    fn a_slice_of_a_list_follows_the_table() {
        let cases = [
            ("result = xs[1:3]", "[1, 2]"),
            ("result = xs[-2:]", "[4, 5]"),
            ("result = xs[::2]", "[0, 2, 4]"),
            ("result = xs[::-1]", "[5, 4, 3, 2, 1, 0]"),
            ("result = xs[4:1:-1]", "[4, 3, 2]"),
            ("result = xs[3:1]", "[]"),
            ("result = xs[10:20]", "[]"),
            ("result = xs[:]", "[0, 1, 2, 3, 4, 5]"),
            ("result = xs[1:]", "[1, 2, 3, 4, 5]"),
            ("result = xs[:3]", "[0, 1, 2]"),
            ("result = xs[5:0:-2]", "[5, 3, 1]"),
            ("result = xs[-100:100]", "[0, 1, 2, 3, 4, 5]"),
            ("result = xs[100:]", "[]"),
            ("result = xs[:-100]", "[]"),
            ("result = xs[-1:-3:-1]", "[5, 4]"),
            ("result = xs[1:3:1]", "[1, 2]"),
            ("result = xs[3:1:-1]", "[3, 2]"),
            ("result = xs[6::-1]", "[5, 4, 3, 2, 1, 0]"),
            ("result = xs[:6:-1]", "[]"),
            // A bool is 1 or 0, as for the index.
            ("result = xs[true:3]", "[1, 2]"),
            // The bounds are expressions.
            ("n = 2\nresult = xs[n - 1:n + 1]", "[1, 2]"),
        ];
        for (source, expected) in cases {
            assert_eq!(
                printed(&format!("xs = [0, 1, 2, 3, 4, 5]\n{source}")),
                expected,
                "{source}"
            );
        }
        // The walk stops when the index overflows, as `range` does.
        assert_eq!(
            printed("xs = [0, 1, 2, 3, 4, 5]\nresult = xs[::9223372036854775807]"),
            "[0]"
        );
        assert_eq!(
            printed("xs = [0, 1, 2, 3, 4, 5]\nresult = xs[::-9223372036854775807]"),
            "[5]"
        );
        assert_eq!(
            printed("xs = [0, 1, 2, 3, 4, 5]\nresult = xs[-9223372036854775807 - 1::-1]"),
            "[]"
        );
        assert_eq!(
            printed("xs = [0, 1, 2, 3, 4, 5]\nresult = xs[9223372036854775807:]"),
            "[]"
        );
        assert_eq!(printed("xs = []\nresult = xs[::-1]"), "[]");
    }

    #[test]
    fn a_slice_of_a_string_counts_unicode_scalar_values() {
        let cases = [
            ("result = s[1:3]", "él"),
            ("result = s[-3:]", "llo"),
            ("result = s[::-1]", "olléh"),
            ("result = s[1:]", "éllo"),
            ("result = s[:2]", "hé"),
            ("result = s[::2]", "hlo"),
            ("result = s[4:1:-1]", "oll"),
            ("result = s[10:]", ""),
            ("result = s[1:0]", ""),
        ];
        for (source, expected) in cases {
            assert_eq!(
                printed(&format!("s = \"héllo\"\n{source}")),
                expected,
                "{source}"
            );
        }
        assert_eq!(printed("result = \"\"[1:]"), "");
        assert_eq!(printed("result = \"\"[::-1]"), "");
        // The unit is the scalar value, never the byte: a slice keeps the
        // string well formed.
        assert_eq!(printed("result = \"日本語\"[1:3]"), "本語");
    }

    #[test]
    fn a_slice_is_a_new_object_and_shares_its_elements() {
        let mut interpreter = Interpreter::new();
        let module = azro_parser::parse(
            "xs = [[1], 2]\nys = xs[:]\nresult = xs[:] is xs\nshared = ys[0] is xs[0]",
        )
        .unwrap();
        interpreter.exec_module(&module).unwrap();
        assert_eq!(
            interpreter.globals.get("result").map(|v| v.to_string()),
            Some("false".to_string())
        );
        assert_eq!(
            interpreter.globals.get("shared").map(|v| v.to_string()),
            Some("true".to_string())
        );
        assert_eq!(
            interpreter.globals.get("ys").map(|v| v.to_string()),
            Some("[[1], 2]".to_string())
        );
        // The copy does not follow a later change of the operand.
        let module = azro_parser::parse("xs.append(3)").unwrap();
        interpreter.exec_module(&module).unwrap();
        assert_eq!(
            interpreter.globals.get("ys").map(|v| v.to_string()),
            Some("[[1], 2]".to_string())
        );
    }

    #[test]
    fn the_errors_keep_their_texts_and_their_order() {
        let xs = "xs = [0, 1, 2, 3, 4, 5]\n";
        assert_eq!(
            error_of(&format!("{xs}result = xs[1:2:0]")),
            "value error: slice step cannot be zero"
        );
        assert_eq!(
            error_of(&format!("{xs}result = xs[::0]")),
            "value error: slice step cannot be zero"
        );
        assert_eq!(
            error_of(&format!("{xs}result = xs[1.0:2]")),
            "type error: expected int, got float"
        );
        assert_eq!(
            error_of(&format!("{xs}result = xs[0:\"two\"]")),
            "type error: expected int, got str"
        );
        assert_eq!(
            error_of(&format!("{xs}result = xs[0:2:\"one\"]")),
            "type error: expected int, got str"
        );
        assert_eq!(
            error_of("result = 5[0:1]"),
            "type error: int does not support slicing"
        );
        assert_eq!(
            error_of("result = (1, 2)[0:1]"),
            "type error: tuple does not support slicing"
        );
        assert_eq!(
            error_of("result = {\"a\": 1}[0:1]"),
            "type error: dict does not support slicing"
        );
        // The operand, then the step, then the start, then the end.
        assert_eq!(
            error_of(&format!("{xs}result = 5[\"a\":\"b\":0]")),
            "type error: int does not support slicing"
        );
        assert_eq!(
            error_of(&format!("{xs}result = xs[\"a\":\"b\":0]")),
            "value error: slice step cannot be zero"
        );
        assert_eq!(
            error_of(&format!("{xs}result = xs[1.0:\"b\":1]")),
            "type error: expected int, got float"
        );
        assert_eq!(
            error_of(&format!("{xs}result = xs[1:\"b\":1]")),
            "type error: expected int, got str"
        );
    }

    #[test]
    fn the_operand_and_the_bounds_are_evaluated_left_to_right_once() {
        assert_eq!(
            printed(
                "xs = [0, 1, 2, 3, 4, 5]\norder = []\n\
                 fn a()\n    order.append(\"a\")\n    1\n\
                 result = xs[a():a():a()]",
            ),
            "[]"
        );
        let mut interpreter = Interpreter::new();
        let module = azro_parser::parse(
            "xs = [0, 1, 2, 3, 4, 5]\norder = []\n\
             fn a()\n    order.append(\"a\")\n    1\n\
             fn bad()\n    order.append(\"bad\")\n    \"x\"\n\
             ys = xs[bad():a():a()]",
        )
        .unwrap();
        let error = interpreter.exec_module(&module).unwrap_err();
        assert_eq!(error.to_string(), "type error: expected int, got str");
        // The three bounds ran, once each, left to right, before the check.
        assert_eq!(
            interpreter.globals.get("order").map(|v| v.to_string()),
            Some("['bad', 'a', 'a']".to_string())
        );
    }

    #[test]
    fn slice_bounds_follow_the_table() {
        // n, start, end, step, (first, stop)
        let cases = [
            (6, None, None, 1, (0, 6)),
            (6, None, None, -1, (5, -1)),
            (6, Some(1), Some(3), 1, (1, 3)),
            (6, Some(-2), None, 1, (4, 6)),
            (6, Some(4), Some(1), -1, (4, 1)),
            (6, Some(-100), Some(100), 1, (0, 6)),
            (6, Some(100), None, 1, (6, 6)),
            (6, None, Some(-100), 1, (0, 0)),
            (6, Some(6), None, -1, (5, -1)),
            (6, None, Some(6), -1, (5, 5)),
            (6, Some(3), Some(1), 1, (3, 1)),
            (6, Some(1), Some(3), -1, (1, 3)),
            (0, None, None, 1, (0, 0)),
            (0, None, None, -1, (-1, -1)),
            (6, Some(i64::MIN), Some(i64::MAX), 1, (0, 6)),
            (6, Some(i64::MIN), None, -1, (-1, -1)),
            (6, Some(i64::MAX), Some(i64::MAX), -1, (5, 5)),
        ];
        for (n, start, end, step, expected) in cases {
            assert_eq!(slice_bounds(n, start, end, step), expected);
        }
    }

    #[test]
    fn a_slice_of_a_list_is_a_list_and_a_slice_of_a_string_a_string() {
        let mut interpreter = Interpreter::new();
        let module = azro_parser::parse("result = [1, 2][:]\ntext = \"ab\"[::-1]").unwrap();
        interpreter.exec_module(&module).unwrap();
        assert_eq!(
            interpreter.globals.get("result").map(|v| v.to_string()),
            Some("[1, 2]".to_string())
        );
        assert!(matches!(
            interpreter.globals.get("result"),
            Some(Value::List(_))
        ));
        assert_eq!(
            interpreter.globals.get("text").map(|v| v.to_string()),
            Some("ba".to_string())
        );
        assert!(matches!(
            interpreter.globals.get("text"),
            Some(Value::Str(_))
        ));
    }
}

#[cfg(test)]
mod core_semantics_regression_tests {
    use super::{Value, compare_values, run, values_equal};
    use std::cmp::Ordering;

    #[test]
    fn mixed_integer_float_comparison_preserves_integer_precision() {
        let integer = Value::Int(9_007_199_254_740_993);
        let float = Value::Float(9_007_199_254_740_992.0);
        assert!(!values_equal(&integer, &float));
        assert_eq!(compare_values(&integer, &float), Ordering::Greater);
        assert_eq!(compare_values(&float, &integer), Ordering::Less);
    }

    #[test]
    fn integer_floor_division_and_modulo_follow_floor_semantics() {
        assert!(matches!(
            run("a = 3 // -2\nb = 3 % -2").unwrap(),
            Value::None
        ));
        let module = azro_parser::parse("a = 3 // -2\nb = 3 % -2").unwrap();
        let mut interpreter = super::Interpreter::new();
        interpreter.exec_module(&module).unwrap();
        assert!(matches!(interpreter.globals.get("a"), Some(Value::Int(-2))));
        assert!(matches!(interpreter.globals.get("b"), Some(Value::Int(-1))));
    }

    #[test]
    fn integer_division_overflow_returns_a_language_error() {
        let module = azro_parser::parse("x = (-9223372036854775807 - 1) // -1").unwrap();
        let mut interpreter = super::Interpreter::new();
        assert!(interpreter.exec_module(&module).is_err());
    }

    #[test]
    fn large_integer_power_uses_all_exponent_bits() {
        let module = azro_parser::parse("x = 2 ** 4294967296").unwrap();
        let mut interpreter = super::Interpreter::new();
        interpreter.exec_module(&module).unwrap();
        assert!(matches!(interpreter.globals.get("x"), Some(Value::Int(0))));
    }

    #[test]
    fn invalid_shift_counts_are_rejected() {
        let module = azro_parser::parse("x = 1 << -1").unwrap();
        let mut interpreter = super::Interpreter::new();
        assert!(interpreter.exec_module(&module).is_err());
    }

    #[test]
    fn float_floor_division_by_zero_is_rejected() {
        for source in ["x = 1.0 // 0.0", "x = 1 // 0.0", "x = 1.0 // 0"] {
            let module = azro_parser::parse(source).unwrap();
            let mut interpreter = super::Interpreter::new();
            assert!(interpreter.exec_module(&module).is_err(), "{source}");
        }
    }
}

#[cfg(test)]
mod call_binding_regression_tests {
    use super::{Interpreter, RuntimeError, Value};

    fn run_value(source: &str) -> Result<Value, RuntimeError> {
        let module = azro_parser::parse(source).map_err(|error| RuntimeError::TypeError {
            msg: error.to_string(),
        })?;
        let mut interpreter = Interpreter::new();
        interpreter.exec_module(&module)?;
        Ok(interpreter.globals.get("result").unwrap_or(Value::None))
    }

    #[test]
    fn rejects_too_many_positional_function_arguments() {
        assert!(run_value("fn f(a):\n    return a\nresult = f(1, 2)").is_err());
    }

    #[test]
    fn rejects_unknown_duplicate_and_conflicting_keyword_arguments() {
        for source in [
            "fn f(a):\n    return a\nresult = f(unknown=1)",
            "fn f(a):\n    return a\nresult = f(a=1, a=2)",
            "fn f(a):\n    return a\nresult = f(1, a=2)",
        ] {
            assert!(run_value(source).is_err(), "{source}");
        }
    }

    #[test]
    fn allows_valid_positional_keyword_and_default_arguments() {
        assert!(matches!(
            run_value("fn f(a, b=3):\n    return a + b\nresult = f(4)").unwrap(),
            Value::Int(7)
        ));
        assert!(matches!(
            run_value("fn f(a, b=3):\n    return a + b\nresult = f(a=4, b=5)").unwrap(),
            Value::Int(9)
        ));
    }

    #[test]
    fn rejects_constructor_arguments_without_initializer() {
        assert!(run_value("class Empty:\n    pass\nresult = Empty(1)").is_err());
    }
}

#[cfg(test)]
mod destructuring_regression_tests {
    use super::{Interpreter, RuntimeError, Value};

    #[test]
    fn list_destructuring_requires_exact_arity_without_rest() {
        for source in ["let [a, b] = [1]", "let [a, b] = [1, 2, 3]"] {
            let module = azro_parser::parse(source).unwrap();
            let mut interpreter = Interpreter::new();
            assert!(
                matches!(
                    interpreter.exec_module(&module),
                    Err(RuntimeError::ValueError { .. })
                ),
                "{source}"
            );
        }
    }

    #[test]
    fn list_destructuring_rest_captures_remaining_values() {
        let module = azro_parser::parse("let [a, *rest] = [1, 2, 3]").unwrap();
        let mut interpreter = Interpreter::new();
        interpreter.exec_module(&module).unwrap();
        assert!(matches!(interpreter.globals.get("a"), Some(Value::Int(1))));
        assert!(
            matches!(interpreter.globals.get("rest"), Some(Value::List(values)) if values.borrow().len() == 2)
        );
    }

    #[test]
    fn dict_destructuring_rejects_missing_keys() {
        let module = azro_parser::parse("let {required} = {}").unwrap();
        let mut interpreter = Interpreter::new();
        assert!(matches!(
            interpreter.exec_module(&module),
            Err(RuntimeError::KeyNotFound { key }) if key == "required"
        ));
    }
}

#[cfg(test)]
mod import_and_unicode_regression_tests {
    use super::{RuntimeError, load_module_file};
    use std::fs;

    #[test]
    fn string_find_returns_character_index_not_utf8_byte_index() {
        let module = azro_parser::parse("result = \"é猫x\".find(\"x\")").unwrap();
        let mut interpreter = super::Interpreter::new();
        interpreter.exec_module(&module).unwrap();
        assert!(matches!(
            interpreter.globals.get("result"),
            Some(super::Value::Int(2))
        ));
    }

    #[test]
    fn string_find_checks_exact_argument_count() {
        let module = azro_parser::parse("result = \"abc\".find(\"a\", \"b\")").unwrap();
        let mut interpreter = super::Interpreter::new();
        assert!(matches!(
            interpreter.exec_module(&module),
            Err(RuntimeError::WrongArgCount { .. })
        ));
    }

    #[test]
    fn detects_direct_and_indirect_module_import_cycles() {
        let root = std::env::temp_dir().join(format!("azro-import-cycle-{}", std::process::id()));
        let _ = fs::remove_dir_all(&root);
        fs::create_dir_all(&root).unwrap();
        let a = root.join("a.az");
        let b = root.join("b.az");
        fs::write(&a, "import b\n").unwrap();
        fs::write(&b, "import a\n").unwrap();

        let error = load_module_file(&a)
            .err()
            .expect("cyclic import must be rejected");
        assert!(error.contains("cyclic module import"));

        fs::remove_dir_all(&root).unwrap();
    }
}

#[cfg(test)]
mod cyclic_value_regression_tests {
    use super::{OrdKey, Value, repr, values_equal};
    use std::cell::RefCell;
    use std::collections::HashMap;
    use std::rc::Rc;

    #[test]
    fn formatting_cyclic_lists_and_dictionaries_terminates() {
        let list = Rc::new(RefCell::new(Vec::new()));
        list.borrow_mut().push(Value::List(list.clone()));
        let value = Value::List(list);
        assert!(value.to_string().contains("[...]"));
        assert!(repr(&value).contains("[...]"));

        let map = Rc::new(RefCell::new(HashMap::new()));
        map.borrow_mut()
            .insert(OrdKey::Str("self".into()), Value::Dict(map.clone()));
        let value = Value::Dict(map);
        assert!(value.to_string().contains("{...}"));
    }

    #[test]
    fn recursive_equality_terminates_and_compares_dictionaries() {
        let left = Rc::new(RefCell::new(Vec::new()));
        left.borrow_mut().push(Value::List(left.clone()));
        let right = Rc::new(RefCell::new(Vec::new()));
        right.borrow_mut().push(Value::List(right.clone()));
        assert!(values_equal(&Value::List(left), &Value::List(right)));

        let a = Rc::new(RefCell::new(HashMap::new()));
        let b = Rc::new(RefCell::new(HashMap::new()));
        a.borrow_mut()
            .insert(OrdKey::Str("x".into()), Value::Int(1));
        b.borrow_mut()
            .insert(OrdKey::Str("x".into()), Value::Int(1));
        assert!(values_equal(&Value::Dict(a), &Value::Dict(b)));
    }
}

#[cfg(test)]
mod interpolation_expression_regression_tests {
    use super::{Interpreter, Value};

    fn execute(source: &str) -> Value {
        let module = azro_parser::parse(source).unwrap();
        let mut interpreter = Interpreter::new();
        interpreter.exec_module(&module).unwrap();
        interpreter.globals.get("result").unwrap()
    }

    #[test]
    fn interpolation_recognizes_operators_not_in_the_old_heuristic() {
        assert!(
            matches!(execute("value = 7\nresult = $\"${value % 4}\""), Value::Str(value) if value == "3")
        );
        assert!(matches!(execute("result = $\"${3 == 3}\""), Value::Str(value) if value == "true"));
    }

    #[test]
    fn interpolation_supports_nested_braced_expressions() {
        let source = "data = {\"x\": 9}\nresult = $\"${data[\"x\"]}\"";
        assert!(matches!(execute(source), Value::Str(value) if value == "9"));
    }
}

#[cfg(test)]
mod input_line_regression_tests {
    use super::{RuntimeError, read_input_line_from};
    use std::io::Cursor;

    #[test]
    fn accepts_empty_lines_and_exact_byte_limit_with_crlf() {
        let mut empty = Cursor::new(b"\n".to_vec());
        assert_eq!(read_input_line_from(&mut empty, 0).unwrap(), "");

        let mut exact = Cursor::new(b"12345\r\n".to_vec());
        assert_eq!(read_input_line_from(&mut exact, 5).unwrap(), "12345");
    }

    #[test]
    fn oversized_lines_are_rejected_and_fully_drained() {
        let mut reader = Cursor::new(b"123456789\nnext\n".to_vec());
        assert!(matches!(
            read_input_line_from(&mut reader, 5),
            Err(RuntimeError::SizeLimitExceeded { limit: 5 })
        ));
        assert_eq!(read_input_line_from(&mut reader, 5).unwrap(), "next");
    }

    #[test]
    fn oversized_line_ending_at_eof_is_rejected() {
        let mut reader = Cursor::new(b"123456789".to_vec());
        assert!(matches!(
            read_input_line_from(&mut reader, 5),
            Err(RuntimeError::SizeLimitExceeded { limit: 5 })
        ));
        assert!(matches!(
            read_input_line_from(&mut reader, 5),
            Err(RuntimeError::OperationFailed { .. })
        ));
    }

    #[test]
    fn invalid_utf8_consumes_only_its_line() {
        let mut reader = Cursor::new(vec![0xff, b'\n', b'o', b'k', b'\n']);
        assert!(matches!(
            read_input_line_from(&mut reader, 8),
            Err(RuntimeError::OperationFailed { .. })
        ));
        assert_eq!(read_input_line_from(&mut reader, 8).unwrap(), "ok");
    }

    #[test]
    fn eof_is_distinct_from_an_empty_line() {
        let mut reader = Cursor::new(Vec::<u8>::new());
        assert!(matches!(
            read_input_line_from(&mut reader, 8),
            Err(RuntimeError::OperationFailed { msg }) if msg.contains("EOF")
        ));
    }
}

#[cfg(test)]
mod call_scope_retention_regression_tests {
    use super::{Interpreter, RuntimeError, Value, live_frame_environments, native_function};
    use std::cell::Cell;
    use std::rc::Rc;

    fn run(source: &str) -> Result<Interpreter, RuntimeError> {
        let module = azro_parser::parse(source).map_err(|error| RuntimeError::TypeError {
            msg: error.to_string(),
        })?;
        let mut interpreter = Interpreter::new();
        interpreter.exec_module(&module)?;
        Ok(interpreter)
    }

    fn global(interpreter: &Interpreter, name: &str) -> Value {
        interpreter.globals.get(name).unwrap_or(Value::None)
    }

    fn int_global(interpreter: &Interpreter, name: &str) -> i64 {
        match global(interpreter, name) {
            Value::Int(value) => value,
            other => panic!("{name} should be an int, got {other}"),
        }
    }

    /// Every call defines a nested function in its own scope and returns a
    /// value that captures nothing (RT-20261218-003).
    const NESTED_FUNCTION: &str = "
fn work(n):
    let buf = [n, n + 1, n + 2]
    fn helper(x):
        return x + 1
    return helper(n)
";

    /// The lambda form of the same defect: the lambda is defined by `let` in
    /// the call scope that it captures.
    const NESTED_LAMBDA: &str = "
fn work(n):
    let buf = [n, n + 1, n + 2]
    let helper = x => x + 1
    return helper(n)
";

    /// Defines `probe`, which records the largest number of live call-frame
    /// environments seen while `source` runs, and runs `source`.
    fn run_with_probe(source: &str) -> (Interpreter, usize) {
        let peak = Rc::new(Cell::new(0usize));
        let recorder = peak.clone();
        let module = azro_parser::parse(source).unwrap();
        let mut interpreter = Interpreter::new();
        interpreter.globals.define(
            "probe",
            native_function("probe", move |_, _| {
                let live = live_frame_environments();
                if live > recorder.get() {
                    recorder.set(live);
                }
                Ok(Value::None)
            }),
        );
        interpreter.exec_module(&module).unwrap();
        (interpreter, peak.get())
    }

    /// Runs `function` `calls` times and returns the peak number of live
    /// call-frame environments together with the sum of all results.
    fn peak_live_environments(function: &str, calls: usize) -> (usize, i64) {
        let source = format!(
            "{function}\ntotal = 0\nfor i in range({calls}):\n    total = total + work(i)\n    probe()\n"
        );
        let (interpreter, peak) = run_with_probe(&source);
        (peak, int_global(&interpreter, "total"))
    }

    fn expected_total(calls: usize) -> i64 {
        (1..=calls as i64).sum()
    }

    #[test]
    fn nested_function_definitions_do_not_retain_the_call_scope() {
        for calls in [1_000usize, 60_000] {
            let (peak, total) = peak_live_environments(NESTED_FUNCTION, calls);
            assert_eq!(total, expected_total(calls));
            assert!(
                peak <= 4,
                "{calls} calls with a nested function: {peak} call scopes were alive at once"
            );
            assert_eq!(
                live_frame_environments(),
                0,
                "{calls} calls with a nested function left live call scopes"
            );
        }
    }

    #[test]
    fn nested_lambdas_do_not_retain_the_call_scope() {
        let (peak, total) = peak_live_environments(NESTED_LAMBDA, 20_000);
        assert_eq!(total, expected_total(20_000));
        assert!(peak <= 4, "{peak} call scopes were alive at once");
        assert_eq!(live_frame_environments(), 0);
    }

    /// A nested function that recurses and one that is handed to another
    /// function are referenced from outside their frame while the call runs;
    /// afterwards the frame must still be released.
    #[test]
    fn nested_functions_used_inside_their_call_do_not_retain_the_call_scope() {
        let source = "
fn apply(f, x):
    return f(x)

fn work(n):
    fn rec(k):
        if k <= 0:
            return 0
        return k + rec(k - 1)
    fn helper(x):
        return x + 1
    return rec(n % 7) + apply(helper, n)
";
        let calls = 5_000;
        let expected: i64 = (0..calls as i64)
            .map(|n| {
                let k = n % 7;
                k * (k + 1) / 2 + n + 1
            })
            .sum();
        let (peak, total) = peak_live_environments(source, calls);
        assert_eq!(total, expected);
        assert!(peak <= 4, "{peak} call scopes were alive at once");
        assert_eq!(live_frame_environments(), 0);
    }

    /// A nested function escapes into a local of another call.  The frame it
    /// was defined in stays alive for as long as that local, and no longer.
    const ESCAPING_NESTED_FUNCTION: &str = "
fn make(n):
    fn inner():
        return n
    return inner

fn work(n):
    let f = make(n)
    return f()
";

    #[test]
    fn closure_from_a_nested_call_stored_in_a_local_does_not_retain_the_scope() {
        let (peak, total) = peak_live_environments(ESCAPING_NESTED_FUNCTION, 20_000);
        assert_eq!(total, (0..20_000i64).sum::<i64>());
        assert!(peak <= 4, "{peak} call scopes were alive at once");
        assert_eq!(live_frame_environments(), 0);
    }

    /// The escapee reads the helper defined in the same call, so its call
    /// scope must stay alive for exactly as long as the escapee itself.
    const ESCAPING_CLOSURE: &str = "
fn make(n):
    fn helper(x):
        return x + n
    return x => helper(x)
";

    #[test]
    fn escaping_closures_keep_their_scope_until_they_are_dropped() {
        let calls = 5_000;
        let kept = format!(
            "{ESCAPING_CLOSURE}\nkept = []\nfor i in range({calls}):\n    kept.append(make(i))\n\
             result = kept[0](10) + kept[{calls} - 1](10)\n"
        );
        let dropped = format!("{ESCAPING_CLOSURE}\nfor i in range({calls}):\n    make(i)\n");
        run(&dropped).unwrap();
        assert_eq!(
            live_frame_environments(),
            0,
            "dropped escaping closures must not keep their call scopes alive"
        );

        let mut interpreter = run(&kept).unwrap();
        assert_eq!(int_global(&interpreter, "result"), calls as i64 + 19);
        assert_eq!(
            live_frame_environments(),
            calls,
            "one call scope per live escaping closure is expected"
        );

        // Dropping the closures must release their scopes as well.
        let module = azro_parser::parse("kept = []").unwrap();
        interpreter.exec_module(&module).unwrap();
        assert_eq!(
            live_frame_environments(),
            0,
            "dropping the stored closures must release their call scopes"
        );
    }

    #[test]
    fn closures_from_one_call_that_read_an_outer_variable_survive_their_sibling() {
        // `second` outlives `outer`'s call scope and still reads `x` from it
        // after the sibling `first` and the tuple that held both are gone.
        let source = "
fn outer():
    let x = 7
    fn middle():
        fn first():
            return x + 1
        fn second():
            return x + 2
        return [first, second]
    let [first, second] = middle()
    keep.append(second)
    return first()

keep = []
result = outer() + keep[0]() + keep[0]()
";
        let mut interpreter = run(source).unwrap();
        assert_eq!(int_global(&interpreter, "result"), 26);

        let module = azro_parser::parse("keep = []").unwrap();
        interpreter.exec_module(&module).unwrap();
        assert_eq!(live_frame_environments(), 0);
    }

    /// `shared` is stored in the frame where it was defined and in the frame
    /// of the caller.  The caller's frame must not be emptied while either
    /// copy is still reachable.
    #[test]
    fn a_function_stored_in_two_frames_keeps_both_usable() {
        let source = "
fn outer():
    let a = 10
    fn factory():
        fn shared():
            return a
        fn call_shared():
            return shared()
        return [shared, call_shared]
    let [shared, call_shared] = factory()
    keep.append(call_shared)
    return shared()

keep = []
result = outer()
";
        let mut interpreter = run(source).unwrap();
        assert_eq!(int_global(&interpreter, "result"), 10);
        // `call_shared` is still stored, so the frame of `factory` and the
        // frame of `outer` that `shared` reads from must both be intact.
        assert_eq!(live_frame_environments(), 2);
        let module = azro_parser::parse("result = keep[0]()").unwrap();
        interpreter.exec_module(&module).unwrap();
        assert_eq!(int_global(&interpreter, "result"), 10);

        let module = azro_parser::parse("keep = []").unwrap();
        interpreter.exec_module(&module).unwrap();
        assert_eq!(live_frame_environments(), 0);
    }

    /// Only every other closure is kept.  The frames of the dropped closures
    /// must be released even though they queue up behind frames that stay in
    /// use, so memory follows the number of kept closures and not the number
    /// of calls.
    #[test]
    fn dropped_frames_are_released_behind_frames_that_stay_in_use() {
        let calls = 20_000;
        let kept = calls / 2;
        let source = format!(
            "{ESCAPING_CLOSURE}\nkept = []\nfor i in range({calls}):\n    \
             if i % 2 == 0:\n        kept.append(make(i))\n    else:\n        make(i)\n    \
             probe()\nresult = kept[0](10) + kept[{kept} - 1](10)\n"
        );
        let (mut interpreter, peak) = run_with_probe(&source);
        assert_eq!(
            int_global(&interpreter, "result"),
            20 + 2 * (kept as i64 - 1)
        );
        assert_eq!(
            live_frame_environments(),
            kept,
            "one call scope per kept closure is expected"
        );
        // Sixteen queued frames are checked per call, so a few dropped frames
        // wait behind the frames in use; their number grows with the number of
        // kept closures, not with the number of calls.
        assert!(
            peak <= kept + kept / 16 + 16,
            "{calls} calls, {kept} closures kept: {peak} call scopes were alive at once"
        );

        let module = azro_parser::parse("kept = []").unwrap();
        interpreter.exec_module(&module).unwrap();
        assert_eq!(live_frame_environments(), 0);
    }

    #[test]
    fn escaping_closures_keep_capture_semantics() {
        let source = "
fn make_adder(n):
    fn helper(x):
        return x + n
    fn add(x):
        return helper(x)
    return add

fn counter():
    let count = 0
    fn bump():
        count += 1
        return count
    return bump

let a = make_adder(10)
let b = make_adder(100)
let c = counter()
work(1)
b = 0
work(1)
result = [a(1), a(2), c(), c(), c()]
";
        let module = azro_parser::parse(&format!("{NESTED_FUNCTION}{source}")).unwrap();
        let mut interpreter = Interpreter::new();
        interpreter.exec_module(&module).unwrap();
        let Value::List(result) = global(&interpreter, "result") else {
            panic!("result should be a list");
        };
        let result: Vec<i64> = result
            .borrow()
            .iter()
            .map(|value| match value {
                Value::Int(number) => *number,
                other => panic!("unexpected element {other}"),
            })
            .collect();
        assert_eq!(result, [11, 12, 1, 2, 3]);
    }
}
