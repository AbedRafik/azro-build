// azro-std — standard library for the azro language.
//
// Every public function returns plain `HashMap<String, Value>` tables that
// the interpreter's `import` machinery knows how to install. Native
// functions are exposed as `Value::NativeFunction { name, func }`.
//
// Modules provided:
//   math    — arithmetic helpers + constants (pi, e)
//   string  — string manipulation
//   list    — list manipulation
//   dict    — dict helpers
//   io      — file I/O (runtime-aware)
//   time    — wall clock + sleep
//   random  — pseudo-random numbers
//   json    — JSON dumps / loads
//   os      — environment / paths / filesystem (runtime-aware)
//   api     — minimal HTTP client (get/post/put/delete)
//   keyboard — keyboard helpers (read_line works; key presses are stubbed)
//   mouse   — mouse helpers (all stubbed — see docs in functions)

use std::cell::{Cell, RefCell};
use std::collections::{HashMap, HashSet};
use std::io::{IsTerminal, Read, Write};
use std::net::TcpStream;
use std::path::Path;
use std::rc::Rc;
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::mpsc::{self, RecvTimeoutError};
use std::time::{Duration, Instant, SystemTime, UNIX_EPOCH};

use azro_diagnostics::RuntimeError;
use azro_interpreter::{
    CallFn, NativeFn, OrdKey, Value, current_runtime_limits, is_callable, truthy, type_name,
};

type AzResult<T> = Result<T, RuntimeError>;

fn native(
    name: &str,
    f: impl Fn(Vec<Value>, Vec<(String, Value)>) -> AzResult<Value> + 'static,
) -> Value {
    Value::NativeFunction {
        name: name.to_string(),
        func: Rc::new(f) as NativeFn,
    }
}

/// A native that calls function values of the program: the interpreter hands it
/// its call function, so the calls go through the call path of the interpreter.
fn callback_native(
    name: &str,
    f: impl Fn(Vec<Value>, Vec<(String, Value)>, CallFn<'_>) -> AzResult<Value> + 'static,
) -> Value {
    Value::CallbackNative {
        name: name.to_string(),
        func: Rc::new(f),
    }
}

fn as_int(v: &Value) -> AzResult<i64> {
    match v {
        Value::Int(i) => Ok(*i),
        Value::Bool(b) => Ok(if *b { 1 } else { 0 }),
        _ => Err(RuntimeError::TypeError {
            msg: format!("expected int, got {}", azro_interpreter_value_type(v)),
        }),
    }
}

fn as_f64(v: &Value) -> AzResult<f64> {
    match v {
        Value::Int(i) => Ok(*i as f64),
        Value::Float(f) => Ok(*f),
        Value::Bool(b) => Ok(if *b { 1.0 } else { 0.0 }),
        _ => Err(RuntimeError::TypeError {
            msg: format!("expected number, got {}", azro_interpreter_value_type(v)),
        }),
    }
}

fn finite_float_to_i64(value: f64, operation: &str) -> AzResult<i64> {
    const I64_MIN_INCLUSIVE: f64 = -9_223_372_036_854_775_808.0;
    const I64_MAX_EXCLUSIVE: f64 = 9_223_372_036_854_775_808.0;
    if !value.is_finite() || value < I64_MIN_INCLUSIVE || value >= I64_MAX_EXCLUSIVE {
        return Err(RuntimeError::ArithmeticError {
            msg: format!("{} result is outside the i64 range", operation),
        });
    }
    Ok(value as i64)
}

fn try_borrow_list<'a>(
    list: &'a Rc<RefCell<Vec<Value>>>,
    operation: &str,
) -> AzResult<std::cell::RefMut<'a, Vec<Value>>> {
    list.try_borrow_mut().map_err(|_| RuntimeError::TypeError {
        msg: format!("{} cannot mutate a borrowed list", operation),
    })
}

fn try_borrow_list_ref<'a>(
    list: &'a Rc<RefCell<Vec<Value>>>,
    operation: &str,
) -> AzResult<std::cell::Ref<'a, Vec<Value>>> {
    list.try_borrow().map_err(|_| RuntimeError::TypeError {
        msg: format!("{} cannot read a mutably borrowed list", operation),
    })
}

fn discard_current_line<R: std::io::BufRead>(reader: &mut R) -> std::io::Result<()> {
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
fn read_line_bounded() -> AzResult<String> {
    let limit = current_runtime_limits().max_string_length;
    let stdin = std::io::stdin();
    let mut input = stdin.lock();
    let mut bytes = Vec::new();
    {
        let mut bounded = std::io::Read::take(&mut input, limit.saturating_add(1) as u64);
        std::io::BufRead::read_until(&mut bounded, b'\n', &mut bytes).map_err(|error| {
            RuntimeError::OperationFailed {
                msg: format!("input: read failed: {}", error),
            }
        })?;
    }
    if bytes.len() > limit {
        if !bytes.ends_with(b"\n") {
            discard_current_line(&mut input).map_err(|error| RuntimeError::OperationFailed {
                msg: format!("input: failed to discard oversized line: {}", error),
            })?;
        }
        return Err(RuntimeError::SizeLimitExceeded { limit });
    }
    while matches!(bytes.last(), Some(b'\n' | b'\r')) {
        bytes.pop();
    }
    String::from_utf8(bytes).map_err(|error| RuntimeError::OperationFailed {
        msg: format!("input is not valid UTF-8: {}", error),
    })
}

fn read_stdin_char() -> AzResult<String> {
    let stdin = std::io::stdin();
    let mut input = stdin.lock();
    let mut bytes = [0u8; 4];
    input
        .read_exact(&mut bytes[..1])
        .map_err(|error| RuntimeError::OperationFailed {
            msg: format!("keyboard: read failed: {}", error),
        })?;
    let width = match bytes[0] {
        0x00..=0x7F => 1,
        0xC2..=0xDF => 2,
        0xE0..=0xEF => 3,
        0xF0..=0xF4 => 4,
        _ => {
            return Err(RuntimeError::TypeError {
                msg: "keyboard: invalid UTF-8 leading byte".into(),
            });
        }
    };
    if width > 1 {
        input
            .read_exact(&mut bytes[1..width])
            .map_err(|error| RuntimeError::OperationFailed {
                msg: format!("keyboard: incomplete UTF-8 character: {}", error),
            })?;
    }
    let character =
        std::str::from_utf8(&bytes[..width]).map_err(|error| RuntimeError::TypeError {
            msg: format!("keyboard: invalid UTF-8 input: {}", error),
        })?;
    Ok(character.to_string())
}

fn as_str(v: &Value) -> AzResult<String> {
    match v {
        Value::Str(s) => Ok(s.clone()),
        _ => Ok(v.to_string()),
    }
}

fn bounded_case_conversion(source: &str, uppercase: bool) -> AzResult<String> {
    let limit = current_runtime_limits().max_string_length;
    let mut output_bytes = 0usize;
    for character in source.chars() {
        if uppercase {
            for converted in character.to_uppercase() {
                output_bytes = output_bytes
                    .checked_add(converted.len_utf8())
                    .ok_or(RuntimeError::SizeLimitExceeded { limit })?;
            }
        } else {
            for converted in character.to_lowercase() {
                output_bytes = output_bytes
                    .checked_add(converted.len_utf8())
                    .ok_or(RuntimeError::SizeLimitExceeded { limit })?;
            }
        }
    }
    if output_bytes > limit {
        return Err(RuntimeError::SizeLimitExceeded { limit });
    }

    let mut output = String::new();
    output
        .try_reserve_exact(output_bytes)
        .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
    for character in source.chars() {
        if uppercase {
            output.extend(character.to_uppercase());
        } else {
            output.extend(character.to_lowercase());
        }
    }
    Ok(output)
}

fn bounded_repeat(source: &str, count: i64) -> AzResult<String> {
    let limit = current_runtime_limits().max_string_length;
    if source.is_empty() || count <= 0 {
        return Ok(String::new());
    }
    let count = usize::try_from(count).map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
    let output_bytes = source
        .len()
        .checked_mul(count)
        .ok_or(RuntimeError::SizeLimitExceeded { limit })?;
    if output_bytes > limit {
        return Err(RuntimeError::SizeLimitExceeded { limit });
    }
    let mut output = String::new();
    output
        .try_reserve_exact(output_bytes)
        .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
    for _ in 0..count {
        output.push_str(source);
    }
    Ok(output)
}

fn bounded_replace(source: &str, from: &str, to: &str) -> AzResult<String> {
    let limit = current_runtime_limits().max_string_length;
    let replacements = if from.is_empty() {
        source
            .chars()
            .count()
            .checked_add(1)
            .ok_or(RuntimeError::SizeLimitExceeded { limit })?
    } else {
        source.matches(from).count()
    };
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
        .and_then(|value| value.checked_add(inserted_bytes))
        .ok_or(RuntimeError::SizeLimitExceeded { limit })?;
    if output_bytes > limit {
        return Err(RuntimeError::SizeLimitExceeded { limit });
    }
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

fn bounded_join(separator: &str, parts: &[String]) -> AzResult<String> {
    let limit = current_runtime_limits().max_string_length;
    let separators = parts.len().saturating_sub(1);
    let separator_bytes = separator
        .len()
        .checked_mul(separators)
        .ok_or(RuntimeError::SizeLimitExceeded { limit })?;
    let mut byte_len = separator_bytes;
    for part in parts {
        byte_len = byte_len
            .checked_add(part.len())
            .ok_or(RuntimeError::SizeLimitExceeded { limit })?;
    }
    if byte_len > limit {
        return Err(RuntimeError::SizeLimitExceeded { limit });
    }
    let mut output = String::new();
    output
        .try_reserve_exact(byte_len)
        .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
    for (index, part) in parts.iter().enumerate() {
        if index > 0 {
            output.push_str(separator);
        }
        output.push_str(part);
    }
    Ok(output)
}

fn bounded_split_parts<I>(parts: I, limit: usize) -> AzResult<Vec<Value>>
where
    I: IntoIterator<Item = String>,
{
    let mut output = Vec::new();
    for part in parts {
        if output.len() >= limit {
            return Err(RuntimeError::SizeLimitExceeded { limit });
        }
        output
            .try_reserve(1)
            .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
        output.push(Value::Str(part));
    }
    Ok(output)
}

fn iter_to_vec(v: &Value) -> AzResult<Vec<Value>> {
    let limit = current_runtime_limits().max_collection_size;
    match v {
        Value::List(rc) => {
            let values = rc.try_borrow().map_err(|_| RuntimeError::TypeError {
                msg: "cannot iterate a mutably borrowed list".into(),
            })?;
            if values.len() > limit {
                return Err(RuntimeError::SizeLimitExceeded { limit });
            }
            let mut output = Vec::new();
            output
                .try_reserve_exact(values.len())
                .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
            output.extend(values.iter().cloned());
            Ok(output)
        }
        Value::Tuple(values) => {
            if values.len() > limit {
                return Err(RuntimeError::SizeLimitExceeded { limit });
            }
            let mut output = Vec::new();
            output
                .try_reserve_exact(values.len())
                .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
            output.extend(values.iter().cloned());
            Ok(output)
        }
        Value::Dict(rc) => {
            let values = rc.try_borrow().map_err(|_| RuntimeError::TypeError {
                msg: "cannot iterate a mutably borrowed dictionary".into(),
            })?;
            if values.len() > limit {
                return Err(RuntimeError::SizeLimitExceeded { limit });
            }
            let mut output = Vec::new();
            output
                .try_reserve_exact(values.len())
                .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
            output.extend(values.keys().map(|key| key.to_value()));
            Ok(output)
        }
        Value::Str(value) => {
            let count = value.chars().count();
            if count > limit {
                return Err(RuntimeError::SizeLimitExceeded { limit });
            }
            let mut output = Vec::new();
            output
                .try_reserve_exact(count)
                .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
            output.extend(
                value
                    .chars()
                    .map(|character| Value::Str(character.to_string())),
            );
            Ok(output)
        }
        _ => Err(RuntimeError::TypeError {
            msg: format!("{} is not iterable", azro_interpreter_value_type(v)),
        }),
    }
}

// `azro_interpreter::type_name` is public, but we re-export it here under a
// shorter alias to keep the call sites readable.
fn azro_interpreter_value_type(v: &Value) -> String {
    azro_interpreter::type_name(v)
}

// =========================================================================
// Public API
// =========================================================================

/// Look up a stdlib module by name and return its member table, or `None`
/// if the name is not a known stdlib module.
pub fn load_module(name: &str) -> Option<HashMap<String, Value>> {
    let module = match name {
        "math" => math_module(),
        "string" => string_module(),
        "list" => list_module(),
        "dict" => dict_module(),
        "io" => io_module(),
        "time" => time_module(),
        "random" => random_module(),
        "json" => json_module(),
        "os" => os_module(),
        "api" => api_module(),
        "keyboard" => keyboard_module(),
        "mouse" => mouse_module(),
        "crypto" => crypto_module(),
        "fs" => fs_module(),
        "regex" => regex_module(),
        "terminal" => terminal_module(),
        "process" => process_module(),
        "env" => env_module(),
        "set" => set_module(),
        "base64" => base64_module(),
        "uuid" => uuid_module(),
        _ => return None,
    };
    Some(module)
}

/// Register every stdlib module with the interpreter's thread-local
/// MODULE_REGISTRY so that `import <name>` works out of the box.
pub fn register_all() {
    let names = [
        "math", "string", "list", "dict", "io", "time", "random", "json", "os", "api", "keyboard",
        "mouse", "crypto", "fs", "regex", "terminal", "process", "env", "set", "base64", "uuid",
    ];
    for n in names {
        if let Some(m) = load_module(n) {
            azro_interpreter::register_module(n, m);
        }
    }
}

// =========================================================================
// math
// =========================================================================
fn math_module() -> HashMap<String, Value> {
    let mut m = HashMap::new();
    m.insert(
        "pi".into(),
        native("pi", |_a, _k| Ok(Value::Float(std::f64::consts::PI))),
    );
    m.insert(
        "e".into(),
        native("e", |_a, _k| Ok(Value::Float(std::f64::consts::E))),
    );
    m.insert(
        "tau".into(),
        native("tau", |_a, _k| Ok(Value::Float(std::f64::consts::TAU))),
    );
    m.insert(
        "inf".into(),
        native("inf", |_a, _k| Ok(Value::Float(f64::INFINITY))),
    );

    m.insert(
        "sqrt".into(),
        native("math.sqrt", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            let x = as_f64(&args[0])?;
            if x < 0.0 {
                return Err(RuntimeError::ArithmeticError {
                    msg: "math domain error (sqrt of negative)".into(),
                });
            }
            Ok(Value::Float(x.sqrt()))
        }),
    );
    m.insert(
        "pow".into(),
        native("math.pow", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            Ok(Value::Float(as_f64(&args[0])?.powf(as_f64(&args[1])?)))
        }),
    );
    m.insert(
        "abs".into(),
        native("math.abs", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            Ok(Value::Float(as_f64(&args[0])?.abs()))
        }),
    );
    m.insert("sin".into(), unary_float("math.sin", f64::sin));
    m.insert("cos".into(), unary_float("math.cos", f64::cos));
    m.insert("tan".into(), unary_float("math.tan", f64::tan));
    m.insert("asin".into(), unary_float("math.asin", f64::asin));
    m.insert("acos".into(), unary_float("math.acos", f64::acos));
    m.insert("atan".into(), unary_float("math.atan", f64::atan));
    m.insert(
        "log".into(),
        native("math.log", |args, _| {
            if args.is_empty() || args.len() > 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            let x = as_f64(&args[0])?;
            if x <= 0.0 || !x.is_finite() {
                return Err(RuntimeError::ArithmeticError {
                    msg: "math.log requires a finite positive value".into(),
                });
            }
            let result = if args.len() == 2 {
                let base = as_f64(&args[1])?;
                if base <= 0.0 || base == 1.0 || !base.is_finite() {
                    return Err(RuntimeError::ArithmeticError {
                        msg: "math.log base must be finite, positive, and not equal to 1".into(),
                    });
                }
                x.log(base)
            } else {
                x.ln()
            };
            Ok(Value::Float(result))
        }),
    );
    m.insert("log2".into(), unary_float("math.log2", f64::log2));
    m.insert("log10".into(), unary_float("math.log10", f64::log10));
    m.insert("exp".into(), unary_float("math.exp", f64::exp));
    m.insert(
        "floor".into(),
        native("math.floor", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            finite_float_to_i64(as_f64(&args[0])?.floor(), "math.floor").map(Value::Int)
        }),
    );
    m.insert(
        "ceil".into(),
        native("math.ceil", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            finite_float_to_i64(as_f64(&args[0])?.ceil(), "math.ceil").map(Value::Int)
        }),
    );
    m.insert(
        "round".into(),
        native("math.round", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            finite_float_to_i64(as_f64(&args[0])?.round(), "math.round").map(Value::Int)
        }),
    );
    m.insert(
        "gcd".into(),
        native("math.gcd", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            let a = as_int(&args[0])?.unsigned_abs();
            let b = as_int(&args[1])?.unsigned_abs();
            let result = gcd(a, b);
            let result = i64::try_from(result).map_err(|_| RuntimeError::ArithmeticError {
                msg: "gcd result is outside the i64 range".into(),
            })?;
            Ok(Value::Int(result))
        }),
    );
    m.insert(
        "lcm".into(),
        native("math.lcm", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            let a = as_int(&args[0])?.unsigned_abs();
            let b = as_int(&args[1])?.unsigned_abs();
            if a == 0 || b == 0 {
                return Ok(Value::Int(0));
            }
            let g = gcd(a, b);
            let quotient = a / g;
            let product = quotient
                .checked_mul(b)
                .ok_or_else(|| RuntimeError::ArithmeticError {
                    msg: "lcm overflow".into(),
                })?;
            let product = i64::try_from(product).map_err(|_| RuntimeError::ArithmeticError {
                msg: "lcm result is outside the i64 range".into(),
            })?;
            Ok(Value::Int(product))
        }),
    );
    m
}

fn unary_float(name: &str, f: fn(f64) -> f64) -> Value {
    native(name, move |args, _| {
        if args.len() != 1 {
            return Err(RuntimeError::WrongArgCount {
                expected: 1,
                got: args.len(),
            });
        }
        Ok(Value::Float(f(as_f64(&args[0])?)))
    })
}

fn gcd(a: u64, b: u64) -> u64 {
    if b == 0 { a } else { gcd(b, a % b) }
}

// =========================================================================
// string
// =========================================================================
fn string_module() -> HashMap<String, Value> {
    let mut m = HashMap::new();
    m.insert(
        "upper".into(),
        native("string.upper", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            Ok(Value::Str(bounded_case_conversion(
                &as_str(&args[0])?,
                true,
            )?))
        }),
    );
    m.insert(
        "lower".into(),
        native("string.lower", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            Ok(Value::Str(bounded_case_conversion(
                &as_str(&args[0])?,
                false,
            )?))
        }),
    );
    m.insert(
        "strip".into(),
        native("string.strip", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            Ok(Value::Str(as_str(&args[0])?.trim().to_string()))
        }),
    );
    m.insert(
        "split".into(),
        native("string.split", |args, _| {
            if args.is_empty() || args.len() > 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            let s = as_str(&args[0])?;
            let limit = current_runtime_limits().max_collection_size;
            let values = if args.len() == 1 || matches!(&args[1], Value::None) {
                bounded_split_parts(s.split_whitespace().map(str::to_string), limit)?
            } else {
                let separator = as_str(&args[1])?;
                if separator.is_empty() {
                    bounded_split_parts(s.chars().map(|character| character.to_string()), limit)?
                } else {
                    bounded_split_parts(s.split(separator.as_str()).map(str::to_string), limit)?
                }
            };
            Ok(Value::List(Rc::new(RefCell::new(values))))
        }),
    );
    m.insert(
        "join".into(),
        native("string.join", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            let sep = as_str(&args[0])?;
            let items = iter_to_vec(&args[1])?;
            let parts: Vec<String> = items.iter().map(as_str).collect::<Result<_, _>>()?;
            Ok(Value::Str(bounded_join(&sep, &parts)?))
        }),
    );
    m.insert(
        "replace".into(),
        native("string.replace", |args, _| {
            if args.len() != 3 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 3,
                    got: args.len(),
                });
            }
            let s = as_str(&args[0])?;
            let from = as_str(&args[1])?;
            let to = as_str(&args[2])?;
            Ok(Value::Str(bounded_replace(&s, &from, &to)?))
        }),
    );
    m.insert(
        "contains".into(),
        native("string.contains", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            Ok(Value::Bool(
                as_str(&args[0])?.contains(as_str(&args[1])?.as_str()),
            ))
        }),
    );
    m.insert(
        "starts_with".into(),
        native("string.starts_with", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            Ok(Value::Bool(
                as_str(&args[0])?.starts_with(as_str(&args[1])?.as_str()),
            ))
        }),
    );
    m.insert(
        "ends_with".into(),
        native("string.ends_with", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            Ok(Value::Bool(
                as_str(&args[0])?.ends_with(as_str(&args[1])?.as_str()),
            ))
        }),
    );
    m.insert(
        "find".into(),
        native("string.find", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            let source = as_str(&args[0])?;
            let needle = as_str(&args[1])?;
            let position = source
                .find(needle.as_str())
                .map(|byte_index| source[..byte_index].chars().count() as i64)
                .unwrap_or(-1);
            Ok(Value::Int(position))
        }),
    );
    m.insert(
        "count".into(),
        native("string.count", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            Ok(Value::Int(
                as_str(&args[0])?
                    .matches(as_str(&args[1])?.as_str())
                    .count() as i64,
            ))
        }),
    );
    m.insert(
        "repeat".into(),
        native("string.repeat", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            let s = as_str(&args[0])?;
            let n = as_int(&args[1])?;
            Ok(Value::Str(bounded_repeat(&s, n)?))
        }),
    );
    m.insert(
        "reverse".into(),
        native("string.reverse", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            Ok(Value::Str(
                as_str(&args[0])?.chars().rev().collect::<String>(),
            ))
        }),
    );
    m
}

// =========================================================================
// list
// =========================================================================
/// The checks that `list.map` and `list.filter` share, in this order: two
/// arguments, a list as the first, a callable as the second. The callable is
/// checked before any element is read, so an empty list does not hide it.
fn transform_arguments(args: &[Value]) -> AzResult<(Rc<RefCell<Vec<Value>>>, Value)> {
    if args.len() != 2 {
        return Err(RuntimeError::WrongArgCount {
            expected: 2,
            got: args.len(),
        });
    }
    let Value::List(list) = &args[0] else {
        return Err(RuntimeError::TypeError {
            msg: "first argument must be a list".into(),
        });
    };
    if !is_callable(&args[1]) {
        return Err(RuntimeError::NotCallable {
            name: type_name(&args[1]),
        });
    }
    Ok((list.clone(), args[1].clone()))
}

/// The elements of `list`, read once before the first call: a change the
/// function makes to the list shows in the list afterwards, never in the
/// elements the native works on.
fn snapshot(operation: &str, list: &Rc<RefCell<Vec<Value>>>) -> AzResult<Vec<Value>> {
    let values = try_borrow_list_ref(list, operation)?;
    let mut elements = Vec::new();
    reserve_collection(&mut elements, values.len())?;
    elements.extend(values.iter().cloned());
    Ok(elements)
}

/// Reserves room for `len` more elements or reports the collection limit.
fn reserve_collection(values: &mut Vec<Value>, len: usize) -> AzResult<()> {
    values
        .try_reserve_exact(len)
        .map_err(|_| RuntimeError::SizeLimitExceeded {
            limit: current_runtime_limits().max_collection_size,
        })
}

fn list_module() -> HashMap<String, Value> {
    let mut m = HashMap::new();
    m.insert(
        "append".into(),
        native("list.append", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            if let Value::List(rc) = &args[0] {
                let limits = current_runtime_limits();
                let mut lst = try_borrow_list(rc, "list.append")?;
                if lst.len() >= limits.max_collection_size {
                    return Err(RuntimeError::SizeLimitExceeded {
                        limit: limits.max_collection_size,
                    });
                }
                lst.try_reserve(1)
                    .map_err(|_| RuntimeError::SizeLimitExceeded {
                        limit: limits.max_collection_size,
                    })?;
                lst.push(args[1].clone());
                return Ok(Value::None);
            }
            Err(RuntimeError::TypeError {
                msg: "first argument must be a list".into(),
            })
        }),
    );
    m.insert(
        "pop".into(),
        native("list.pop", |args, _| {
            if args.is_empty() {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: 0,
                });
            }
            if let Value::List(rc) = &args[0] {
                let mut lst = try_borrow_list(rc, "list.pop")?;
                let len = lst.len();
                return lst
                    .pop()
                    .ok_or(RuntimeError::IndexOutOfRange { index: 0, len });
            }
            Err(RuntimeError::TypeError {
                msg: "first argument must be a list".into(),
            })
        }),
    );
    m.insert(
        "extend".into(),
        native("list.extend", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            if let Value::List(rc) = &args[0] {
                let extra = iter_to_vec(&args[1])?;
                let limits = current_runtime_limits();
                let mut lst = try_borrow_list(rc, "list.extend")?;
                let new_len =
                    lst.len()
                        .checked_add(extra.len())
                        .ok_or(RuntimeError::SizeLimitExceeded {
                            limit: limits.max_collection_size,
                        })?;
                if new_len > limits.max_collection_size {
                    return Err(RuntimeError::SizeLimitExceeded {
                        limit: limits.max_collection_size,
                    });
                }
                lst.try_reserve(extra.len())
                    .map_err(|_| RuntimeError::SizeLimitExceeded {
                        limit: limits.max_collection_size,
                    })?;
                lst.extend(extra);
                return Ok(Value::None);
            }
            Err(RuntimeError::TypeError {
                msg: "first argument must be a list".into(),
            })
        }),
    );
    m.insert(
        "insert".into(),
        native("list.insert", |args, _| {
            if args.len() != 3 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 3,
                    got: args.len(),
                });
            }
            if let Value::List(rc) = &args[0] {
                let i = as_int(&args[1])?;
                let limits = current_runtime_limits();
                let mut lst = try_borrow_list(rc, "list.insert")?;
                if lst.len() >= limits.max_collection_size {
                    return Err(RuntimeError::SizeLimitExceeded {
                        limit: limits.max_collection_size,
                    });
                }
                let len = lst.len() as i64;
                let real = if i < 0 {
                    (i + len).max(0) as usize
                } else {
                    (i as usize).min(lst.len())
                };
                lst.try_reserve(1)
                    .map_err(|_| RuntimeError::SizeLimitExceeded {
                        limit: limits.max_collection_size,
                    })?;
                lst.insert(real, args[2].clone());
                return Ok(Value::None);
            }
            Err(RuntimeError::TypeError {
                msg: "first argument must be a list".into(),
            })
        }),
    );
    m.insert(
        "remove".into(),
        native("list.remove", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            if let Value::List(rc) = &args[0] {
                let mut lst = try_borrow_list(rc, "list.remove")?;
                if let Some(pos) = lst.iter().position(|v| values_equal(v, &args[1])) {
                    lst.remove(pos);
                    Ok(Value::None)
                } else {
                    Err(RuntimeError::KeyNotFound {
                        key: args[1].to_string(),
                    })
                }
            } else {
                Err(RuntimeError::TypeError {
                    msg: "first argument must be a list".into(),
                })
            }
        }),
    );
    m.insert(
        "index".into(),
        native("list.index", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            if let Value::List(rc) = &args[0] {
                let lst = try_borrow_list_ref(rc, "list.index")?;
                if let Some(pos) = lst.iter().position(|v| values_equal(v, &args[1])) {
                    Ok(Value::Int(pos as i64))
                } else {
                    Err(RuntimeError::KeyNotFound {
                        key: args[1].to_string(),
                    })
                }
            } else {
                Err(RuntimeError::TypeError {
                    msg: "first argument must be a list".into(),
                })
            }
        }),
    );
    m.insert(
        "count".into(),
        native("list.count", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            if let Value::List(rc) = &args[0] {
                let lst = try_borrow_list_ref(rc, "list.count")?;
                Ok(Value::Int(
                    lst.iter().filter(|v| values_equal(v, &args[1])).count() as i64,
                ))
            } else {
                Err(RuntimeError::TypeError {
                    msg: "first argument must be a list".into(),
                })
            }
        }),
    );
    m.insert(
        "reverse".into(),
        native("list.reverse", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            if let Value::List(rc) = &args[0] {
                try_borrow_list(rc, "list.reverse")?.reverse();
                Ok(Value::None)
            } else {
                Err(RuntimeError::TypeError {
                    msg: "first argument must be a list".into(),
                })
            }
        }),
    );
    m.insert(
        "sort".into(),
        native("list.sort", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            if let Value::List(rc) = &args[0] {
                let mut values = try_borrow_list(rc, "list.sort")?;
                values.sort_by(azro_interpreter::compare_values);
                Ok(Value::None)
            } else {
                Err(RuntimeError::TypeError {
                    msg: "first argument must be a list".into(),
                })
            }
        }),
    );
    m.insert(
        "copy".into(),
        native("list.copy", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            if let Value::List(rc) = &args[0] {
                let values = try_borrow_list_ref(rc, "list.copy")?;
                let mut copy = Vec::new();
                copy.try_reserve_exact(values.len()).map_err(|_| {
                    RuntimeError::SizeLimitExceeded {
                        limit: current_runtime_limits().max_collection_size,
                    }
                })?;
                copy.extend(values.iter().cloned());
                Ok(Value::List(Rc::new(RefCell::new(copy))))
            } else {
                Err(RuntimeError::TypeError {
                    msg: "first argument must be a list".into(),
                })
            }
        }),
    );
    m.insert(
        "sum".into(),
        native("list.sum", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            if let Value::List(rc) = &args[0] {
                let values = try_borrow_list_ref(rc, "list.sum")?;
                let mut total = Value::Int(0);
                for v in values.iter() {
                    total = match (&total, v) {
                        (Value::Int(a), Value::Int(b)) => {
                            Value::Int(a.checked_add(*b).ok_or(RuntimeError::ArithmeticError {
                                msg: "integer overflow in list.sum".into(),
                            })?)
                        }
                        (Value::Int(a), Value::Float(b)) => Value::Float(*a as f64 + b),
                        (Value::Float(a), Value::Int(b)) => Value::Float(a + *b as f64),
                        (Value::Float(a), Value::Float(b)) => Value::Float(a + b),
                        _ => {
                            return Err(RuntimeError::TypeError {
                                msg: "list elements must be numbers".into(),
                            });
                        }
                    };
                }
                Ok(total)
            } else {
                Err(RuntimeError::TypeError {
                    msg: "first argument must be a list".into(),
                })
            }
        }),
    );
    m.insert(
        "product".into(),
        native("list.product", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            if let Value::List(rc) = &args[0] {
                let values = try_borrow_list_ref(rc, "list.product")?;
                let mut total = Value::Int(1);
                for v in values.iter() {
                    total = match (&total, v) {
                        (Value::Int(a), Value::Int(b)) => {
                            Value::Int(a.checked_mul(*b).ok_or(RuntimeError::ArithmeticError {
                                msg: "integer overflow in list.product".into(),
                            })?)
                        }
                        (Value::Int(a), Value::Float(b)) => Value::Float(*a as f64 * b),
                        (Value::Float(a), Value::Int(b)) => Value::Float(a * *b as f64),
                        (Value::Float(a), Value::Float(b)) => Value::Float(a * b),
                        _ => {
                            return Err(RuntimeError::TypeError {
                                msg: "list elements must be numbers".into(),
                            });
                        }
                    };
                }
                Ok(total)
            } else {
                Err(RuntimeError::TypeError {
                    msg: "first argument must be a list".into(),
                })
            }
        }),
    );
    m.insert(
        "reduce".into(),
        native("list.reduce", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            if let Value::List(rc) = &args[0] {
                // Only NativeFunction closures are supported here (user-defined
                // Function values would require an Interpreter reference).
                if let Value::NativeFunction { func, .. } = &args[1] {
                    let list = iter_to_vec(&Value::List(rc.clone()))?;
                    if list.is_empty() {
                        return Ok(Value::None);
                    }
                    let mut acc = list[0].clone();
                    for v in list.iter().skip(1) {
                        acc = func(vec![acc, v.clone()], vec![])?;
                    }
                    Ok(acc)
                } else {
                    Err(RuntimeError::TypeError {
                        msg: "second argument must be a native function".into(),
                    })
                }
            } else {
                Err(RuntimeError::TypeError {
                    msg: "first argument must be a list".into(),
                })
            }
        }),
    );
    m.insert(
        "map".into(),
        callback_native("list.map", |args, _, call| {
            let (list, function) = transform_arguments(&args)?;
            let elements = snapshot("list.map", &list)?;
            let mut result = Vec::new();
            reserve_collection(&mut result, elements.len())?;
            for element in &elements {
                result.push(call(function.clone(), vec![element.clone()])?);
            }
            Ok(Value::List(Rc::new(RefCell::new(result))))
        }),
    );
    m.insert(
        "filter".into(),
        callback_native("list.filter", |args, _, call| {
            let (list, predicate) = transform_arguments(&args)?;
            let elements = snapshot("list.filter", &list)?;
            let mut result = Vec::new();
            reserve_collection(&mut result, elements.len())?;
            for element in elements {
                if truthy(&call(predicate.clone(), vec![element.clone()])?)? {
                    result.push(element);
                }
            }
            Ok(Value::List(Rc::new(RefCell::new(result))))
        }),
    );
    m
}

fn values_equal(a: &Value, b: &Value) -> bool {
    azro_interpreter::values_equal(a, b)
}

fn dict_module() -> HashMap<String, Value> {
    let mut m = HashMap::new();
    m.insert(
        "keys".into(),
        native("dict.keys", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            if let Value::Dict(rc) = &args[0] {
                let values = rc.try_borrow().map_err(|_| RuntimeError::TypeError {
                    msg: "dict.keys cannot read a mutably borrowed dictionary".into(),
                })?;
                let limit = current_runtime_limits().max_collection_size;
                if values.len() > limit {
                    return Err(RuntimeError::SizeLimitExceeded { limit });
                }
                let mut keys = Vec::new();
                keys.try_reserve_exact(values.len())
                    .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
                keys.extend(values.keys().map(|key| key.to_value()));
                Ok(Value::List(Rc::new(RefCell::new(keys))))
            } else {
                Err(RuntimeError::TypeError {
                    msg: "first argument must be a dict".into(),
                })
            }
        }),
    );
    m.insert(
        "values".into(),
        native("dict.values", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            if let Value::Dict(rc) = &args[0] {
                let values = rc.try_borrow().map_err(|_| RuntimeError::TypeError {
                    msg: "dict.values cannot read a mutably borrowed dictionary".into(),
                })?;
                let limit = current_runtime_limits().max_collection_size;
                if values.len() > limit {
                    return Err(RuntimeError::SizeLimitExceeded { limit });
                }
                let mut output = Vec::new();
                output
                    .try_reserve_exact(values.len())
                    .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
                output.extend(values.values().cloned());
                Ok(Value::List(Rc::new(RefCell::new(output))))
            } else {
                Err(RuntimeError::TypeError {
                    msg: "first argument must be a dict".into(),
                })
            }
        }),
    );
    m.insert(
        "items".into(),
        native("dict.items", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            if let Value::Dict(rc) = &args[0] {
                let values = rc.try_borrow().map_err(|_| RuntimeError::TypeError {
                    msg: "dict.items cannot read a mutably borrowed dictionary".into(),
                })?;
                let limit = current_runtime_limits().max_collection_size;
                if values.len() > limit {
                    return Err(RuntimeError::SizeLimitExceeded { limit });
                }
                let mut items = Vec::new();
                items
                    .try_reserve_exact(values.len())
                    .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
                for (key, value) in values.iter() {
                    let mut pair = Vec::new();
                    pair.try_reserve_exact(2)
                        .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
                    pair.push(key.to_value());
                    pair.push(value.clone());
                    items.push(Value::Tuple(Rc::new(pair)));
                }
                Ok(Value::List(Rc::new(RefCell::new(items))))
            } else {
                Err(RuntimeError::TypeError {
                    msg: "first argument must be a dict".into(),
                })
            }
        }),
    );
    m.insert(
        "get".into(),
        native("dict.get", |args, _| {
            if args.len() < 2 || args.len() > 3 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 3,
                    got: args.len(),
                });
            }
            if let Value::Dict(rc) = &args[0] {
                let key = OrdKey::from_value(&args[1])?;
                let values = rc.try_borrow().map_err(|_| RuntimeError::TypeError {
                    msg: "dict.get cannot read a mutably borrowed dictionary".into(),
                })?;
                if let Some(v) = values.get(&key).cloned() {
                    return Ok(v);
                }
                return Ok(if args.len() == 3 {
                    args[2].clone()
                } else {
                    Value::None
                });
            }
            Err(RuntimeError::TypeError {
                msg: "first argument must be a dict".into(),
            })
        }),
    );
    m.insert(
        "has_key".into(),
        native("dict.has_key", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            if let Value::Dict(rc) = &args[0] {
                let key = OrdKey::from_value(&args[1])?;
                let values = rc.try_borrow().map_err(|_| RuntimeError::TypeError {
                    msg: "dict.has_key cannot read a mutably borrowed dictionary".into(),
                })?;
                Ok(Value::Bool(values.contains_key(&key)))
            } else {
                Err(RuntimeError::TypeError {
                    msg: "first argument must be a dict".into(),
                })
            }
        }),
    );
    m.insert(
        "merge".into(),
        native("dict.merge", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            if let (Value::Dict(a), Value::Dict(b)) = (&args[0], &args[1]) {
                let limits = current_runtime_limits();
                let left = a.try_borrow().map_err(|_| RuntimeError::TypeError {
                    msg: "dict.merge cannot read a mutably borrowed left dictionary".into(),
                })?;
                let right = b.try_borrow().map_err(|_| RuntimeError::TypeError {
                    msg: "dict.merge cannot read a mutably borrowed right dictionary".into(),
                })?;
                if left.len() > limits.max_collection_size
                    || right.len() > limits.max_collection_size
                {
                    return Err(RuntimeError::SizeLimitExceeded {
                        limit: limits.max_collection_size,
                    });
                }
                let maximum =
                    left.len()
                        .checked_add(right.len())
                        .ok_or(RuntimeError::SizeLimitExceeded {
                            limit: limits.max_collection_size,
                        })?;
                if maximum > limits.max_collection_size.saturating_mul(2) {
                    return Err(RuntimeError::SizeLimitExceeded {
                        limit: limits.max_collection_size,
                    });
                }
                let mut merged = HashMap::new();
                merged
                    .try_reserve(maximum.min(limits.max_collection_size))
                    .map_err(|_| RuntimeError::SizeLimitExceeded {
                        limit: limits.max_collection_size,
                    })?;
                merged.extend(left.iter().map(|(key, value)| (key.clone(), value.clone())));
                for (key, value) in right.iter() {
                    if !merged.contains_key(key) && merged.len() >= limits.max_collection_size {
                        return Err(RuntimeError::SizeLimitExceeded {
                            limit: limits.max_collection_size,
                        });
                    }
                    merged.insert(key.clone(), value.clone());
                }
                Ok(Value::Dict(Rc::new(RefCell::new(merged))))
            } else {
                Err(RuntimeError::TypeError {
                    msg: "both arguments must be dicts".into(),
                })
            }
        }),
    );
    m
}

// Replace a private file without following an existing symlink or hard link.
// A same-directory temporary file plus rename replaces the directory entry,
// rather than opening/truncating whatever object the old entry points to.
static PRIVATE_FILE_TEMP_COUNTER: std::sync::atomic::AtomicU64 =
    std::sync::atomic::AtomicU64::new(0);

fn write_private_file_safely(path: &Path, content: &[u8]) -> std::io::Result<()> {
    use std::sync::atomic::Ordering;

    let parent = path
        .parent()
        .filter(|parent| !parent.as_os_str().is_empty())
        .unwrap_or(Path::new("."));
    let file_name = path.file_name().ok_or_else(|| {
        std::io::Error::new(
            std::io::ErrorKind::InvalidInput,
            "private file path has no file name",
        )
    })?;

    let (temp_path, mut file) = loop {
        let id = PRIVATE_FILE_TEMP_COUNTER.fetch_add(1, Ordering::Relaxed);
        let mut temp_name = std::ffi::OsString::from(".");
        temp_name.push(file_name);
        temp_name.push(format!(".azro-private-{}-{}.tmp", std::process::id(), id));
        let candidate = parent.join(temp_name);

        let mut options = std::fs::OpenOptions::new();
        options.write(true).create_new(true);
        #[cfg(unix)]
        {
            use std::os::unix::fs::OpenOptionsExt;
            options.mode(0o600);
        }
        match options.open(&candidate) {
            Ok(file) => break (candidate, file),
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
            Err(error) => return Err(error),
        }
    };

    let write_result = file.write_all(content).and_then(|_| file.sync_all());
    drop(file);
    if let Err(error) = write_result {
        let _ = std::fs::remove_file(&temp_path);
        return Err(error);
    }

    #[cfg(windows)]
    {
        // Windows rename does not replace an existing file. remove_file removes
        // a symlink/reparse entry itself, never the target it points to.
        match std::fs::remove_file(path) {
            Ok(()) => {}
            Err(error) if error.kind() == std::io::ErrorKind::NotFound => {}
            Err(error) => {
                let _ = std::fs::remove_file(&temp_path);
                return Err(error);
            }
        }
    }

    if let Err(error) = std::fs::rename(&temp_path, path) {
        let _ = std::fs::remove_file(&temp_path);
        return Err(error);
    }
    Ok(())
}

// =========================================================================
// io  (runtime-aware file I/O)
// =========================================================================
fn io_module() -> HashMap<String, Value> {
    let mut m = HashMap::new();

    m.insert(
        "read_file".into(),
        native("io.read_file", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            let path = as_str(&args[0])?;
            let limit = current_runtime_limits().max_string_length;
            let file = std::fs::File::open(&path).map_err(|e| RuntimeError::OperationFailed {
                msg: format!("cannot read '{}': {}", path, e),
            })?;
            let mut content = String::new();
            file.take(limit.saturating_add(1) as u64)
                .read_to_string(&mut content)
                .map_err(|e| RuntimeError::OperationFailed {
                    msg: format!("cannot read '{}': {}", path, e),
                })?;
            if content.len() > limit {
                return Err(RuntimeError::SizeLimitExceeded { limit });
            }
            Ok(Value::Str(content))
        }),
    );

    m.insert(
        "write_file".into(),
        native("io.write_file", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            let path = as_str(&args[0])?;
            let content = as_str(&args[1])?;
            let limit = current_runtime_limits().max_string_length;
            if content.len() > limit {
                return Err(RuntimeError::SizeLimitExceeded { limit });
            }
            std::fs::write(&path, content).map_err(|e| RuntimeError::OperationFailed {
                msg: format!("cannot write '{}': {}", path, e),
            })?;
            Ok(Value::None)
        }),
    );

    // Write a credential/config file with owner-only permissions on Unix.
    // On Windows, the file inherits the parent directory's access-control list.
    m.insert(
        "write_private_file".into(),
        native("io.write_private_file", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            let path = as_str(&args[0])?;
            let content = as_str(&args[1])?;
            let limit = current_runtime_limits().max_string_length;
            if content.len() > limit {
                return Err(RuntimeError::SizeLimitExceeded { limit });
            }

            write_private_file_safely(Path::new(&path), content.as_bytes()).map_err(|_| {
                RuntimeError::OperationFailed {
                    msg: "cannot create private file safely; the path may already exist".into(),
                }
            })?;

            Ok(Value::None)
        }),
    );

    m.insert(
        "append_file".into(),
        native("io.append_file", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            let path = as_str(&args[0])?;
            let content = as_str(&args[1])?;
            let limit = current_runtime_limits().max_string_length;
            if content.len() > limit {
                return Err(RuntimeError::SizeLimitExceeded { limit });
            }
            use std::fs::OpenOptions;
            let mut f = OpenOptions::new()
                .append(true)
                .create(true)
                .open(&path)
                .map_err(|e| RuntimeError::OperationFailed {
                    msg: format!("cannot open '{}': {}", path, e),
                })?;
            f.write_all(content.as_bytes())
                .map_err(|e| RuntimeError::OperationFailed {
                    msg: format!("cannot append to '{}': {}", path, e),
                })?;
            Ok(Value::None)
        }),
    );

    m.insert(
        "file_exists".into(),
        native("io.file_exists", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            let path = as_str(&args[0])?;
            Ok(Value::Bool(std::path::Path::new(&path).exists()))
        }),
    );

    m
}

// =========================================================================
// time
// =========================================================================
fn time_module() -> HashMap<String, Value> {
    let mut m = HashMap::new();
    m.insert(
        "now".into(),
        native("time.now", |_, _| {
            let t = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map_err(|e| RuntimeError::OperationFailed { msg: e.to_string() })?;
            Ok(Value::Float(t.as_secs_f64()))
        }),
    );
    m.insert(
        "now_int".into(),
        native("time.now_int", |_, _| {
            let t = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map_err(|e| RuntimeError::OperationFailed { msg: e.to_string() })?;
            Ok(Value::Int(t.as_secs() as i64))
        }),
    );
    m.insert(
        "sleep".into(),
        native("time.sleep", |args, _| {
            if args.is_empty() {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: 0,
                });
            }
            let secs = as_f64(&args[0])?;
            if !secs.is_finite() {
                return Err(RuntimeError::ArithmeticError {
                    msg: "sleep duration must be a finite number".into(),
                });
            }
            if secs < 0.0 {
                return Err(RuntimeError::ArithmeticError {
                    msg: "sleep duration cannot be negative".into(),
                });
            }
            let duration =
                Duration::try_from_secs_f64(secs).map_err(|_| RuntimeError::ArithmeticError {
                    msg: "sleep duration is too large".into(),
                })?;
            std::thread::sleep(duration);
            Ok(Value::None)
        }),
    );
    m.insert(
        "millis".into(),
        native("time.millis", |_, _| {
            let t = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map_err(|e| RuntimeError::OperationFailed { msg: e.to_string() })?;
            Ok(Value::Int(t.as_millis() as i64))
        }),
    );
    m
}

// =========================================================================
// entropy  (bytes from the operating system)
// =========================================================================
// `ProcessPrng` is the source the Rust standard library uses. It lives in
// `bcryptprimitives.dll`, which ships with Windows 8 and later. The function
// is loaded at run time through `kernel32`, which every Windows program
// already links, so no import library for it is needed.
#[cfg(windows)]
type ProcessPrng = unsafe extern "system" fn(*mut u8, usize) -> i32;

#[cfg(windows)]
static PROCESS_PRNG: std::sync::OnceLock<Option<ProcessPrng>> = std::sync::OnceLock::new();

/// The `ProcessPrng` entry point, or `None` when the library or the export is
/// missing. The lookup happens once per process.
#[cfg(windows)]
fn process_prng() -> Option<ProcessPrng> {
    *PROCESS_PRNG.get_or_init(|| {
        #[link(name = "kernel32")]
        unsafe extern "system" {
            fn LoadLibraryA(file_name: *const u8) -> *mut std::ffi::c_void;
            fn GetProcAddress(
                module: *mut std::ffi::c_void,
                proc_name: *const u8,
            ) -> *mut std::ffi::c_void;
        }
        // SAFETY: both calls take null-terminated strings that live for the
        // duration of the call. A missing library or export is reported as a
        // null pointer, and nothing is called through a null pointer.
        unsafe {
            let module = LoadLibraryA(c"bcryptprimitives.dll".as_ptr().cast());
            if module.is_null() {
                return None;
            }
            let entry = GetProcAddress(module, c"ProcessPrng".as_ptr().cast());
            if entry.is_null() {
                return None;
            }
            Some(std::mem::transmute::<*mut std::ffi::c_void, ProcessPrng>(
                entry,
            ))
        }
    })
}

/// Fill `buffer` with unpredictable bytes from the operating system's entropy
/// source: `/dev/urandom` on Unix and `ProcessPrng` on Windows.
///
/// There is deliberately no fallback. A predictable substitute such as the
/// clock or the process id would let anyone who knows roughly when a value was
/// created recompute it, so a failure is reported as an Azro error instead.
#[cfg(unix)]
fn os_random_bytes(buffer: &mut [u8]) -> AzResult<()> {
    use std::io::Read;

    if buffer.is_empty() {
        return Ok(());
    }
    let entropy_unavailable = |error: std::io::Error| RuntimeError::OperationFailed {
        msg: format!("operating system entropy is unavailable: /dev/urandom: {error}"),
    };
    let mut source = std::fs::File::open("/dev/urandom").map_err(entropy_unavailable)?;
    source.read_exact(buffer).map_err(entropy_unavailable)
}

#[cfg(windows)]
fn os_random_bytes(buffer: &mut [u8]) -> AzResult<()> {
    if buffer.is_empty() {
        return Ok(());
    }
    // SAFETY: `buffer` is valid for writes of `buffer.len()` bytes and
    // `ProcessPrng` writes exactly that many bytes.
    let produced =
        process_prng().map(|generate| unsafe { generate(buffer.as_mut_ptr(), buffer.len()) });
    let failure = |detail: &str| RuntimeError::OperationFailed {
        msg: format!("operating system entropy is unavailable: {detail}"),
    };
    match produced {
        Some(0) => Err(failure("ProcessPrng failed")),
        Some(_) => Ok(()),
        None => Err(failure("bcryptprimitives.dll does not provide ProcessPrng")),
    }
}

#[cfg(not(any(unix, windows)))]
fn os_random_bytes(_buffer: &mut [u8]) -> AzResult<()> {
    Err(RuntimeError::OperationFailed {
        msg: "operating system entropy is unavailable on this platform".into(),
    })
}

/// One 64-bit word of operating-system entropy.
fn os_entropy_u64() -> AzResult<u64> {
    let mut bytes = [0u8; 8];
    os_random_bytes(&mut bytes)?;
    Ok(u64::from_ne_bytes(bytes))
}

// =========================================================================
// random  (thread-local xorshift64 PRNG)
// =========================================================================
// The generator is not cryptographically secure, but its default state and its
// `seed()` without an argument come from operating-system entropy, so a fresh
// generator cannot be predicted from the clock. An explicit `seed(n)` keeps a
// sequence reproducible, which is what the argument is for.
thread_local! {
    // `None` until the first draw on this thread. Seeding at first use rather
    // than at thread creation lets a missing entropy source surface as an
    // Azro error instead of forcing a fallback value.
    static RNG_STATE: Cell<Option<u64>> = const { Cell::new(None) };
}

fn rand_u64() -> AzResult<u64> {
    RNG_STATE.with(|cell| {
        let mut state = match cell.get() {
            Some(state) => state,
            None => {
                let seed = os_entropy_u64()?;
                cell.set(Some(seed));
                seed
            }
        };
        if state == 0 {
            state = 0x9E3779B97F4A7C15;
        }
        state ^= state << 13;
        state ^= state >> 7;
        state ^= state << 17;
        cell.set(Some(state));
        Ok(state)
    })
}

fn rand_f64() -> AzResult<f64> {
    Ok((rand_u64()? >> 11) as f64 / (1u64 << 53) as f64)
}

fn random_module() -> HashMap<String, Value> {
    let mut m = HashMap::new();
    m.insert(
        "random".into(),
        native("random.random", |_, _| Ok(Value::Float(rand_f64()?))),
    );
    m.insert(
        "uniform".into(),
        native("random.uniform", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            let a = as_f64(&args[0])?;
            let b = as_f64(&args[1])?;
            Ok(Value::Float(a + (b - a) * rand_f64()?))
        }),
    );
    m.insert(
        "randint".into(),
        native("random.randint", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            let lo = as_int(&args[0])?;
            let hi = as_int(&args[1])?;
            if lo > hi {
                return Err(RuntimeError::ArithmeticError {
                    msg: "empty range for randint".into(),
                });
            }
            // Use checked arithmetic to prevent overflow panics
            let span = hi
                .checked_sub(lo)
                .ok_or_else(|| RuntimeError::ArithmeticError {
                    msg: "randint range overflow".into(),
                })?;
            let span_u64 = span as u64;
            let modulus = span_u64
                .checked_add(1)
                .ok_or_else(|| RuntimeError::ArithmeticError {
                    msg: "randint range too large".into(),
                })?;
            if modulus == 0 {
                return Ok(Value::Int(lo)); // single-element range
            }
            let draw = rand_u64()?;
            Ok(Value::Int(lo.wrapping_add((draw % modulus) as i64)))
        }),
    );
    m.insert(
        "choice".into(),
        native("random.choice", |args, _| {
            if args.is_empty() {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: 0,
                });
            }
            let items = iter_to_vec(&args[0])?;
            if items.is_empty() {
                return Err(RuntimeError::ArithmeticError {
                    msg: "cannot choose from an empty sequence".into(),
                });
            }
            let idx = (rand_u64()? as usize) % items.len();
            Ok(items[idx].clone())
        }),
    );
    m.insert(
        "seed".into(),
        native("random.seed", |args, _| {
            // Without an argument the new state comes from the operating
            // system, like the state of a generator that was never seeded.
            let s = if args.is_empty() {
                os_entropy_u64()?
            } else {
                as_int(&args[0])? as u64
            };
            RNG_STATE.with(|cell| cell.set(Some(s)));
            Ok(Value::None)
        }),
    );
    m
}

// =========================================================================
// json
// =========================================================================
fn json_module() -> HashMap<String, Value> {
    let mut m = HashMap::new();
    m.insert(
        "dumps".into(),
        native("json.dumps", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            Ok(Value::Str(json_dumps(&args[0])?))
        }),
    );
    m.insert(
        "loads".into(),
        native("json.loads", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            let s = as_str(&args[0])?;
            json_loads(&s)
        }),
    );
    m
}

fn json_dumps(value: &Value) -> AzResult<String> {
    let limits = current_runtime_limits();
    let mut output = String::new();
    let mut active = HashSet::new();
    json_dumps_into(
        value,
        &mut output,
        &mut active,
        0,
        limits.max_collection_size,
        limits.max_string_length,
    )?;
    Ok(output)
}

fn append_json(output: &mut String, text: &str, limit: usize) -> AzResult<()> {
    let new_len = output
        .len()
        .checked_add(text.len())
        .ok_or(RuntimeError::SizeLimitExceeded { limit })?;
    if new_len > limit {
        return Err(RuntimeError::SizeLimitExceeded { limit });
    }
    output
        .try_reserve(text.len())
        .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
    output.push_str(text);
    Ok(())
}

fn append_json_string(value: &str, output: &mut String, limit: usize) -> AzResult<()> {
    append_json(output, "\"", limit)?;
    for character in value.chars() {
        match character {
            '"' => append_json(output, "\\\"", limit)?,
            '\\' => append_json(output, "\\\\", limit)?,
            '\n' => append_json(output, "\\n", limit)?,
            '\r' => append_json(output, "\\r", limit)?,
            '\t' => append_json(output, "\\t", limit)?,
            character if (character as u32) < 0x20 => {
                let escaped = format!("\\u{:04x}", character as u32);
                append_json(output, &escaped, limit)?;
            }
            character => {
                let mut encoded = [0u8; 4];
                append_json(output, character.encode_utf8(&mut encoded), limit)?;
            }
        }
    }
    append_json(output, "\"", limit)
}

fn json_dumps_into(
    value: &Value,
    output: &mut String,
    active: &mut HashSet<(u8, usize)>,
    depth: usize,
    max_collection_size: usize,
    max_string_length: usize,
) -> AzResult<()> {
    const MAX_JSON_DEPTH: usize = 256;
    if depth > MAX_JSON_DEPTH {
        return Err(RuntimeError::SizeLimitExceeded {
            limit: MAX_JSON_DEPTH,
        });
    }

    match value {
        Value::None => append_json(output, "null", max_string_length),
        Value::Bool(boolean) => append_json(
            output,
            if *boolean { "true" } else { "false" },
            max_string_length,
        ),
        Value::Int(number) => append_json(output, &number.to_string(), max_string_length),
        Value::Float(number) => {
            if number.is_finite() {
                append_json(output, &number.to_string(), max_string_length)
            } else {
                append_json(output, "null", max_string_length)
            }
        }
        Value::Str(text) => append_json_string(text, output, max_string_length),
        Value::List(items) => {
            let identity = (0, Rc::as_ptr(items) as usize);
            if !active.insert(identity) {
                return Err(RuntimeError::ValueError {
                    msg: "json.dumps cannot serialize cyclic values".into(),
                });
            }
            let result = (|| {
                let values = items.try_borrow().map_err(|_| RuntimeError::TypeError {
                    msg: "json.dumps cannot read a mutably borrowed list".into(),
                })?;
                if values.len() > max_collection_size {
                    return Err(RuntimeError::SizeLimitExceeded {
                        limit: max_collection_size,
                    });
                }
                append_json(output, "[", max_string_length)?;
                for (index, item) in values.iter().enumerate() {
                    if index > 0 {
                        append_json(output, ",", max_string_length)?;
                    }
                    json_dumps_into(
                        item,
                        output,
                        active,
                        depth + 1,
                        max_collection_size,
                        max_string_length,
                    )?;
                }
                append_json(output, "]", max_string_length)
            })();
            active.remove(&identity);
            result
        }
        Value::Dict(entries) => {
            let identity = (1, Rc::as_ptr(entries) as usize);
            if !active.insert(identity) {
                return Err(RuntimeError::ValueError {
                    msg: "json.dumps cannot serialize cyclic values".into(),
                });
            }
            let result = (|| {
                let values = entries.try_borrow().map_err(|_| RuntimeError::TypeError {
                    msg: "json.dumps cannot read a mutably borrowed dictionary".into(),
                })?;
                if values.len() > max_collection_size {
                    return Err(RuntimeError::SizeLimitExceeded {
                        limit: max_collection_size,
                    });
                }
                append_json(output, "{", max_string_length)?;
                for (index, (key, item)) in values.iter().enumerate() {
                    if index > 0 {
                        append_json(output, ",", max_string_length)?;
                    }
                    append_json_string(&key.to_string(), output, max_string_length)?;
                    append_json(output, ":", max_string_length)?;
                    json_dumps_into(
                        item,
                        output,
                        active,
                        depth + 1,
                        max_collection_size,
                        max_string_length,
                    )?;
                }
                append_json(output, "}", max_string_length)
            })();
            active.remove(&identity);
            result
        }
        Value::Tuple(items) => {
            let identity = (2, Rc::as_ptr(items) as usize);
            if !active.insert(identity) {
                return Err(RuntimeError::ValueError {
                    msg: "json.dumps cannot serialize cyclic values".into(),
                });
            }
            let result = (|| {
                if items.len() > max_collection_size {
                    return Err(RuntimeError::SizeLimitExceeded {
                        limit: max_collection_size,
                    });
                }
                append_json(output, "[", max_string_length)?;
                for (index, item) in items.iter().enumerate() {
                    if index > 0 {
                        append_json(output, ",", max_string_length)?;
                    }
                    json_dumps_into(
                        item,
                        output,
                        active,
                        depth + 1,
                        max_collection_size,
                        max_string_length,
                    )?;
                }
                append_json(output, "]", max_string_length)
            })();
            active.remove(&identity);
            result
        }
        _ => append_json(output, "null", max_string_length),
    }
}

fn json_loads(s: &str) -> AzResult<Value> {
    let limits = current_runtime_limits();
    if s.len() > limits.max_string_length {
        return Err(RuntimeError::SizeLimitExceeded {
            limit: limits.max_string_length,
        });
    }
    let chars: Vec<char> = s.chars().collect();
    let mut pos = 0;
    let v = parse_json(&chars, &mut pos)?;
    skip_ws(&chars, &mut pos);
    if pos < chars.len() {
        return Err(RuntimeError::TypeError {
            msg: format!(
                "json: unexpected character '{}' at position {}",
                chars[pos], pos
            ),
        });
    }
    Ok(v)
}

fn skip_ws(c: &[char], p: &mut usize) {
    while *p < c.len() && c[*p].is_whitespace() {
        *p += 1;
    }
}

fn parse_json(c: &[char], p: &mut usize) -> AzResult<Value> {
    parse_json_depth(c, p, 0)
}

fn parse_json_depth(c: &[char], p: &mut usize, depth: usize) -> AzResult<Value> {
    const MAX_JSON_DEPTH: usize = 256;
    if depth > MAX_JSON_DEPTH {
        return Err(RuntimeError::SizeLimitExceeded {
            limit: MAX_JSON_DEPTH,
        });
    }
    skip_ws(c, p);
    if *p >= c.len() {
        return Err(RuntimeError::TypeError {
            msg: "json: unexpected end of input".into(),
        });
    }
    match c[*p] {
        'n' => {
            expect_lit(c, p, "null")?;
            Ok(Value::None)
        }
        't' => {
            expect_lit(c, p, "true")?;
            Ok(Value::Bool(true))
        }
        'f' => {
            expect_lit(c, p, "false")?;
            Ok(Value::Bool(false))
        }
        '"' => parse_json_str(c, p),
        '[' => parse_json_arr(c, p, depth + 1),
        '{' => parse_json_obj(c, p, depth + 1),
        ch if ch == '-' || ch.is_ascii_digit() => parse_json_num(c, p),
        ch => Err(RuntimeError::TypeError {
            msg: format!("json: unexpected character '{}' at position {}", ch, *p),
        }),
    }
}

fn expect_lit(c: &[char], p: &mut usize, lit: &str) -> AzResult<()> {
    for ch in lit.chars() {
        if *p >= c.len() || c[*p] != ch {
            return Err(RuntimeError::TypeError {
                msg: format!("json: expected '{}'", lit),
            });
        }
        *p += 1;
    }
    Ok(())
}

fn parse_json_hex4(c: &[char], p: &mut usize) -> AzResult<u16> {
    if c.len().saturating_sub(*p) < 4 {
        return Err(RuntimeError::TypeError {
            msg: "json: incomplete unicode escape".into(),
        });
    }
    let mut value = 0u16;
    for _ in 0..4 {
        let digit = c[*p].to_digit(16).ok_or_else(|| RuntimeError::TypeError {
            msg: "json: invalid unicode escape".into(),
        })?;
        value = value * 16 + digit as u16;
        *p += 1;
    }
    Ok(value)
}

fn parse_json_str(c: &[char], p: &mut usize) -> AzResult<Value> {
    *p += 1; // opening quote
    let mut output = String::new();
    let limit = current_runtime_limits().max_string_length;

    while *p < c.len() {
        let character = c[*p];
        if character == '"' {
            *p += 1;
            return Ok(Value::Str(output));
        }
        if character < '\u{20}' {
            return Err(RuntimeError::TypeError {
                msg: "json: unescaped control character in string".into(),
            });
        }

        if character != '\\' {
            output.push(character);
            *p += 1;
        } else {
            *p += 1;
            if *p >= c.len() {
                return Err(RuntimeError::TypeError {
                    msg: "json: unterminated escape".into(),
                });
            }
            match c[*p] {
                '"' => {
                    output.push('"');
                    *p += 1;
                }
                '\\' => {
                    output.push('\\');
                    *p += 1;
                }
                '/' => {
                    output.push('/');
                    *p += 1;
                }
                'n' => {
                    output.push('\n');
                    *p += 1;
                }
                'r' => {
                    output.push('\r');
                    *p += 1;
                }
                't' => {
                    output.push('\t');
                    *p += 1;
                }
                'b' => {
                    output.push('\u{08}');
                    *p += 1;
                }
                'f' => {
                    output.push('\u{0C}');
                    *p += 1;
                }
                'u' => {
                    *p += 1;
                    let high = parse_json_hex4(c, p)?;
                    let scalar = if (0xD800..=0xDBFF).contains(&high) {
                        if c.get(*p) != Some(&'\\') || c.get(*p + 1) != Some(&'u') {
                            return Err(RuntimeError::TypeError {
                                msg: "json: high surrogate must be followed by a low surrogate"
                                    .into(),
                            });
                        }
                        *p += 2;
                        let low = parse_json_hex4(c, p)?;
                        if !(0xDC00..=0xDFFF).contains(&low) {
                            return Err(RuntimeError::TypeError {
                                msg: "json: invalid low surrogate".into(),
                            });
                        }
                        0x10000 + (((high as u32 - 0xD800) << 10) | (low as u32 - 0xDC00))
                    } else if (0xDC00..=0xDFFF).contains(&high) {
                        return Err(RuntimeError::TypeError {
                            msg: "json: unexpected low surrogate".into(),
                        });
                    } else {
                        high as u32
                    };
                    let decoded =
                        char::from_u32(scalar).ok_or_else(|| RuntimeError::TypeError {
                            msg: "json: invalid unicode scalar value".into(),
                        })?;
                    output.push(decoded);
                }
                other => {
                    return Err(RuntimeError::TypeError {
                        msg: format!("json: invalid escape '\\{}'", other),
                    });
                }
            }
        }

        if output.len() > limit {
            return Err(RuntimeError::SizeLimitExceeded { limit });
        }
    }

    Err(RuntimeError::TypeError {
        msg: "json: unterminated string".into(),
    })
}
fn parse_json_arr(c: &[char], p: &mut usize, depth: usize) -> AzResult<Value> {
    *p += 1;
    let mut items = Vec::new();
    loop {
        skip_ws(c, p);
        if *p < c.len() && c[*p] == ']' {
            *p += 1;
            return Ok(Value::List(Rc::new(RefCell::new(items))));
        }
        let limits = current_runtime_limits();
        if items.len() >= limits.max_collection_size {
            return Err(RuntimeError::SizeLimitExceeded {
                limit: limits.max_collection_size,
            });
        }
        items
            .try_reserve(1)
            .map_err(|_| RuntimeError::SizeLimitExceeded {
                limit: limits.max_collection_size,
            })?;
        let v = parse_json_depth(c, p, depth)?;
        items.push(v);
        skip_ws(c, p);
        if *p < c.len() && c[*p] == ',' {
            *p += 1;
            skip_ws(c, p);
            if *p < c.len() && c[*p] == ']' {
                return Err(RuntimeError::TypeError {
                    msg: "json: trailing comma in array".into(),
                });
            }
            continue;
        }
        if *p < c.len() && c[*p] == ']' {
            *p += 1;
            return Ok(Value::List(Rc::new(RefCell::new(items))));
        }
        return Err(RuntimeError::TypeError {
            msg: "json: expected ',' or ']' in array".into(),
        });
    }
}

fn parse_json_obj(c: &[char], p: &mut usize, depth: usize) -> AzResult<Value> {
    *p += 1;
    let mut map = HashMap::new();
    loop {
        skip_ws(c, p);
        if *p < c.len() && c[*p] == '}' {
            *p += 1;
            return Ok(Value::Dict(Rc::new(RefCell::new(map))));
        }
        if *p >= c.len() || c[*p] != '"' {
            return Err(RuntimeError::TypeError {
                msg: "json: expected string key in object".into(),
            });
        }
        let key = match parse_json_str(c, p)? {
            Value::Str(s) => s,
            _ => unreachable!(),
        };
        skip_ws(c, p);
        if *p >= c.len() || c[*p] != ':' {
            return Err(RuntimeError::TypeError {
                msg: "json: expected ':' after key".into(),
            });
        }
        *p += 1;
        let limits = current_runtime_limits();
        if !map.contains_key(&OrdKey::Str(key.clone())) && map.len() >= limits.max_collection_size {
            return Err(RuntimeError::SizeLimitExceeded {
                limit: limits.max_collection_size,
            });
        }
        if !map.contains_key(&OrdKey::Str(key.clone())) {
            map.try_reserve(1)
                .map_err(|_| RuntimeError::SizeLimitExceeded {
                    limit: limits.max_collection_size,
                })?;
        }
        let v = parse_json_depth(c, p, depth)?;
        map.insert(OrdKey::Str(key), v);
        skip_ws(c, p);
        if *p < c.len() && c[*p] == ',' {
            *p += 1;
            skip_ws(c, p);
            if *p < c.len() && c[*p] == '}' {
                return Err(RuntimeError::TypeError {
                    msg: "json: trailing comma in object".into(),
                });
            }
            continue;
        }
        if *p < c.len() && c[*p] == '}' {
            *p += 1;
            return Ok(Value::Dict(Rc::new(RefCell::new(map))));
        }
        return Err(RuntimeError::TypeError {
            msg: "json: expected ',' or '}' in object".into(),
        });
    }
}

fn parse_json_num(c: &[char], p: &mut usize) -> AzResult<Value> {
    let start = *p;
    if c.get(*p) == Some(&'-') {
        *p += 1;
    }
    if *p >= c.len() {
        return Err(RuntimeError::TypeError {
            msg: "json: incomplete number".into(),
        });
    }

    match c[*p] {
        '0' => {
            *p += 1;
            if *p < c.len() && c[*p].is_ascii_digit() {
                return Err(RuntimeError::TypeError {
                    msg: "json: leading zero in number".into(),
                });
            }
        }
        '1'..='9' => {
            *p += 1;
            while *p < c.len() && c[*p].is_ascii_digit() {
                *p += 1;
            }
        }
        _ => {
            return Err(RuntimeError::TypeError {
                msg: "json: expected digit in number".into(),
            });
        }
    }

    let mut is_float = false;
    if *p < c.len() && c[*p] == '.' {
        is_float = true;
        *p += 1;
        let fraction_start = *p;
        while *p < c.len() && c[*p].is_ascii_digit() {
            *p += 1;
        }
        if fraction_start == *p {
            return Err(RuntimeError::TypeError {
                msg: "json: fraction requires at least one digit".into(),
            });
        }
    }

    if *p < c.len() && (c[*p] == 'e' || c[*p] == 'E') {
        is_float = true;
        *p += 1;
        if *p < c.len() && (c[*p] == '+' || c[*p] == '-') {
            *p += 1;
        }
        let exponent_start = *p;
        while *p < c.len() && c[*p].is_ascii_digit() {
            *p += 1;
        }
        if exponent_start == *p {
            return Err(RuntimeError::TypeError {
                msg: "json: exponent requires at least one digit".into(),
            });
        }
    }

    let value: String = c[start..*p].iter().collect();
    if is_float {
        let number = value.parse::<f64>().map_err(|_| RuntimeError::TypeError {
            msg: format!("json: invalid number '{}'", value),
        })?;
        if !number.is_finite() {
            return Err(RuntimeError::TypeError {
                msg: format!(
                    "json: number '{}' is outside the supported finite range",
                    value
                ),
            });
        }
        Ok(Value::Float(number))
    } else {
        value
            .parse::<i64>()
            .map(Value::Int)
            .map_err(|_| RuntimeError::TypeError {
                msg: format!(
                    "json: integer '{}' is outside the supported 64-bit range",
                    value
                ),
            })
    }
}
// =========================================================================
// os  (runtime-aware environment / paths / filesystem)
// =========================================================================
fn os_module() -> HashMap<String, Value> {
    let mut m = HashMap::new();

    m.insert(
        "name".into(),
        native("name", |_a, _k| {
            Ok(Value::Str(std::env::consts::OS.to_string()))
        }),
    );
    m.insert(
        "sep".into(),
        native("sep", |_a, _k| {
            Ok(Value::Str(std::path::MAIN_SEPARATOR.to_string()))
        }),
    );
    m.insert(
        "linesep".into(),
        native("linesep", |_a, _k| Ok(Value::Str("\n".to_string()))),
    );

    m.insert("environ".into(), {
        Value::Dict(Rc::new(RefCell::new(unicode_environment())))
    });

    m.insert(
        "getcwd".into(),
        native("os.getcwd", |_, _| {
            std::env::current_dir()
                .map(|p| Value::Str(p.to_string_lossy().to_string()))
                .map_err(|e| RuntimeError::OperationFailed {
                    msg: format!("cannot get cwd: {}", e),
                })
        }),
    );

    m.insert(
        "listdir".into(),
        native("os.listdir", |args, _| {
            if args.is_empty() {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: 0,
                });
            }
            let path = as_str(&args[0])?;
            let limits = current_runtime_limits();
            let entries = std::fs::read_dir(&path).map_err(|e| RuntimeError::OperationFailed {
                msg: format!("cannot list '{}': {}", path, e),
            })?;
            let mut out = Vec::new();
            for entry in entries {
                let entry = entry.map_err(|e| RuntimeError::OperationFailed {
                    msg: format!("cannot list '{}': {}", path, e),
                })?;
                if out.len() >= limits.max_collection_size {
                    return Err(RuntimeError::SizeLimitExceeded {
                        limit: limits.max_collection_size,
                    });
                }
                out.push(Value::Str(entry.file_name().to_string_lossy().to_string()));
            }
            Ok(Value::List(Rc::new(RefCell::new(out))))
        }),
    );

    m.insert(
        "path_exists".into(),
        native("os.path_exists", |args, _| {
            if args.is_empty() {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: 0,
                });
            }
            let path = as_str(&args[0])?;
            Ok(Value::Bool(std::path::Path::new(&path).exists()))
        }),
    );

    m.insert(
        "path_join".into(),
        native("os.path_join", |args, _| {
            if args.is_empty() {
                return Ok(Value::Str(String::new()));
            }
            let mut path = std::path::PathBuf::new();
            for a in &args {
                path.push(as_str(a)?);
            }
            Ok(Value::Str(path.to_string_lossy().to_string()))
        }),
    );

    m.insert(
        "path_split".into(),
        native("os.path_split", |args, _| {
            if args.is_empty() {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: 0,
                });
            }
            let s = as_str(&args[0])?;
            let p = std::path::Path::new(&s);
            let parent = p
                .parent()
                .map(|x| x.to_string_lossy().to_string())
                .unwrap_or_default();
            let file = p
                .file_name()
                .map(|x| x.to_string_lossy().to_string())
                .unwrap_or_default();
            Ok(Value::Tuple(Rc::new(vec![
                Value::Str(parent),
                Value::Str(file),
            ])))
        }),
    );

    m.insert(
        "mkdir".into(),
        native("os.mkdir", |args, _| {
            if args.is_empty() {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: 0,
                });
            }
            let path = as_str(&args[0])?;
            std::fs::create_dir(&path).map_err(|e| RuntimeError::OperationFailed {
                msg: format!("cannot mkdir '{}': {}", path, e),
            })?;
            Ok(Value::None)
        }),
    );

    m.insert(
        "rmdir".into(),
        native("os.rmdir", |args, _| {
            if args.is_empty() {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: 0,
                });
            }
            let path = as_str(&args[0])?;
            std::fs::remove_dir(&path).map_err(|e| RuntimeError::OperationFailed {
                msg: format!("cannot rmdir '{}': {}", path, e),
            })?;
            Ok(Value::None)
        }),
    );

    m.insert(
        "remove".into(),
        native("os.remove", |args, _| {
            if args.is_empty() {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: 0,
                });
            }
            let path = as_str(&args[0])?;
            std::fs::remove_file(&path).map_err(|e| RuntimeError::OperationFailed {
                msg: format!("cannot remove '{}': {}", path, e),
            })?;
            Ok(Value::None)
        }),
    );

    m.insert(
        "basename".into(),
        native("os.basename", |args, _| {
            if args.is_empty() {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: 0,
                });
            }
            let s = as_str(&args[0])?;
            let p = std::path::Path::new(&s);
            Ok(Value::Str(
                p.file_name()
                    .map(|x| x.to_string_lossy().to_string())
                    .unwrap_or_default(),
            ))
        }),
    );

    m.insert(
        "dirname".into(),
        native("os.dirname", |args, _| {
            if args.is_empty() {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: 0,
                });
            }
            let s = as_str(&args[0])?;
            let p = std::path::Path::new(&s);
            Ok(Value::Str(
                p.parent()
                    .map(|x| x.to_string_lossy().to_string())
                    .unwrap_or_default(),
            ))
        }),
    );

    m
}

// =========================================================================
// api  — minimal HTTP client built on std::net::TcpStream
// =========================================================================
fn api_module() -> HashMap<String, Value> {
    let mut m = HashMap::new();
    m.insert(
        "get".into(),
        native("api.get", |args, _| http_request("GET", &args)),
    );
    m.insert(
        "post".into(),
        native("api.post", |args, _| http_request("POST", &args)),
    );
    m.insert(
        "put".into(),
        native("api.put", |args, _| http_request("PUT", &args)),
    );
    m.insert(
        "delete".into(),
        native("api.delete", |args, _| http_request("DELETE", &args)),
    );
    m
}

// HTTPS uses ureq with rustls certificate validation. Keep the same
// response shape and response-size budget as the plain HTTP implementation.
fn https_request(
    method: &str,
    url: &str,
    body: Option<String>,
    limits: &azro_interpreter::RuntimeLimits,
) -> AzResult<Value> {
    use std::io::Read;

    if body
        .as_ref()
        .is_some_and(|value| value.len() > limits.max_string_length)
    {
        return Err(RuntimeError::SizeLimitExceeded {
            limit: limits.max_string_length,
        });
    }

    let agent: ureq::Agent = ureq::Agent::config_builder()
        .timeout_global(Some(Duration::from_secs(15)))
        .timeout_connect(Some(Duration::from_secs(5)))
        .timeout_per_read(Some(Duration::from_secs(15)))
        .timeout_per_write(Some(Duration::from_secs(15)))
        // Keep non-2xx responses available as normal responses so callers
        // retain their status, headers, and bounded response body.
        .http_status_as_error(false)
        // Never forward query-string API tokens to a redirect target.
        .max_redirects(0)
        .build()
        .into();

    let response = match (method, body) {
        ("GET", Some(body)) => agent
            .get(url)
            .force_send_body()
            .content_type("application/json")
            .send(body),
        ("GET", None) => agent.get(url).call(),
        ("POST", Some(body)) => agent.post(url).content_type("application/json").send(body),
        ("POST", None) => agent.post(url).send_empty(),
        ("PUT", Some(body)) => agent.put(url).content_type("application/json").send(body),
        ("PUT", None) => agent.put(url).send_empty(),
        ("DELETE", Some(body)) => agent
            .delete(url)
            .force_send_body()
            .content_type("application/json")
            .send(body),
        ("DELETE", None) => agent.delete(url).call(),
        _ => {
            return Err(RuntimeError::OperationFailed {
                msg: "api: unsupported HTTPS method".into(),
            });
        }
    };
    let response = match response {
        Ok(response) => response,
        // Do not include the URL in transport errors: it may contain API tokens.
        // HTTP status responses are not errors because http_status_as_error is disabled.
        Err(_) => {
            return Err(RuntimeError::OperationFailed {
                msg: "api: HTTPS transport failed".into(),
            });
        }
    };

    let status = response.status().as_u16();
    if response.headers().len() > 1024 {
        return Err(RuntimeError::SizeLimitExceeded { limit: 1024 });
    }

    let mut headers = HashMap::new();
    for (name, value) in response.headers().iter() {
        headers
            .entry(OrdKey::Str(name.as_str().to_ascii_lowercase()))
            .or_insert_with(|| Value::Str(String::from_utf8_lossy(value.as_bytes()).into_owned()));
    }

    let response_limit = limits.max_string_length.saturating_add(64 * 1024);
    let mut bytes = Vec::new();
    response
        .into_body()
        .into_reader()
        .take(response_limit.saturating_add(1) as u64)
        .read_to_end(&mut bytes)
        .map_err(|_| RuntimeError::OperationFailed {
            msg: "api: HTTPS response read failed".into(),
        })?;
    if bytes.len() > response_limit {
        return Err(RuntimeError::SizeLimitExceeded {
            limit: response_limit,
        });
    }

    let response_body = String::from_utf8_lossy(&bytes).into_owned();
    let mut result = HashMap::new();
    result.insert(OrdKey::Str("status".into()), Value::Int(i64::from(status)));
    result.insert(
        OrdKey::Str("headers".into()),
        Value::Dict(Rc::new(RefCell::new(headers))),
    );
    result.insert(OrdKey::Str("body".into()), Value::Str(response_body));
    Ok(Value::Dict(Rc::new(RefCell::new(result))))
}

/// Validate the authority (host and optional port) of a URL and return the
/// host and the port to connect to.
///
/// Both URL schemes use this one function. The HTTPS branch used to check only
/// the host, so `https://host:99999/` passed validation and failed later inside
/// the TLS client with an unrelated "transport failed" error.
fn parse_authority(scheme: &str, authority: &str, default_port: u16) -> AzResult<(String, u16)> {
    if authority.is_empty() || authority.contains('@') || authority.starts_with('[') {
        return Err(RuntimeError::TypeError {
            msg: format!("api: invalid or unsupported {scheme} authority"),
        });
    }

    let (host, port) = match authority.rsplit_once(':') {
        Some((host, port_text)) => {
            if host.contains(':') {
                return Err(RuntimeError::TypeError {
                    msg: "api: IPv6 authorities are not supported by this client".into(),
                });
            }
            let port = port_text
                .parse::<u16>()
                .map_err(|_| RuntimeError::TypeError {
                    msg: "api: invalid port number".into(),
                })?;
            if port == 0 {
                return Err(RuntimeError::TypeError {
                    msg: "api: port must be between 1 and 65535".into(),
                });
            }
            (host, port)
        }
        None => (authority, default_port),
    };
    if host.is_empty()
        || !host
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'.' | b'-'))
    {
        return Err(RuntimeError::TypeError {
            msg: format!("api: invalid {scheme} hostname"),
        });
    }
    Ok((host.to_string(), port))
}

fn http_request(method: &str, args: &[Value]) -> AzResult<Value> {
    if args.is_empty() || args.len() > 2 {
        return Err(RuntimeError::WrongArgCount {
            expected: 1,
            got: args.len(),
        });
    }
    let limits = current_runtime_limits();
    let url = as_str(&args[0])?;
    if url.len() > limits.max_string_length {
        return Err(RuntimeError::SizeLimitExceeded {
            limit: limits.max_string_length,
        });
    }
    if url
        .chars()
        .any(|character| character.is_control() || character.is_whitespace())
    {
        return Err(RuntimeError::TypeError {
            msg: "api: URL must not contain whitespace or control characters".into(),
        });
    }

    if let Some(raw_https) = url.strip_prefix("https://") {
        let authority_end = raw_https.find(['/', '?', '#']).unwrap_or(raw_https.len());
        let authority = &raw_https[..authority_end];
        // The authority is validated even though the TLS client parses the URL
        // again: an invalid port must be an Azro error, not a transport failure.
        parse_authority("HTTPS", authority, 443)?;
        let body = args.get(1).map(as_str).transpose()?;
        return https_request(method, &url, body, &limits);
    }

    let raw = url
        .strip_prefix("http://")
        .ok_or_else(|| RuntimeError::TypeError {
            msg: "api: only http:// and https:// URLs are supported".into(),
        })?;
    let authority_end = raw.find(['/', '?', '#']).unwrap_or(raw.len());
    let authority = &raw[..authority_end];
    let tail = &raw[authority_end..];
    let (host, port) = parse_authority("HTTP", authority, 80)?;

    let path = if tail.is_empty() || tail.starts_with('#') {
        "/".to_string()
    } else if tail.starts_with('?') {
        format!("/{}", tail.split('#').next().unwrap_or(tail))
    } else {
        tail.split('#').next().unwrap_or(tail).to_string()
    };
    let body = args.get(1).map(as_str).transpose()?;
    if body
        .as_ref()
        .is_some_and(|value| value.len() > limits.max_string_length)
    {
        return Err(RuntimeError::SizeLimitExceeded {
            limit: limits.max_string_length,
        });
    }

    let mut stream = TcpStream::connect((host.as_str(), port)).map_err(|error| {
        RuntimeError::OperationFailed {
            msg: format!("api: connection failed: {}", error),
        }
    })?;
    stream
        .set_read_timeout(Some(Duration::from_secs(15)))
        .map_err(|error| RuntimeError::OperationFailed {
            msg: format!("api: cannot set read timeout: {}", error),
        })?;
    stream
        .set_write_timeout(Some(Duration::from_secs(15)))
        .map_err(|error| RuntimeError::OperationFailed {
            msg: format!("api: cannot set write timeout: {}", error),
        })?;

    let request_capacity = url
        .len()
        .checked_add(body.as_ref().map_or(0, String::len))
        .and_then(|length| length.checked_add(512))
        .ok_or(RuntimeError::SizeLimitExceeded {
            limit: limits.max_string_length,
        })?;
    let request_limit = limits
        .max_string_length
        .saturating_mul(2)
        .saturating_add(512);
    if request_capacity > request_limit {
        return Err(RuntimeError::SizeLimitExceeded {
            limit: request_limit,
        });
    }
    let mut request = String::new();
    request
        .try_reserve_exact(request_capacity)
        .map_err(|_| RuntimeError::SizeLimitExceeded {
            limit: request_limit,
        })?;
    request.push_str(&format!(
        "{} {} HTTP/1.0\r\nHost: {}\r\nConnection: close\r\nUser-Agent: azro/0.1\r\n",
        method, path, host
    ));
    if let Some(body) = &body {
        request.push_str(&format!(
            "Content-Type: application/json\r\nContent-Length: {}\r\n",
            body.len()
        ));
        request.push_str("\r\n");
        request.push_str(body);
    } else {
        request.push_str("\r\n");
    }
    if request.len() > request_limit {
        return Err(RuntimeError::SizeLimitExceeded {
            limit: request_limit,
        });
    }
    stream
        .write_all(request.as_bytes())
        .map_err(|error| RuntimeError::OperationFailed {
            msg: format!("api: write failed: {}", error),
        })?;

    let response_limit = limits.max_string_length.saturating_add(64 * 1024);
    let mut response = Vec::new();
    response
        .try_reserve(response_limit.min(64 * 1024))
        .map_err(|_| RuntimeError::SizeLimitExceeded {
            limit: response_limit,
        })?;
    stream
        .take(response_limit.saturating_add(1) as u64)
        .read_to_end(&mut response)
        .map_err(|error| RuntimeError::OperationFailed {
            msg: format!("api: read failed: {}", error),
        })?;
    if response.len() > response_limit {
        return Err(RuntimeError::SizeLimitExceeded {
            limit: response_limit,
        });
    }

    let response_text = String::from_utf8_lossy(&response).into_owned();
    let (headers, response_body) = response_text
        .split_once("\r\n\r\n")
        .unwrap_or((&response_text, ""));
    let mut header_map = HashMap::new();
    let mut status = None;
    for (index, line) in headers.lines().enumerate() {
        if index == 0 {
            let mut fields = line.split_whitespace();
            let protocol = fields.next().unwrap_or("");
            let code = fields.next().and_then(|value| value.parse::<i64>().ok());
            if !protocol.starts_with("HTTP/") || code.is_none() {
                return Err(RuntimeError::TypeError {
                    msg: "api: malformed HTTP status line".into(),
                });
            }
            status = code;
        } else if let Some((key, value)) = line.split_once(':') {
            header_map.insert(
                OrdKey::Str(key.trim().to_ascii_lowercase()),
                Value::Str(value.trim().to_string()),
            );
        }
        if index > 1024 {
            return Err(RuntimeError::SizeLimitExceeded { limit: 1024 });
        }
    }

    let mut result = HashMap::new();
    result.insert(
        OrdKey::Str("status".into()),
        Value::Int(status.unwrap_or(0)),
    );
    result.insert(
        OrdKey::Str("headers".into()),
        Value::Dict(Rc::new(RefCell::new(header_map))),
    );
    result.insert(
        OrdKey::Str("body".into()),
        Value::Str(response_body.to_string()),
    );
    Ok(Value::Dict(Rc::new(RefCell::new(result))))
}

// =========================================================================
// keyboard  — read_line works; key presses are stubbed (no raw terminal)
// =========================================================================
fn keyboard_module() -> HashMap<String, Value> {
    let mut m = HashMap::new();

    // `is_pressed` cannot be implemented without a real terminal driver;
    // we return False and document this clearly in the error path.
    m.insert(
        "is_pressed".into(),
        native("keyboard.is_pressed", |args, _| {
            let _ = args;
            // Stub: real key-state polling requires platform-specific terminal
            // ioctl / Win32 calls that are out of scope for the runtime.
            Ok(Value::Bool(false))
        }),
    );

    // `read_key` returns the next char from stdin. In line-buffered mode
    // this will only fire after the user presses Enter.
    m.insert(
        "read_key".into(),
        native("keyboard.read_key", |_, _| {
            Ok(Value::Str(read_stdin_char()?))
        }),
    );

    m.insert(
        "wait_for_key".into(),
        native("keyboard.wait_for_key", |_, _| {
            Ok(Value::Str(read_stdin_char()?))
        }),
    );

    m.insert(
        "read_line".into(),
        native("keyboard.read_line", |args, _| {
            if !args.is_empty() {
                if let Value::Str(s) = &args[0] {
                    print!("{}", s);
                }
                use std::io::Write;
                let _ = std::io::stdout().flush();
            }
            Ok(Value::Str(read_line_bounded()?))
        }),
    );

    m
}

// =========================================================================
// mouse  — all stubs. We cannot control a real mouse from inside this
// runtime; the functions exist so that azro programs that import the
// module don't crash, and they return harmless mock values.
// =========================================================================
fn mouse_module() -> HashMap<String, Value> {
    let mut m = HashMap::new();

    // Returns the (mocked) mouse position as a tuple (0, 0).
    m.insert(
        "position".into(),
        native("mouse.position", |_, _| {
            // Stub: real cursor position requires platform-specific APIs
            // (X11 / Win32 / cocoa). Returns a mock value of (0, 0).
            Ok(Value::Tuple(Rc::new(vec![Value::Int(0), Value::Int(0)])))
        }),
    );

    m.insert(
        "move_to".into(),
        native("mouse.move_to", |args, _| {
            let _ = args;
            // Stub: cannot move the real cursor inside the runtime.
            Ok(Value::None)
        }),
    );

    m.insert(
        "click".into(),
        native("mouse.click", |args, _| {
            let _ = args;
            // Stub: cannot synthesize a real mouse click.
            Ok(Value::None)
        }),
    );

    m.insert(
        "double_click".into(),
        native("mouse.double_click", |args, _| {
            let _ = args;
            Ok(Value::None)
        }),
    );

    m.insert(
        "right_click".into(),
        native("mouse.right_click", |args, _| {
            let _ = args;
            Ok(Value::None)
        }),
    );

    m.insert(
        "scroll".into(),
        native("mouse.scroll", |args, _| {
            let _ = args;
            Ok(Value::None)
        }),
    );

    m
}

// =========================================================================
// crypto — hashing, hex encoding, and a non-cryptographic PRNG
//
// SECURITY NOTE: This module provides FNV-1a (non-cryptographic) and a
// simple XOR cipher. These are suitable for checksums, obfuscation, and
// testing — NOT for security-sensitive applications like password storage,
// authentication, or protecting secrets.
//
// For security-sensitive use cases, use an external crate like sha2,
// ring, or rust-crypto and bind it via the embedding application.
// =========================================================================
fn crypto_module() -> HashMap<String, Value> {
    let mut m = HashMap::new();

    // FNV-1a 32-bit hash — fast, non-cryptographic checksum
    m.insert(
        "fnv1a".into(),
        native("crypto.fnv1a", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            let s = match &args[0] {
                Value::Str(s) => s.clone(),
                Value::Int(i) => i.to_string(),
                Value::Float(f) => f.to_string(),
                Value::Bool(b) => b.to_string(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "fnv1a requires a string or number".into(),
                    });
                }
            };
            let mut hash: u32 = 2166136261;
            for byte in s.bytes() {
                hash ^= byte as u32;
                hash = hash.wrapping_mul(16777619);
            }
            Ok(Value::Int(hash as i64))
        }),
    );

    // FNV-1a 64-bit hash
    m.insert(
        "fnv1a64".into(),
        native("crypto.fnv1a64", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            let s = match &args[0] {
                Value::Str(s) => s.clone(),
                Value::Int(i) => i.to_string(),
                Value::Float(f) => f.to_string(),
                Value::Bool(b) => b.to_string(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "fnv1a64 requires a string or number".into(),
                    });
                }
            };
            let mut hash: u64 = 14695981039346656037;
            for byte in s.bytes() {
                hash ^= byte as u64;
                hash = hash.wrapping_mul(1099511628211);
            }
            Ok(Value::Int(hash as i64))
        }),
    );

    // Encode bytes (as string) to hex
    m.insert(
        "hex_encode".into(),
        native("crypto.hex_encode", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            let s = match &args[0] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "hex_encode requires a string".into(),
                    });
                }
            };
            let limit = current_runtime_limits().max_string_length;
            let output_len = s
                .len()
                .checked_mul(2)
                .ok_or(RuntimeError::SizeLimitExceeded { limit })?;
            if output_len > limit {
                return Err(RuntimeError::SizeLimitExceeded { limit });
            }
            let mut hex = String::new();
            hex.try_reserve_exact(output_len)
                .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
            for byte in s.bytes() {
                use std::fmt::Write;
                write!(&mut hex, "{:02x}", byte).map_err(|_| RuntimeError::OperationFailed {
                    msg: "hex encoding failed".into(),
                })?;
            }
            Ok(Value::Str(hex))
        }),
    );

    // Decode hex to string
    m.insert(
        "hex_decode".into(),
        native("crypto.hex_decode", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            let hex = match &args[0] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "hex_decode requires a string".into(),
                    });
                }
            };
            if hex.len() % 2 != 0 {
                return Err(RuntimeError::ValueError {
                    msg: "hex string must have even length".into(),
                });
            }
            let mut bytes = Vec::with_capacity(hex.len() / 2);
            let hex_bytes = hex.as_bytes();
            let mut i = 0;
            while i < hex_bytes.len() {
                let hi = hex_nibble(hex_bytes[i])?;
                let lo = hex_nibble(hex_bytes[i + 1])?;
                bytes.push((hi << 4) | lo);
                i += 2;
            }
            Ok(Value::Str(String::from_utf8_lossy(&bytes).to_string()))
        }),
    );

    // XOR cipher — NOT secure, only for obfuscation
    m.insert(
        "xor".into(),
        native("crypto.xor", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            let data = match &args[0] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "xor: first arg must be a string".into(),
                    });
                }
            };
            let key = match &args[1] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "xor: second arg must be a string".into(),
                    });
                }
            };
            if key.is_empty() {
                return Err(RuntimeError::ValueError {
                    msg: "xor: key cannot be empty".into(),
                });
            }
            let key_bytes = key.as_bytes();
            let result: Vec<u8> = data
                .bytes()
                .enumerate()
                .map(|(i, b)| b ^ key_bytes[i % key_bytes.len()])
                .collect();
            Ok(Value::Str(String::from_utf8_lossy(&result).to_string()))
        }),
    );

    // Base64 encode (simple implementation, no padding)
    m.insert(
        "base64_encode".into(),
        native("crypto.base64_encode", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            let s = match &args[0] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "base64_encode requires a string".into(),
                    });
                }
            };
            Ok(Value::Str(base64_encode(s.as_bytes())?))
        }),
    );

    // Base64 decode
    m.insert(
        "base64_decode".into(),
        native("crypto.base64_decode", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            let s = match &args[0] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "base64_decode requires a string".into(),
                    });
                }
            };
            let bytes = base64_decode(&s)?;
            let decoded = String::from_utf8(bytes).map_err(|error| RuntimeError::ValueError {
                msg: format!("base64 data is not valid UTF-8: {}", error),
            })?;
            Ok(Value::Str(decoded))
        }),
    );

    // Generate a random hex string of given length (in bytes)
    // Every byte comes from operating-system entropy, never from a clock-seeded
    // generator, so the result is suitable for tokens and salts.
    m.insert(
        "random_hex".into(),
        native("crypto.random_hex", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            let requested = match &args[0] {
                Value::Int(i) => *i,
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "random_hex requires an integer".into(),
                    });
                }
            };
            let limits = current_runtime_limits();
            if requested < 0 {
                return Err(RuntimeError::ValueError {
                    msg: "random_hex length must be non-negative".into(),
                });
            }
            let n = usize::try_from(requested).map_err(|_| RuntimeError::SizeLimitExceeded {
                limit: limits.max_string_length,
            })?;
            let output_len = n.checked_mul(2).ok_or(RuntimeError::SizeLimitExceeded {
                limit: limits.max_string_length,
            })?;
            if output_len > limits.max_string_length {
                return Err(RuntimeError::SizeLimitExceeded {
                    limit: limits.max_string_length,
                });
            }
            let mut bytes = Vec::new();
            bytes
                .try_reserve_exact(n)
                .map_err(|_| RuntimeError::SizeLimitExceeded {
                    limit: limits.max_string_length,
                })?;
            bytes.resize(n, 0);
            os_random_bytes(&mut bytes)?;
            let mut hex = String::new();
            hex.try_reserve_exact(output_len)
                .map_err(|_| RuntimeError::SizeLimitExceeded {
                    limit: limits.max_string_length,
                })?;
            for byte in &bytes {
                use std::fmt::Write;
                write!(&mut hex, "{:02x}", byte).map_err(|_| RuntimeError::OperationFailed {
                    msg: "random_hex encoding failed".into(),
                })?;
            }
            Ok(Value::Str(hex))
        }),
    );

    m
}

fn hex_nibble(b: u8) -> Result<u8, RuntimeError> {
    match b {
        b'0'..=b'9' => Ok(b - b'0'),
        b'a'..=b'f' => Ok(b - b'a' + 10),
        b'A'..=b'F' => Ok(b - b'A' + 10),
        _ => Err(RuntimeError::ValueError {
            msg: format!("invalid hex character: {}", b as char),
        }),
    }
}

const BASE64_CHARS: &[u8] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";

fn base64_encode(input: &[u8]) -> AzResult<String> {
    let limit = current_runtime_limits().max_string_length;
    let output_len = input
        .len()
        .div_ceil(3)
        .checked_mul(4)
        .ok_or(RuntimeError::SizeLimitExceeded { limit })?;
    if output_len > limit {
        return Err(RuntimeError::SizeLimitExceeded { limit });
    }
    let mut output = String::new();
    output
        .try_reserve_exact(output_len)
        .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
    for chunk in input.chunks(3) {
        let b0 = chunk[0] as u32;
        let b1 = if chunk.len() > 1 { chunk[1] as u32 } else { 0 };
        let b2 = if chunk.len() > 2 { chunk[2] as u32 } else { 0 };
        let triple = (b0 << 16) | (b1 << 8) | b2;
        output.push(BASE64_CHARS[((triple >> 18) & 0x3F) as usize] as char);
        output.push(BASE64_CHARS[((triple >> 12) & 0x3F) as usize] as char);
        output.push(if chunk.len() > 1 {
            BASE64_CHARS[((triple >> 6) & 0x3F) as usize] as char
        } else {
            '='
        });
        output.push(if chunk.len() > 2 {
            BASE64_CHARS[(triple & 0x3F) as usize] as char
        } else {
            '='
        });
    }
    Ok(output)
}

fn base64_decode(input: &str) -> Result<Vec<u8>, RuntimeError> {
    let limit = current_runtime_limits().max_string_length;
    if input.len() > limit {
        return Err(RuntimeError::SizeLimitExceeded { limit });
    }
    let mut filtered = Vec::new();
    filtered
        .try_reserve_exact(input.len())
        .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
    filtered.extend(
        input
            .bytes()
            .filter(|byte| !matches!(byte, b'\n' | b'\r' | b' ' | b'\t')),
    );
    if filtered.len() % 4 != 0 {
        return Err(RuntimeError::ValueError {
            msg: "base64 input length must be a multiple of four".into(),
        });
    }
    let output_capacity = (filtered.len() / 4)
        .checked_mul(3)
        .ok_or(RuntimeError::SizeLimitExceeded { limit })?;
    if output_capacity > limit.saturating_add(2) {
        return Err(RuntimeError::SizeLimitExceeded { limit });
    }
    let mut output = Vec::new();
    output
        .try_reserve_exact(output_capacity.min(limit))
        .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;

    let decode = |byte: u8| -> Result<u8, RuntimeError> {
        match byte {
            b'A'..=b'Z' => Ok(byte - b'A'),
            b'a'..=b'z' => Ok(byte - b'a' + 26),
            b'0'..=b'9' => Ok(byte - b'0' + 52),
            b'+' => Ok(62),
            b'/' => Ok(63),
            _ => Err(RuntimeError::ValueError {
                msg: format!("invalid base64 character: {}", byte as char),
            }),
        }
    };

    for (index, chunk) in filtered.as_chunks::<4>().0.iter().enumerate() {
        let final_chunk = index + 1 == filtered.len() / 4;
        let padding = if chunk[3] == b'=' {
            if chunk[2] == b'=' { 2 } else { 1 }
        } else {
            0
        };
        if chunk[0] == b'='
            || chunk[1] == b'='
            || (!final_chunk && padding != 0)
            || (chunk[2] == b'=' && chunk[3] != b'=')
        {
            return Err(RuntimeError::ValueError {
                msg: "invalid base64 padding".into(),
            });
        }

        let first = decode(chunk[0])?;
        let second = decode(chunk[1])?;
        let third = if padding == 2 { 0 } else { decode(chunk[2])? };
        let fourth = if padding != 0 { 0 } else { decode(chunk[3])? };
        if padding == 2 && second & 0x0F != 0 {
            return Err(RuntimeError::ValueError {
                msg: "non-zero unused bits in base64 padding".into(),
            });
        }
        if padding == 1 && third & 0x03 != 0 {
            return Err(RuntimeError::ValueError {
                msg: "non-zero unused bits in base64 padding".into(),
            });
        }

        let triple = ((first as u32) << 18)
            | ((second as u32) << 12)
            | ((third as u32) << 6)
            | fourth as u32;
        output.push((triple >> 16) as u8);
        if padding < 2 {
            output.push((triple >> 8) as u8);
        }
        if padding == 0 {
            output.push(triple as u8);
        }
        if output.len() > limit {
            return Err(RuntimeError::SizeLimitExceeded { limit });
        }
    }
    Ok(output)
}
fn fs_module() -> HashMap<String, Value> {
    let mut m = HashMap::new();

    // Walk a directory recursively, returning a list of file paths
    m.insert(
        "walk".into(),
        native("fs.walk", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            let path = match &args[0] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "fs.walk requires a string path".into(),
                    });
                }
            };
            let limits = current_runtime_limits();
            let mut result = Vec::new();
            fn walk_dir(
                root: &Path,
                result: &mut Vec<Value>,
                limits: &azro_interpreter::RuntimeLimits,
            ) -> Result<(), RuntimeError> {
                let mut pending = vec![root.to_path_buf()];
                while let Some(dir) = pending.pop() {
                    let entries =
                        std::fs::read_dir(&dir).map_err(|e| RuntimeError::OperationFailed {
                            msg: format!("fs.walk: {}", e),
                        })?;
                    for entry in entries {
                        let entry = entry.map_err(|e| RuntimeError::OperationFailed {
                            msg: format!("fs.walk: {}", e),
                        })?;
                        if result.len() >= limits.max_collection_size {
                            return Err(RuntimeError::SizeLimitExceeded {
                                limit: limits.max_collection_size,
                            });
                        }
                        let kind =
                            entry
                                .file_type()
                                .map_err(|e| RuntimeError::OperationFailed {
                                    msg: format!("fs.walk: {}", e),
                                })?;
                        let child = entry.path();
                        result.push(Value::Str(child.to_string_lossy().to_string()));
                        // Do not follow symbolic links: they may lead outside this tree
                        // or point back to an ancestor, causing unbounded recursion.
                        if kind.is_dir() {
                            pending.push(child);
                        }
                    }
                }
                Ok(())
            }
            walk_dir(Path::new(&path), &mut result, &limits)?;
            Ok(Value::List(Rc::new(RefCell::new(result))))
        }),
    );

    // Copy a file
    m.insert(
        "copy".into(),
        native("fs.copy", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            let src = match &args[0] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "fs.copy: src must be a string".into(),
                    });
                }
            };
            let dst = match &args[1] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "fs.copy: dst must be a string".into(),
                    });
                }
            };
            std::fs::copy(&src, &dst).map_err(|e| RuntimeError::OperationFailed {
                msg: format!("fs.copy: {}", e),
            })?;
            Ok(Value::None)
        }),
    );

    // Move/rename a file
    m.insert(
        "move".into(),
        native("fs.move", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            let src = match &args[0] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "fs.move: src must be a string".into(),
                    });
                }
            };
            let dst = match &args[1] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "fs.move: dst must be a string".into(),
                    });
                }
            };
            std::fs::rename(&src, &dst).map_err(|e| RuntimeError::OperationFailed {
                msg: format!("fs.move: {}", e),
            })?;
            Ok(Value::None)
        }),
    );

    // Delete a file
    m.insert(
        "delete".into(),
        native("fs.delete", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            let path = match &args[0] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "fs.delete: path must be a string".into(),
                    });
                }
            };
            std::fs::remove_file(&path).map_err(|e| RuntimeError::OperationFailed {
                msg: format!("fs.delete: {}", e),
            })?;
            Ok(Value::None)
        }),
    );

    // Get file metadata (size, is_dir, is_file, modified)
    m.insert(
        "stat".into(),
        native("fs.stat", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            let path = match &args[0] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "fs.stat: path must be a string".into(),
                    });
                }
            };
            let meta = std::fs::metadata(&path).map_err(|e| RuntimeError::OperationFailed {
                msg: format!("fs.stat: {}", e),
            })?;
            let result: HashMap<OrdKey, Value> = vec![
                (OrdKey::Str("size".into()), Value::Int(meta.len() as i64)),
                (OrdKey::Str("is_dir".into()), Value::Bool(meta.is_dir())),
                (OrdKey::Str("is_file".into()), Value::Bool(meta.is_file())),
                (
                    OrdKey::Str("read_only".into()),
                    Value::Bool(meta.permissions().readonly()),
                ),
            ]
            .into_iter()
            .collect();
            Ok(Value::Dict(Rc::new(RefCell::new(result))))
        }),
    );

    // Create a directory (and parents)
    m.insert(
        "mkdir".into(),
        native("fs.mkdir", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            let path = match &args[0] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "fs.mkdir: path must be a string".into(),
                    });
                }
            };
            std::fs::create_dir_all(&path).map_err(|e| RuntimeError::OperationFailed {
                msg: format!("fs.mkdir: {}", e),
            })?;
            Ok(Value::None)
        }),
    );

    // Remove a directory that is empty. A directory with entries is left
    // untouched and reported as an error, like `os.rmdir`; `fs.rmtree` is the
    // explicit way to remove a directory together with its contents.
    m.insert(
        "rmdir".into(),
        native("fs.rmdir", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            let path = match &args[0] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "fs.rmdir: path must be a string".into(),
                    })
                }
            };
            std::fs::remove_dir(&path).map_err(|e| {
                let msg = if e.kind() == std::io::ErrorKind::DirectoryNotEmpty {
                    format!(
                        "fs.rmdir: directory '{}' is not empty; use fs.rmtree to remove it and its contents",
                        path
                    )
                } else {
                    format!("fs.rmdir: {}", e)
                };
                RuntimeError::OperationFailed { msg }
            })?;
            Ok(Value::None)
        }),
    );

    // Remove a directory together with everything inside it
    m.insert(
        "rmtree".into(),
        native("fs.rmtree", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            let path = match &args[0] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "fs.rmtree: path must be a string".into(),
                    });
                }
            };
            std::fs::remove_dir_all(&path).map_err(|e| RuntimeError::OperationFailed {
                msg: format!("fs.rmtree: {}", e),
            })?;
            Ok(Value::None)
        }),
    );

    m
}

// =========================================================================
// regex — simple pattern matching (no external crate, uses basic string ops)
// =========================================================================
fn regex_module() -> HashMap<String, Value> {
    let mut m = HashMap::new();

    // Check if a string contains a substring (simple "regex" — actually substring match)
    m.insert(
        "contains".into(),
        native("regex.contains", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            let pattern = match &args[0] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "regex.contains: pattern must be a string".into(),
                    });
                }
            };
            let text = match &args[1] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "regex.contains: text must be a string".into(),
                    });
                }
            };
            Ok(Value::Bool(text.contains(&pattern)))
        }),
    );

    // Find the position of a pattern
    m.insert(
        "find".into(),
        native("regex.find", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            let pattern = match &args[0] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "regex.find: pattern must be a string".into(),
                    });
                }
            };
            let text = match &args[1] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "regex.find: text must be a string".into(),
                    });
                }
            };
            let position = text
                .find(&pattern)
                .map(|byte_index| text[..byte_index].chars().count() as i64)
                .unwrap_or(-1);
            Ok(Value::Int(position))
        }),
    );

    // Replace all occurrences
    m.insert(
        "replace".into(),
        native("regex.replace", |args, _| {
            if args.len() != 3 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 3,
                    got: args.len(),
                });
            }
            let pattern = match &args[0] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "regex.replace: pattern must be a string".into(),
                    });
                }
            };
            let replacement = match &args[1] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "regex.replace: replacement must be a string".into(),
                    });
                }
            };
            let text = match &args[2] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "regex.replace: text must be a string".into(),
                    });
                }
            };
            Ok(Value::Str(bounded_replace(&text, &pattern, &replacement)?))
        }),
    );

    // Split by pattern
    m.insert(
        "split".into(),
        native("regex.split", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            let pattern = match &args[0] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "regex.split: pattern must be a string".into(),
                    });
                }
            };
            let text = match &args[1] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "regex.split: text must be a string".into(),
                    });
                }
            };
            let limit = current_runtime_limits().max_collection_size;
            let mut parts = Vec::new();
            for part in text.split(&pattern) {
                if parts.len() >= limit {
                    return Err(RuntimeError::SizeLimitExceeded { limit });
                }
                parts
                    .try_reserve(1)
                    .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
                parts.push(Value::Str(part.to_string()));
            }
            Ok(Value::List(Rc::new(RefCell::new(parts))))
        }),
    );

    // Count occurrences
    m.insert(
        "count".into(),
        native("regex.count", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            let pattern = match &args[0] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "regex.count: pattern must be a string".into(),
                    });
                }
            };
            let text = match &args[1] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "regex.count: text must be a string".into(),
                    });
                }
            };
            Ok(Value::Int(text.matches(&pattern).count() as i64))
        }),
    );

    // Starts with
    m.insert(
        "starts_with".into(),
        native("regex.starts_with", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            let pattern = match &args[0] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "regex.starts_with: pattern must be a string".into(),
                    });
                }
            };
            let text = match &args[1] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "regex.starts_with: text must be a string".into(),
                    });
                }
            };
            Ok(Value::Bool(text.starts_with(&pattern)))
        }),
    );

    // Ends with
    m.insert(
        "ends_with".into(),
        native("regex.ends_with", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            let pattern = match &args[0] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "regex.ends_with: pattern must be a string".into(),
                    });
                }
            };
            let text = match &args[1] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "regex.ends_with: text must be a string".into(),
                    });
                }
            };
            Ok(Value::Bool(text.ends_with(&pattern)))
        }),
    );

    m
}

// =========================================================================
// terminal — terminal control (colors, cursor, clear)
// =========================================================================
#[cfg(windows)]
fn enable_windows_virtual_terminal() -> bool {
    use windows_sys::Win32::System::Console::{
        ENABLE_PROCESSED_OUTPUT, ENABLE_VIRTUAL_TERMINAL_PROCESSING, GetConsoleMode, GetStdHandle,
        STD_OUTPUT_HANDLE, SetConsoleMode,
    };

    unsafe {
        let handle = GetStdHandle(STD_OUTPUT_HANDLE);
        if handle.is_null() || handle as isize == -1 {
            return false;
        }
        let mut mode = 0u32;
        if GetConsoleMode(handle, &mut mode) == 0 {
            return false;
        }
        if mode & ENABLE_VIRTUAL_TERMINAL_PROCESSING != 0 {
            return true;
        }
        SetConsoleMode(
            handle,
            mode | ENABLE_PROCESSED_OUTPUT | ENABLE_VIRTUAL_TERMINAL_PROCESSING,
        ) != 0
    }
}

#[cfg(not(windows))]
fn enable_windows_virtual_terminal() -> bool {
    true
}

fn terminal_supports_color() -> bool {
    if std::env::var_os("NO_COLOR").is_some() {
        return false;
    }
    if let Ok(force) = std::env::var("FORCE_COLOR") {
        if force == "0" || force.eq_ignore_ascii_case("false") {
            return false;
        }
        // Even when forced, enable Windows VT processing on a real console.
        // For redirected output, FORCE_COLOR intentionally permits ANSI codes.
        return if std::io::stdout().is_terminal() {
            enable_windows_virtual_terminal()
        } else {
            true
        };
    }
    if std::env::var("TERM").is_ok_and(|term| term.eq_ignore_ascii_case("dumb")) {
        return false;
    }
    if !std::io::stdout().is_terminal() {
        return false;
    }
    enable_windows_virtual_terminal()
}

fn terminal_can_control_screen() -> bool {
    std::io::stdout().is_terminal() && enable_windows_virtual_terminal()
}

fn terminal_module() -> HashMap<String, Value> {
    let mut m = HashMap::new();

    // Print colored text
    m.insert(
        "color".into(),
        native("terminal.color", |args, _| {
            if args.len() < 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            let color = match &args[0] {
                Value::Str(s) => s.as_str(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "terminal.color: color must be a string".into(),
                    });
                }
            };
            let text = match &args[1] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "terminal.color: text must be a string".into(),
                    });
                }
            };
            if !terminal_supports_color() {
                return Ok(Value::Str(text));
            }
            let code = match color {
                "red" => "\x1b[31m",
                "green" => "\x1b[32m",
                "yellow" => "\x1b[33m",
                "blue" => "\x1b[34m",
                "magenta" => "\x1b[35m",
                "cyan" => "\x1b[36m",
                "white" => "\x1b[37m",
                "bright_red" => "\x1b[91m",
                "bright_green" => "\x1b[92m",
                "bright_yellow" => "\x1b[93m",
                "bright_blue" => "\x1b[94m",
                "bright_cyan" => "\x1b[96m",
                _ => "\x1b[0m",
            };
            Ok(Value::Str(format!("{}{}\x1b[0m", code, text)))
        }),
    );

    // Clear the terminal
    m.insert(
        "clear".into(),
        native("terminal.clear", |_, _| {
            if terminal_can_control_screen() {
                print!("\x1b[2J\x1b[H");
                let _ = std::io::stdout().flush();
            }
            Ok(Value::None)
        }),
    );

    // Move cursor to position
    m.insert(
        "cursor".into(),
        native("terminal.cursor", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            let row = as_int(&args[0])?;
            let col = as_int(&args[1])?;
            if terminal_can_control_screen() {
                print!("\x1b[{};{}H", row, col);
                let _ = std::io::stdout().flush();
            }
            Ok(Value::None)
        }),
    );

    // Get terminal width (best effort)
    m.insert(
        "width".into(),
        native("terminal.width", |_, _| Ok(Value::Int(80))),
    );

    // Get terminal height (best effort)
    m.insert(
        "height".into(),
        native("terminal.height", |_, _| Ok(Value::Int(24))),
    );

    m.insert(
        "supports_color".into(),
        native("terminal.supports_color", |_, _| {
            Ok(Value::Bool(terminal_supports_color()))
        }),
    );

    // Bold text
    m.insert(
        "bold".into(),
        native("terminal.bold", |args, _| {
            if args.is_empty() {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: 0,
                });
            }
            let text = match &args[0] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "terminal.bold: text must be a string".into(),
                    });
                }
            };
            if terminal_supports_color() {
                Ok(Value::Str(format!("\x1b[1m{}\x1b[0m", text)))
            } else {
                Ok(Value::Str(text))
            }
        }),
    );

    // Dim text
    m.insert(
        "dim".into(),
        native("terminal.dim", |args, _| {
            if args.is_empty() {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: 0,
                });
            }
            let text = match &args[0] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "terminal.dim: text must be a string".into(),
                    });
                }
            };
            if terminal_supports_color() {
                Ok(Value::Str(format!("\x1b[2m{}\x1b[0m", text)))
            } else {
                Ok(Value::Str(text))
            }
        }),
    );

    m
}

// =========================================================================
// process — run external commands and get output
// =========================================================================
fn terminate_process_group(child: &mut std::process::Child) {
    #[cfg(unix)]
    {
        if let Ok(group) = libc::pid_t::try_from(child.id()) {
            // SAFETY: process.run creates the child in a fresh process group;
            // the negative PID therefore targets only that command group.
            unsafe {
                let _ = libc::kill(-group, libc::SIGKILL);
            }
        }
    }
    let _ = child.kill();
    let _ = child.wait();
}

/// Longest time output is still collected after the command has exited or
/// was killed. A background descendant that inherited the output pipes can
/// keep them open indefinitely; the command's own output is normally already
/// in the pipes or the channel when the command exits.
const OUTPUT_DRAIN_TIME: Duration = Duration::from_secs(1);

/// Longest time a pipe reader may take to confirm that it has stopped.
const READER_STOP_WAIT: Duration = Duration::from_millis(500);

/// One chunk read from a pipe at a time.
const PIPE_CHUNK_SIZE: usize = 8 * 1024;

/// What a pipe reader reports to the thread that runs the command.
#[derive(Debug)]
enum PipeEvent {
    /// Bytes read from the pipe.
    Data(Vec<u8>),
    /// The reader stopped: end of the pipe, the output limit, or a read error.
    Finished(Result<(), String>),
}

/// Output collected from one pipe while the command runs.
struct PipeOutput {
    name: &'static str,
    bytes: Vec<u8>,
    limit: usize,
    outcome: Option<Result<(), String>>,
}

impl PipeOutput {
    fn new(name: &'static str, limit: usize) -> Self {
        Self {
            name,
            bytes: Vec::new(),
            limit,
            outcome: None,
        }
    }

    /// Take the events that arrive within `max_wait`. Returns early when the
    /// reader reports that it has finished.
    fn collect(&mut self, events: &mpsc::Receiver<PipeEvent>, max_wait: Duration) {
        let deadline = Instant::now() + max_wait;
        loop {
            let wait = deadline.saturating_duration_since(Instant::now());
            match events.recv_timeout(wait) {
                Ok(PipeEvent::Data(data)) => self.bytes.extend_from_slice(&data),
                Ok(PipeEvent::Finished(outcome)) => {
                    self.outcome = Some(outcome);
                    return;
                }
                Err(RecvTimeoutError::Timeout) => return,
                Err(RecvTimeoutError::Disconnected) => {
                    // Every reader sends `Finished` before it returns, so a
                    // closed channel without that event means it panicked.
                    self.outcome
                        .get_or_insert_with(|| Err("reader thread exited without a result".into()));
                    return;
                }
            }
        }
    }

    fn is_finished(&self) -> bool {
        self.outcome.is_some()
    }

    /// Turn the collected output into the value the caller receives. Output of
    /// a reader that was stopped before the end of the pipe is returned as it
    /// was collected up to that point.
    fn finish(self) -> AzResult<Vec<u8>> {
        if let Some(Err(message)) = &self.outcome {
            return Err(RuntimeError::OperationFailed {
                msg: format!("process.run {}: {}", self.name, message),
            });
        }
        if self.bytes.len() > self.limit {
            return Err(RuntimeError::SizeLimitExceeded { limit: self.limit });
        }
        Ok(self.bytes)
    }
}

/// Read `reader` until the pipe ends, the output limit is reached or `stop`
/// is set, forwarding the bytes in chunks so the collecting thread never
/// waits on the pipe itself.
///
/// On Unix the pipe is in non-blocking mode (see `set_pipe_nonblocking`), so
/// this thread reaches the `stop` check at least every few milliseconds even
/// while a descendant keeps the pipe open without writing.
fn forward_pipe_output<R: Read + Send + 'static>(
    reader: R,
    limit: usize,
    events: mpsc::Sender<PipeEvent>,
    stop: Arc<AtomicBool>,
) {
    let mut stream = reader.take(limit.saturating_add(1) as u64);
    let mut buffer = [0u8; PIPE_CHUNK_SIZE];
    let outcome = loop {
        if stop.load(Ordering::Acquire) {
            break Ok(());
        }
        match stream.read(&mut buffer) {
            Ok(0) => break Ok(()),
            Ok(count) => {
                // A send on this channel never blocks. A send error means the
                // collecting side is gone, so there is nothing left to do.
                if events
                    .send(PipeEvent::Data(buffer[..count].to_vec()))
                    .is_err()
                {
                    break Ok(());
                }
            }
            Err(error) if error.kind() == std::io::ErrorKind::Interrupted => continue,
            Err(error) if error.kind() == std::io::ErrorKind::WouldBlock => {
                std::thread::sleep(Duration::from_millis(10));
            }
            Err(error) => break Err(error.to_string()),
        }
    };
    let _ = events.send(PipeEvent::Finished(outcome));
}

/// Put the read end of a child pipe into non-blocking mode.
#[cfg(unix)]
fn set_pipe_nonblocking(pipe: &impl std::os::unix::io::AsRawFd) -> std::io::Result<()> {
    // SAFETY: `fcntl` is called only with a descriptor that is open, and the
    // flags of the read end are changed for this process alone; the child's
    // write end is a separate open file description and is not affected.
    unsafe {
        let descriptor = pipe.as_raw_fd();
        let flags = libc::fcntl(descriptor, libc::F_GETFL);
        if flags < 0 {
            return Err(std::io::Error::last_os_error());
        }
        if libc::fcntl(descriptor, libc::F_SETFL, flags | libc::O_NONBLOCK) < 0 {
            return Err(std::io::Error::last_os_error());
        }
    }
    Ok(())
}

/// Start a pipe reader. The thread ends on its own when the pipe closes; when
/// the pipe stays open it ends after `stop` is set.
fn spawn_pipe_reader<R: Read + Send + 'static>(
    name: &'static str,
    reader: R,
    limit: usize,
    events: mpsc::Sender<PipeEvent>,
    stop: Arc<AtomicBool>,
) -> Result<std::thread::JoinHandle<()>, RuntimeError> {
    std::thread::Builder::new()
        .name(format!("azro-process-{name}"))
        .spawn(move || forward_pipe_output(reader, limit, events, stop))
        .map_err(|error| RuntimeError::OperationFailed {
            msg: format!("process.run: cannot start the {name} reader: {}", error),
        })
}

fn run_command_bounded(command: &str) -> AzResult<Value> {
    use std::process::Stdio;

    let limits = current_runtime_limits();
    if command.len() > limits.max_string_length {
        return Err(RuntimeError::SizeLimitExceeded {
            limit: limits.max_string_length,
        });
    }

    #[cfg(windows)]
    let mut process = {
        let mut command_process = std::process::Command::new("cmd.exe");
        command_process.args(["/D", "/S", "/C", command]);
        command_process
    };
    #[cfg(not(windows))]
    let mut process = {
        let mut command_process = std::process::Command::new("sh");
        command_process.args(["-c", command]);
        command_process
    };
    process.stdout(Stdio::piped()).stderr(Stdio::piped());
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        process.process_group(0);
    }
    let mut child = process
        .spawn()
        .map_err(|error| RuntimeError::OperationFailed {
            msg: format!("process.run: {}", error),
        })?;

    let stdout = child
        .stdout
        .take()
        .ok_or_else(|| RuntimeError::OperationFailed {
            msg: "process.run: stdout pipe was not created".into(),
        })?;
    let stderr = child
        .stderr
        .take()
        .ok_or_else(|| RuntimeError::OperationFailed {
            msg: "process.run: stderr pipe was not created".into(),
        })?;
    let output_limit = limits.max_string_length;

    // The pipe readers must be able to stop on request, because the pipes can
    // stay open after the command has exited.
    #[cfg(unix)]
    if let Err(error) = set_pipe_nonblocking(&stdout) {
        terminate_process_group(&mut child);
        return Err(RuntimeError::OperationFailed {
            msg: format!("process.run: cannot prepare the stdout pipe: {}", error),
        });
    }
    #[cfg(unix)]
    if let Err(error) = set_pipe_nonblocking(&stderr) {
        terminate_process_group(&mut child);
        return Err(RuntimeError::OperationFailed {
            msg: format!("process.run: cannot prepare the stderr pipe: {}", error),
        });
    }

    let (stdout_events, stdout_receiver) = mpsc::channel();
    let stdout_stop = Arc::new(AtomicBool::new(false));
    let stdout_reader = spawn_pipe_reader(
        "stdout",
        stdout,
        output_limit,
        stdout_events,
        stdout_stop.clone(),
    )?;
    let (stderr_events, stderr_receiver) = mpsc::channel();
    let stderr_stop = Arc::new(AtomicBool::new(false));
    let stderr_reader = match spawn_pipe_reader(
        "stderr",
        stderr,
        output_limit,
        stderr_events,
        stderr_stop.clone(),
    ) {
        Ok(reader) => reader,
        Err(error) => {
            // The command is still running: stop it and the reader that
            // was already started before reporting the failure.
            terminate_process_group(&mut child);
            stdout_stop.store(true, Ordering::Release);
            return Err(error);
        }
    };

    let started = Instant::now();
    let timeout = Duration::from_secs(15);
    let mut stdout_output = PipeOutput::new("stdout", output_limit);
    let mut stderr_output = PipeOutput::new("stderr", output_limit);
    let status = loop {
        // Output is collected here, in small chunks, instead of being read
        // by threads whose completion would have to be awaited.
        stdout_output.collect(&stdout_receiver, Duration::ZERO);
        stderr_output.collect(&stderr_receiver, Duration::ZERO);
        match child.try_wait() {
            Ok(Some(status)) => {
                // A shell may exit while background descendants still hold the
                // output pipes open. Do not let those descendants outlive run().
                terminate_process_group(&mut child);
                break Some(status);
            }
            Ok(None) if started.elapsed() < timeout => {
                std::thread::sleep(Duration::from_millis(10));
            }
            Ok(None) => {
                terminate_process_group(&mut child);
                break None;
            }
            Err(error) => {
                terminate_process_group(&mut child);
                stdout_stop.store(true, Ordering::Release);
                stderr_stop.store(true, Ordering::Release);
                return Err(RuntimeError::OperationFailed {
                    msg: format!("process.run: failed to wait for child: {}", error),
                });
            }
        }
    };

    // The command has exited or was killed. Output that is still in the pipes
    // is collected for a short time only: a descendant outside the process
    // group (for example one started with `setsid`) may hold the pipes open
    // forever, and waiting for the end of the pipe would never return.
    let drain_deadline = Instant::now() + OUTPUT_DRAIN_TIME;
    while !stdout_output.is_finished() || !stderr_output.is_finished() {
        let remaining = drain_deadline.saturating_duration_since(Instant::now());
        if remaining.is_zero() {
            break;
        }
        // Short slices keep one stream from using up the time of the other.
        let slice = remaining.min(Duration::from_millis(20));
        if !stdout_output.is_finished() {
            stdout_output.collect(&stdout_receiver, slice);
        }
        if !stderr_output.is_finished() {
            stderr_output.collect(&stderr_receiver, slice);
        }
    }

    // Tell the readers to stop. A reader that has really stopped reports back
    // at once; one that does not is not waited for.
    stdout_stop.store(true, Ordering::Release);
    stderr_stop.store(true, Ordering::Release);
    if !stdout_output.is_finished() {
        stdout_output.collect(&stdout_receiver, READER_STOP_WAIT);
    }
    if !stderr_output.is_finished() {
        stderr_output.collect(&stderr_receiver, READER_STOP_WAIT);
    }
    if stdout_output.is_finished() {
        let _ = stdout_reader.join();
    }
    if stderr_output.is_finished() {
        let _ = stderr_reader.join();
    }

    let stdout = stdout_output.finish()?;
    let stderr = stderr_output.finish()?;

    let status = status.ok_or_else(|| RuntimeError::OperationFailed {
        msg: format!(
            "process.run exceeded the {} second timeout",
            timeout.as_secs()
        ),
    })?;
    let stdout = String::from_utf8_lossy(&stdout).into_owned();
    let stderr = String::from_utf8_lossy(&stderr).into_owned();
    let mut result = HashMap::new();
    result.insert(OrdKey::Str("stdout".into()), Value::Str(stdout));
    result.insert(OrdKey::Str("stderr".into()), Value::Str(stderr));
    result.insert(
        OrdKey::Str("exit_code".into()),
        Value::Int(status.code().unwrap_or(-1) as i64),
    );
    result.insert(OrdKey::Str("success".into()), Value::Bool(status.success()));
    Ok(Value::Dict(Rc::new(RefCell::new(result))))
}

fn process_module() -> HashMap<String, Value> {
    let mut m = HashMap::new();

    // Run a command and return stdout
    m.insert(
        "run".into(),
        native("process.run", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            let command = match &args[0] {
                Value::Str(value) => value,
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "process.run: command must be a string".into(),
                    });
                }
            };
            run_command_bounded(command)
        }),
    );

    // Get process ID
    m.insert(
        "pid".into(),
        native("process.pid", |_, _| {
            Ok(Value::Int(std::process::id() as i64))
        }),
    );

    // Exit the process
    m.insert(
        "exit".into(),
        native("process.exit", |args, _| {
            if args.len() > 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            let code = if args.is_empty() {
                0
            } else {
                i32::try_from(as_int(&args[0])?).map_err(|_| RuntimeError::ValueError {
                    msg: "process.exit code must fit in a signed 32-bit integer".into(),
                })?
            };
            Err(RuntimeError::ProcessExit { code })
        }),
    );

    // Get environment variable
    m.insert(
        "env".into(),
        native("process.env", |args, _| {
            if args.is_empty() {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: 0,
                });
            }
            let key = match &args[0] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "process.env: key must be a string".into(),
                    });
                }
            };
            match std::env::var(&key) {
                Ok(val) => Ok(Value::Str(val)),
                Err(_) => Ok(Value::None),
            }
        }),
    );

    m
}

// =========================================================================
// env — environment variable management
// =========================================================================
// Convert only Unicode environment entries to Azro strings. std::env::vars()
// panics when the host process contains a non-Unicode key or value; vars_os()
// lets the language expose representable entries without crashing the runtime.
fn unicode_environment_from<I>(entries: I) -> HashMap<OrdKey, Value>
where
    I: IntoIterator<Item = (std::ffi::OsString, std::ffi::OsString)>,
{
    entries
        .into_iter()
        .filter_map(|(key, value)| {
            let key = key.into_string().ok()?;
            let value = value.into_string().ok()?;
            Some((OrdKey::Str(key), Value::Str(value)))
        })
        .collect()
}

fn unicode_environment() -> HashMap<OrdKey, Value> {
    unicode_environment_from(std::env::vars_os())
}

/// Check a key/value pair before it is passed to `std::env::set_var`.
///
/// `std::env::set_var` panics on an empty key, on a key that contains `=` or
/// NUL, and on a value that contains NUL. A panic is not an Azro error: it ends
/// the script with a Rust message and `try/catch` cannot handle it. The same
/// rules are applied here so the script receives a `ValueError` instead.
fn validate_env_entry(key: &str, value: &str) -> AzResult<()> {
    let invalid = |message: &str| {
        Err(RuntimeError::ValueError {
            msg: message.into(),
        })
    };
    if key.is_empty() {
        return invalid("env.set: key must not be empty");
    }
    if key.contains('=') {
        return invalid("env.set: key must not contain '='");
    }
    if key.contains('\0') {
        return invalid("env.set: key must not contain a NUL byte");
    }
    if value.contains('\0') {
        return invalid("env.set: value must not contain a NUL byte");
    }
    Ok(())
}

fn env_module() -> HashMap<String, Value> {
    let mut m = HashMap::new();

    // Get an environment variable
    m.insert(
        "get".into(),
        native("env.get", |args, _| {
            if args.is_empty() {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: 0,
                });
            }
            let key = match &args[0] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "env.get: key must be a string".into(),
                    });
                }
            };
            match std::env::var(&key) {
                Ok(val) => Ok(Value::Str(val)),
                Err(_) => Ok(Value::None),
            }
        }),
    );

    // Set an environment variable
    m.insert(
        "set".into(),
        native("env.set", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            let key = match &args[0] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "env.set: key must be a string".into(),
                    });
                }
            };
            let val = match &args[1] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "env.set: value must be a string".into(),
                    });
                }
            };
            validate_env_entry(&key, &val)?;
            // SAFETY: the key and the value were validated above, so they form a
            // valid pair. Nothing else reads or writes the environment while Azro
            // code runs: the main thread waits for the evaluation result, package
            // commands never overlap with evaluation, and the pipe readers of
            // process.run only read their pipes.
            unsafe { std::env::set_var(&key, &val) };
            Ok(Value::None)
        }),
    );

    // List all environment variables
    m.insert(
        "list".into(),
        native("env.list", |_, _| {
            Ok(Value::Dict(Rc::new(RefCell::new(unicode_environment()))))
        }),
    );

    // Check if an environment variable exists
    m.insert(
        "has".into(),
        native("env.has", |args, _| {
            if args.is_empty() {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: 0,
                });
            }
            let key = match &args[0] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "env.has: key must be a string".into(),
                    });
                }
            };
            Ok(Value::Bool(std::env::var(&key).is_ok()))
        }),
    );

    m
}

// =========================================================================
// set — a simple set data structure (unique elements)
// =========================================================================
fn clone_set_items(list: &Rc<RefCell<Vec<Value>>>, operation: &str) -> AzResult<Vec<Value>> {
    let values = try_borrow_list_ref(list, operation)?;
    let limit = current_runtime_limits().max_collection_size;
    if values.len() > limit {
        return Err(RuntimeError::SizeLimitExceeded { limit });
    }
    let mut copy = Vec::new();
    copy.try_reserve_exact(values.len())
        .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
    copy.extend(values.iter().cloned());
    Ok(copy)
}

fn set_module() -> HashMap<String, Value> {
    let mut m = HashMap::new();

    m.insert(
        "new".into(),
        native("set.new", |args, _| {
            if args.len() > 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            let limit = current_runtime_limits().max_collection_size;
            let items = if args.is_empty() {
                Vec::new()
            } else {
                match &args[0] {
                    Value::List(list) => clone_set_items(list, "set.new")?,
                    value => vec![value.clone()],
                }
            };
            if items.len() > limit {
                return Err(RuntimeError::SizeLimitExceeded { limit });
            }
            let mut seen = HashSet::new();
            seen.try_reserve(items.len())
                .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
            let mut result = Vec::new();
            result
                .try_reserve_exact(items.len())
                .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
            for item in items {
                if seen.insert(format!("{}", item)) {
                    result.push(item);
                }
            }
            Ok(Value::List(Rc::new(RefCell::new(result))))
        }),
    );

    m.insert(
        "add".into(),
        native("set.add", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            let mut set = match &args[0] {
                Value::List(list) => clone_set_items(list, "set.add")?,
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "set.add: first arg must be a list".into(),
                    });
                }
            };
            let item = args[1].clone();
            let key = format!("{}", item);
            if !set.iter().any(|value| format!("{}", value) == key) {
                let limit = current_runtime_limits().max_collection_size;
                if set.len() >= limit {
                    return Err(RuntimeError::SizeLimitExceeded { limit });
                }
                set.try_reserve(1)
                    .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
                set.push(item);
            }
            Ok(Value::List(Rc::new(RefCell::new(set))))
        }),
    );

    m.insert(
        "remove".into(),
        native("set.remove", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            let mut set = match &args[0] {
                Value::List(list) => clone_set_items(list, "set.remove")?,
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "set.remove: first arg must be a list".into(),
                    });
                }
            };
            let key = format!("{}", args[1]);
            set.retain(|value| format!("{}", value) != key);
            Ok(Value::List(Rc::new(RefCell::new(set))))
        }),
    );

    m.insert(
        "has".into(),
        native("set.has", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            let set = match &args[0] {
                Value::List(list) => clone_set_items(list, "set.has")?,
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "set.has: first arg must be a list".into(),
                    });
                }
            };
            let key = format!("{}", args[1]);
            Ok(Value::Bool(
                set.iter().any(|value| format!("{}", value) == key),
            ))
        }),
    );

    m.insert(
        "union".into(),
        native("set.union", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            let a = match &args[0] {
                Value::List(list) => clone_set_items(list, "set.union (left)")?,
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "set.union: first arg must be a list".into(),
                    });
                }
            };
            let b = match &args[1] {
                Value::List(list) => clone_set_items(list, "set.union (right)")?,
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "set.union: second arg must be a list".into(),
                    });
                }
            };
            let limit = current_runtime_limits().max_collection_size;
            let mut result = Vec::new();
            result
                .try_reserve_exact(a.len().min(limit))
                .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
            let mut seen = HashSet::new();
            seen.try_reserve(a.len().min(limit))
                .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
            for item in a {
                if seen.insert(format!("{}", item)) {
                    result.push(item);
                }
            }
            for item in b {
                if seen.insert(format!("{}", item)) {
                    if result.len() >= limit {
                        return Err(RuntimeError::SizeLimitExceeded { limit });
                    }
                    result
                        .try_reserve(1)
                        .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
                    result.push(item);
                }
            }
            Ok(Value::List(Rc::new(RefCell::new(result))))
        }),
    );

    m.insert(
        "intersect".into(),
        native("set.intersect", |args, _| {
            if args.len() != 2 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 2,
                    got: args.len(),
                });
            }
            let a = match &args[0] {
                Value::List(list) => clone_set_items(list, "set.intersect (left)")?,
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "set.intersect: first arg must be a list".into(),
                    });
                }
            };
            let b = match &args[1] {
                Value::List(list) => clone_set_items(list, "set.intersect (right)")?,
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "set.intersect: second arg must be a list".into(),
                    });
                }
            };
            let limit = current_runtime_limits().max_collection_size;
            let mut b_keys = HashSet::new();
            b_keys
                .try_reserve(b.len())
                .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
            for value in &b {
                b_keys.insert(format!("{}", value));
            }
            let mut result = Vec::new();
            result
                .try_reserve_exact(a.len().min(limit))
                .map_err(|_| RuntimeError::SizeLimitExceeded { limit })?;
            for value in a {
                if b_keys.contains(&format!("{}", value)) {
                    result.push(value);
                }
            }
            Ok(Value::List(Rc::new(RefCell::new(result))))
        }),
    );

    m.insert(
        "size".into(),
        native("set.size", |args, _| {
            if args.len() != 1 {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: args.len(),
                });
            }
            match &args[0] {
                Value::List(list) => {
                    let values = try_borrow_list_ref(list, "set.size")?;
                    let size = i64::try_from(values.len()).map_err(|_| {
                        RuntimeError::SizeLimitExceeded {
                            limit: current_runtime_limits().max_collection_size,
                        }
                    })?;
                    Ok(Value::Int(size))
                }
                _ => Err(RuntimeError::TypeError {
                    msg: "set.size: arg must be a list".into(),
                }),
            }
        }),
    );

    m
}

// =========================================================================
// base64 — base64 encoding/decoding (standalone, no external dependency)
// =========================================================================
fn base64_module() -> HashMap<String, Value> {
    let mut m = HashMap::new();

    // Encode a string to base64
    m.insert(
        "encode".into(),
        native("base64.encode", |args, _| {
            if args.is_empty() {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: 0,
                });
            }
            let s = match &args[0] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "base64.encode: input must be a string".into(),
                    });
                }
            };
            Ok(Value::Str(base64_encode(s.as_bytes())?))
        }),
    );

    // Decode base64 to a string
    m.insert(
        "decode".into(),
        native("base64.decode", |args, _| {
            if args.is_empty() {
                return Err(RuntimeError::WrongArgCount {
                    expected: 1,
                    got: 0,
                });
            }
            let s = match &args[0] {
                Value::Str(s) => s.clone(),
                _ => {
                    return Err(RuntimeError::TypeError {
                        msg: "base64.decode: input must be a string".into(),
                    });
                }
            };
            let bytes = base64_decode(&s)?;
            let decoded = String::from_utf8(bytes).map_err(|error| RuntimeError::ValueError {
                msg: format!("base64 data is not valid UTF-8: {}", error),
            })?;
            Ok(Value::Str(decoded))
        }),
    );

    m
}

// =========================================================================
// uuid — generate unique identifiers (no external crate; random bits come from
// operating-system entropy)
// =========================================================================
fn uuid_module() -> HashMap<String, Value> {
    let mut m = HashMap::new();

    // Generate a v4 UUID string. All 122 random bits come from operating-system
    // entropy, so an identifier cannot be derived from the time it was created.
    m.insert(
        "v4".into(),
        native("uuid.v4", |_, _| {
            let a = os_entropy_u64()?;
            let b = os_entropy_u64()?;
            let c = os_entropy_u64()?;
            Ok(Value::Str(format!(
                "{:08x}-{:04x}-{:04x}-{:04x}-{:012x}",
                a as u32,
                (b >> 48) as u16,
                (b >> 32) as u16 & 0x0FFF | 0x4000, // version 4
                (c >> 48) as u16 & 0x3FFF | 0x8000, // variant
                c & 0xFFFFFFFFFFFF
            )))
        }),
    );

    // Generate a v7 UUID — time-ordered, embeds Unix timestamp in milliseconds
    // Format: {unix_ms (48 bits)}-{version 7 (4 bits)}-{rand_a (12 bits)}-{variant (2 bits)}-{rand_b (62 bits)}
    // The random bits come from operating-system entropy. With 74 of them, two
    // identifiers created in the same millisecond collide with negligible
    // probability, so no counter is needed.
    m.insert(
        "v7".into(),
        native("uuid.v7", |_, _| {
            let now_ms = SystemTime::now()
                .duration_since(UNIX_EPOCH)
                .map(|d| d.as_millis() as u64)
                .unwrap_or(0);

            let first = os_entropy_u64()?;
            let second = os_entropy_u64()?;
            let rand_a = first & 0x0FFF;
            let rand_b_hi = (second >> 48) & 0x3FFF;
            let rand_b_lo = second & 0xFFFFFFFFFFFF;

            Ok(Value::Str(format!(
                "{:08x}-{:04x}-{:04x}-{:04x}-{:012x}",
                (now_ms >> 16) as u32,
                (now_ms & 0xFFFF) as u16,
                0x7000 | (rand_a as u16),
                0x8000 | (rand_b_hi as u16),
                rand_b_lo
            )))
        }),
    );

    // Generate a short UUID (8 hex characters from operating-system entropy)
    m.insert(
        "short".into(),
        native("uuid.short", |_, _| {
            Ok(Value::Str(format!("{:08x}", os_entropy_u64()? as u32)))
        }),
    );

    // Generate a numeric ID (monotonic-ish)
    let counter = Rc::new(Cell::new(0u64));
    let counter_clone = counter.clone();
    m.insert(
        "numeric".into(),
        native("uuid.numeric", move |_, _| {
            let n = counter_clone.get();
            counter_clone.set(n + 1);
            Ok(Value::Int(
                n as i64
                    + SystemTime::now()
                        .duration_since(UNIX_EPOCH)
                        .map(|d| d.as_millis() as i64)
                        .unwrap_or(0),
            ))
        }),
    );

    m
}

#[cfg(test)]
mod json_hardening_regression_tests {
    use super::{Value, json_loads};

    #[test]
    fn rejects_trailing_data_commas_and_invalid_json_numbers() {
        for source in [
            "true false",
            "[01]",
            "[1.]",
            "[.1]",
            "[1e]",
            "[-]",
            "[+1]",
            "[1,]",
            "{\"a\":1,}",
        ] {
            assert!(json_loads(source).is_err(), "{source}");
        }
    }

    #[test]
    fn rejects_unescaped_control_characters_and_lone_surrogates() {
        assert!(json_loads("\"line\nfeed\"").is_err());
        assert!(json_loads("\"\\uD800\"").is_err());
        assert!(json_loads("\"\\uDC00\"").is_err());
    }

    #[test]
    fn decodes_surrogate_pairs_as_unicode_scalars() {
        assert!(
            matches!(json_loads("\"\\uD83D\\uDE00\"").unwrap(), Value::Str(value) if value == "😀")
        );
    }

    #[test]
    fn rejects_deeply_nested_json_without_overflowing_the_stack() {
        let source = format!("{}0{}", "[".repeat(300), "]".repeat(300));
        assert!(json_loads(&source).is_err());
    }

    #[test]
    fn rejects_json_collections_over_runtime_limits() {
        let source = format!(
            "[{}]",
            (0..1_000_001).map(|_| "0").collect::<Vec<_>>().join(",")
        );
        let error = json_loads(&source)
            .err()
            .expect("oversized JSON must be rejected");
        assert!(matches!(
            error,
            super::RuntimeError::SizeLimitExceeded { .. }
        ));
    }
}

#[cfg(test)]
mod stdlib_iteration_regression_tests {
    use super::{iter_to_vec, values_equal};
    use azro_interpreter::{OrdKey, Value};
    use std::cell::RefCell;
    use std::collections::HashMap;
    use std::rc::Rc;

    #[test]
    fn stdlib_iteration_handles_borrow_conflicts_without_panicking() {
        let list = Rc::new(RefCell::new(vec![Value::Int(1)]));
        let _guard = list.borrow_mut();
        assert!(iter_to_vec(&Value::List(list.clone())).is_err());

        let dict = Rc::new(RefCell::new(HashMap::new()));
        let _dict_guard = dict.borrow_mut();
        assert!(iter_to_vec(&Value::Dict(dict.clone())).is_err());
    }

    #[test]
    fn stdlib_equality_uses_cycle_safe_interpreter_semantics() {
        let left = Rc::new(RefCell::new(HashMap::new()));
        left.borrow_mut()
            .insert(OrdKey::Str("self".into()), Value::Dict(left.clone()));
        let right = Rc::new(RefCell::new(HashMap::new()));
        right
            .borrow_mut()
            .insert(OrdKey::Str("self".into()), Value::Dict(right.clone()));
        assert!(values_equal(&Value::Dict(left), &Value::Dict(right)));
    }
}

#[cfg(test)]
mod string_resource_regression_tests {
    use super::{bounded_join, bounded_repeat, bounded_replace};

    #[test]
    fn string_find_and_transform_helpers_preserve_character_semantics() {
        assert_eq!(
            "é猫x".find("x").map(|byte| "é猫x"[..byte].chars().count()),
            Some(2)
        );
        assert_eq!(bounded_replace("aaa", "a", "x").unwrap(), "xxx");
        assert_eq!(bounded_join("-", &["a".into(), "b".into()]).unwrap(), "a-b");
    }

    #[test]
    fn bounded_split_stops_before_collecting_past_the_item_limit() {
        assert!(
            super::bounded_split_parts(["a".to_string(), "b".to_string(), "c".to_string()], 2)
                .is_err()
        );
        assert_eq!(
            super::bounded_split_parts(["a".to_string(), "b".to_string()], 2)
                .unwrap()
                .len(),
            2
        );
    }

    #[test]
    fn empty_string_repeat_does_not_loop_for_huge_counts() {
        assert_eq!(bounded_repeat("", i64::MAX).unwrap(), "");
    }

    #[test]
    fn expansion_helpers_reject_outputs_over_runtime_limit() {
        // RuntimeLimits::default().max_string_length is 10 MB.
        assert!(bounded_replace("a", "a", &"x".repeat(11_000_000)).is_err());
        assert!(bounded_repeat("xy", i64::MAX).is_err());
        assert!(bounded_join("", &["x".repeat(11_000_000)]).is_err());
    }
}

#[cfg(test)]
mod stdlib_numeric_bounds_tests {
    use super::{RuntimeError, finite_float_to_i64, gcd};

    #[test]
    fn float_to_integer_rejects_nan_infinity_and_overflow() {
        for value in [
            f64::NAN,
            f64::INFINITY,
            f64::NEG_INFINITY,
            9_223_372_036_854_775_808.0,
        ] {
            assert!(matches!(
                finite_float_to_i64(value, "test"),
                Err(RuntimeError::ArithmeticError { .. })
            ));
        }
        assert_eq!(
            finite_float_to_i64(-9_223_372_036_854_775_808.0, "test").unwrap(),
            i64::MIN
        );
    }

    #[test]
    fn unsigned_gcd_of_i64_min_reports_unrepresentable_result() {
        assert_eq!(gcd(i64::MIN.unsigned_abs(), 0), 1u64 << 63);
        assert!(i64::try_from(gcd(i64::MIN.unsigned_abs(), 0)).is_err());
    }
}

#[cfg(test)]
mod base64_hex_regression_tests {
    use super::{base64_decode, base64_encode, hex_nibble};

    #[test]
    fn base64_uses_the_complete_alphabet_and_round_trips_padding() {
        for value in ["9", "99", "999", "foobar", "😀"] {
            let encoded = base64_encode(value.as_bytes()).unwrap();
            let decoded = base64_decode(&encoded).unwrap();
            assert_eq!(String::from_utf8(decoded).unwrap(), value);
        }
        assert_eq!(base64_encode(b"f").unwrap(), "Zg==");
        assert_eq!(base64_encode(b"fo").unwrap(), "Zm8=");
        assert_eq!(base64_encode(b"foo").unwrap(), "Zm9v");
    }

    #[test]
    fn base64_rejects_bad_padding_and_noncanonical_unused_bits() {
        for value in ["Z===", "Zg=", "Zg==AAAA", "Zh==", "Zm9=", "Zm9v="] {
            assert!(base64_decode(value).is_err(), "{value}");
        }
        assert!(base64_decode("Zm9v").is_ok());
    }

    #[test]
    fn hex_nibble_rejects_invalid_characters() {
        assert!(hex_nibble(b'g').is_err());
        assert_eq!(hex_nibble(b'F').unwrap(), 15);
    }
}

#[cfg(test)]
mod process_and_regex_regression_tests {
    use super::{RuntimeError, Value, run_command_bounded};

    #[cfg(unix)]
    #[test]
    fn background_descendants_are_terminated_when_the_shell_exits() {
        let started = std::time::Instant::now();
        let output = run_command_bounded("sleep 30 & printf ok").unwrap();
        assert!(started.elapsed() < std::time::Duration::from_secs(5));
        let Value::Dict(result) = output else {
            panic!("expected result dictionary");
        };
        assert!(matches!(
            result.borrow().get(&super::OrdKey::Str("stdout".into())),
            Some(Value::Str(value)) if value == "ok"
        ));
    }

    #[cfg(unix)]
    #[test]
    fn command_output_is_bounded_and_normal_exit_is_reported() {
        let output = run_command_bounded("printf ok").unwrap();
        let Value::Dict(result) = output else {
            panic!("expected result dictionary");
        };
        let result = result.borrow();
        assert!(
            matches!(result.get(&super::OrdKey::Str("stdout".into())), Some(Value::Str(value)) if value == "ok")
        );
        assert!(matches!(
            result.get(&super::OrdKey::Str("success".into())),
            Some(Value::Bool(true))
        ));
    }

    #[cfg(unix)]
    #[test]
    fn command_timeout_is_reported() {
        let error = run_command_bounded("sleep 16")
            .err()
            .expect("timeout must be reported");
        assert!(matches!(error, RuntimeError::OperationFailed { .. }));
    }

    #[cfg(windows)]
    #[test]
    fn windows_shell_executes_commands_through_cmd_exe() {
        let output = run_command_bounded("echo azro-windows-ok").unwrap();
        let Value::Dict(result) = output else {
            panic!("expected result dictionary");
        };
        assert!(matches!(
            result.borrow().get(&super::OrdKey::Str("stdout".into())),
            Some(Value::Str(value)) if value.to_ascii_lowercase().contains("azro-windows-ok")
        ));
    }
}

#[cfg(test)]
mod json_dumps_hardening_tests {
    use super::{RuntimeError, Value, json_dumps};
    use std::cell::RefCell;
    use std::rc::Rc;

    #[test]
    fn rejects_cyclic_lists_and_dictionaries() {
        let list = Rc::new(RefCell::new(Vec::new()));
        list.borrow_mut().push(Value::List(list.clone()));
        assert!(matches!(
            json_dumps(&Value::List(list.clone())),
            Err(RuntimeError::ValueError { .. })
        ));

        let dict = Rc::new(RefCell::new(std::collections::HashMap::new()));
        dict.borrow_mut()
            .insert(super::OrdKey::Str("self".into()), Value::Dict(dict.clone()));
        assert!(matches!(
            json_dumps(&Value::Dict(dict)),
            Err(RuntimeError::ValueError { .. })
        ));
    }

    #[test]
    fn rejects_deeply_nested_values_without_recursing_forever() {
        let mut value = Value::None;
        for _ in 0..=256 {
            value = Value::List(Rc::new(RefCell::new(vec![value])));
        }
        assert!(matches!(
            json_dumps(&value),
            Err(RuntimeError::SizeLimitExceeded { limit: 256 })
        ));
    }

    #[test]
    fn reports_active_borrow_conflicts_without_panicking() {
        let list = Rc::new(RefCell::new(vec![Value::Int(1)]));
        let _guard = list.borrow_mut();
        assert!(matches!(
            json_dumps(&Value::List(list.clone())),
            Err(RuntimeError::TypeError { .. })
        ));
    }

    #[test]
    fn serializes_valid_values_and_rejects_oversized_output() {
        assert_eq!(
            json_dumps(&Value::Str("line\nfeed".into())).unwrap(),
            "\"line\\nfeed\""
        );
        let oversized = Value::Str("x".repeat(10_000_001));
        assert!(matches!(
            json_dumps(&oversized),
            Err(RuntimeError::SizeLimitExceeded { .. })
        ));
    }
}

#[cfg(test)]
mod input_line_resource_regression_tests {
    use super::discard_current_line;
    use std::io::{BufRead, Cursor};

    #[test]
    fn discards_oversized_lines_without_buffering_their_remaining_bytes() {
        let mut input = vec![b'x'; 4 * 1024 * 1024];
        input.extend_from_slice(b"\nnext\n");
        let mut reader = Cursor::new(input);
        discard_current_line(&mut reader).unwrap();

        let mut next_line = String::new();
        reader.read_line(&mut next_line).unwrap();
        assert_eq!(next_line, "next\n");
    }
}

#[cfg(test)]
mod private_file_security_tests {
    use super::write_private_file_safely;
    use std::path::PathBuf;
    use std::sync::atomic::{AtomicUsize, Ordering};

    static NEXT_ID: AtomicUsize = AtomicUsize::new(0);

    fn test_dir() -> PathBuf {
        let id = NEXT_ID.fetch_add(1, Ordering::Relaxed);
        let path =
            std::env::temp_dir().join(format!("azro-private-file-{}-{}", std::process::id(), id));
        std::fs::create_dir(&path).expect("create isolated test directory");
        path
    }

    #[test]
    fn safely_replaces_an_existing_regular_file() {
        let root = test_dir();
        let target = root.join("secret.txt");
        std::fs::write(&target, b"original").unwrap();
        write_private_file_safely(&target, b"replacement").unwrap();
        assert_eq!(std::fs::read(&target).unwrap(), b"replacement");
        std::fs::remove_dir_all(root).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn refuses_to_follow_symlinks_and_preserves_the_target() {
        use std::os::unix::fs::{PermissionsExt, symlink};
        let root = test_dir();
        let target = root.join("outside.txt");
        let link = root.join("private.txt");
        std::fs::write(&target, b"do not modify").unwrap();
        symlink(&target, &link).unwrap();

        write_private_file_safely(&link, b"attacker data").unwrap();
        assert_eq!(std::fs::read(&target).unwrap(), b"do not modify");
        assert!(
            !std::fs::symlink_metadata(&link)
                .unwrap()
                .file_type()
                .is_symlink()
        );

        let hard_link = root.join("private-hard-link.txt");
        std::fs::hard_link(&target, &hard_link).unwrap();
        write_private_file_safely(&hard_link, b"new private value").unwrap();
        assert_eq!(std::fs::read(&target).unwrap(), b"do not modify");
        assert_eq!(std::fs::read(&hard_link).unwrap(), b"new private value");

        let private = root.join("new-private.txt");
        write_private_file_safely(&private, b"secret").unwrap();
        assert_eq!(std::fs::read(&private).unwrap(), b"secret");
        assert_eq!(
            std::fs::metadata(&private).unwrap().permissions().mode() & 0o777,
            0o600
        );
        std::fs::remove_dir_all(root).unwrap();
    }
}

#[cfg(test)]
mod environment_unicode_regression_tests {
    use super::{OrdKey, Value, unicode_environment_from};
    use std::ffi::OsString;

    #[test]
    fn non_unicode_environment_entries_are_skipped_without_panicking() {
        #[cfg(unix)]
        {
            use std::os::unix::ffi::OsStringExt;
            let entries = vec![
                (OsString::from("AZRO_VALID_KEY"), OsString::from("valid")),
                (
                    OsString::from("AZRO_INVALID_VALUE"),
                    OsString::from_vec(vec![0xff]),
                ),
                (
                    OsString::from_vec(vec![0xfe]),
                    OsString::from("invalid-key"),
                ),
            ];
            let converted = unicode_environment_from(entries);
            assert_eq!(converted.len(), 1);
            assert!(
                matches!(converted.get(&OrdKey::Str("AZRO_VALID_KEY".into())), Some(Value::Str(value)) if value == "valid")
            );
        }
    }

    #[test]
    fn environment_conversion_handles_an_empty_environment() {
        let empty: Vec<(OsString, OsString)> = Vec::new();
        assert!(unicode_environment_from(empty).is_empty());
    }
}

/// Shared helpers for the regression tests below.
#[cfg(test)]
mod test_support {
    use super::{AzResult, HashMap, Value};

    /// Call a registered stdlib member the way the interpreter calls it.
    pub fn call_builtin(
        module: &HashMap<String, Value>,
        name: &str,
        args: Vec<Value>,
    ) -> AzResult<Value> {
        match module
            .get(name)
            .unwrap_or_else(|| panic!("{name} must be registered"))
        {
            Value::NativeFunction { func, .. } => func(args, Vec::new()),
            other => panic!("{name} is not a native function: {other}"),
        }
    }

    /// Call a registered callback native the way the interpreter calls it: with
    /// a call function that `call` stands in for.
    pub fn call_callback_builtin(
        module: &HashMap<String, Value>,
        name: &str,
        args: Vec<Value>,
        call: impl FnMut(Value, Vec<Value>) -> AzResult<Value>,
    ) -> AzResult<Value> {
        let mut call = call;
        match module
            .get(name)
            .unwrap_or_else(|| panic!("{name} must be registered"))
        {
            Value::CallbackNative { func, .. } => func(args, Vec::new(), &mut call),
            other => panic!("{name} is not a callback native: {other}"),
        }
    }
}

#[cfg(test)]
mod list_transform_tests {
    use super::test_support::call_callback_builtin;
    use super::{RuntimeError, Value, list_module, native};
    use std::cell::RefCell;
    use std::rc::Rc;

    fn ints(values: &[i64]) -> Value {
        Value::List(Rc::new(RefCell::new(
            values.iter().map(|n| Value::Int(*n)).collect(),
        )))
    }

    fn shown(values: &[Value]) -> Vec<String> {
        values.iter().map(ToString::to_string).collect()
    }

    /// The error of `result`; a value is a failure of the test.
    fn error_of(result: super::AzResult<Value>) -> RuntimeError {
        match result {
            Ok(value) => panic!("expected an error, got {value}"),
            Err(error) => error,
        }
    }

    /// A function of the program: a native that doubles its argument.
    fn double() -> Value {
        native("double", |args, _| {
            Ok(Value::Int(super::as_int(&args[0])? * 2))
        })
    }

    /// The call function of the interpreter as the tests see it: it runs the
    /// native the program passed and records the argument of every call.
    fn call_recording(
        calls: &mut Vec<Vec<String>>,
    ) -> impl FnMut(Value, Vec<Value>) -> super::AzResult<Value> + '_ {
        move |callee, args| {
            calls.push(shown(&args));
            match callee {
                Value::NativeFunction { func, .. } => func(args, Vec::new()),
                other => Err(RuntimeError::NotCallable {
                    name: azro_interpreter::type_name(&other),
                }),
            }
        }
    }

    #[test]
    fn list_map_calls_the_function_once_per_element_from_left_to_right() {
        let list = list_module();
        let xs = ints(&[1, 2, 3]);
        let mut calls = Vec::new();
        let result = call_callback_builtin(
            &list,
            "map",
            vec![xs.clone(), double()],
            call_recording(&mut calls),
        )
        .unwrap();
        let Value::List(mapped) = &result else {
            panic!("map returns a list");
        };
        assert_eq!(shown(&mapped.borrow()), ["2", "4", "6"]);
        assert_eq!(calls, [["1"], ["2"], ["3"]]);
        let Value::List(source) = &xs else {
            panic!("the argument is a list");
        };
        assert!(!Rc::ptr_eq(source, mapped), "map returns a new list");
        assert_eq!(
            shown(&source.borrow()),
            ["1", "2", "3"],
            "map changes nothing"
        );
    }

    #[test]
    fn list_map_checks_the_arguments_then_the_list_then_the_callable() {
        let list = list_module();
        for (args, got) in [
            (vec![], 0),
            (vec![ints(&[1])], 1),
            (vec![ints(&[1]), double(), Value::None], 3),
        ] {
            let error = error_of(call_callback_builtin(&list, "map", args, |_, _| {
                unreachable!("no call before the checks")
            }));
            assert!(
                matches!(error, RuntimeError::WrongArgCount { expected: 2, got: n } if n == got)
            );
        }
        let not_a_list = error_of(call_callback_builtin(
            &list,
            "map",
            vec![Value::Int(5), double()],
            |_, _| unreachable!("the list is checked first"),
        ));
        assert!(
            matches!(not_a_list, RuntimeError::TypeError { ref msg } if msg == "first argument must be a list")
        );

        // The callable is checked before any element: an empty list does not hide it.
        let not_callable = error_of(call_callback_builtin(
            &list,
            "map",
            vec![ints(&[]), Value::Int(5)],
            |_, _| unreachable!("a value that is not callable is never called"),
        ));
        assert!(matches!(not_callable, RuntimeError::NotCallable { ref name } if name == "int"));

        let empty = call_callback_builtin(&list, "map", vec![ints(&[]), double()], |_, _| {
            unreachable!("an empty list calls nothing")
        })
        .unwrap();
        let Value::List(items) = &empty else {
            panic!("map returns a list");
        };
        assert!(items.borrow().is_empty());
    }

    #[test]
    fn list_map_reads_the_elements_once_before_the_first_call() {
        let list = list_module();
        let xs = ints(&[1, 2, 3]);
        let grown = xs.clone();
        let result = call_callback_builtin(&list, "map", vec![xs.clone(), double()], |_, args| {
            // The function changes the list it maps over, as a program can.
            if let (Value::List(target), Some(Value::Int(n))) = (&grown, args.first()) {
                target.borrow_mut().push(Value::Int(n * 10));
            }
            Ok(Value::Int(super::as_int(&args[0])? * 2))
        })
        .unwrap();
        let Value::List(mapped) = &result else {
            panic!("map returns a list");
        };
        assert_eq!(
            shown(&mapped.borrow()),
            ["2", "4", "6"],
            "the elements appended by the calls are not mapped"
        );
        let Value::List(source) = &xs else {
            panic!("the argument is a list");
        };
        assert_eq!(
            shown(&source.borrow()),
            ["1", "2", "3", "10", "20", "30"],
            "the change shows in the list afterwards"
        );
    }

    #[test]
    fn list_map_ends_with_the_error_of_the_function() {
        let list = list_module();
        let mut calls = 0;
        let error = error_of(call_callback_builtin(
            &list,
            "map",
            vec![ints(&[1, 2, 3]), double()],
            |_, _| {
                calls += 1;
                if calls == 2 {
                    return Err(RuntimeError::ArithmeticError {
                        msg: "division by zero".into(),
                    });
                }
                Ok(Value::None)
            },
        ));
        assert!(
            matches!(error, RuntimeError::ArithmeticError { ref msg } if msg == "division by zero")
        );
        assert_eq!(calls, 2, "the call after the error does not run");
    }

    #[test]
    fn list_filter_keeps_the_elements_whose_result_is_truthy() {
        let list = list_module();
        let inner = Rc::new(RefCell::new(vec![Value::Int(1)]));
        let xs = Value::List(Rc::new(RefCell::new(vec![
            Value::Int(0),
            Value::Float(0.0),
            Value::Bool(false),
            Value::Str(String::new()),
            Value::None,
            ints(&[]),
            Value::Str("a".into()),
            Value::Int(7),
            Value::Bool(true),
            Value::List(inner.clone()),
            Value::Tuple(Rc::new(vec![Value::Int(1), Value::Int(2)])),
        ])));
        let mut calls = Vec::new();
        // The predicate is the identity: each result is the element itself.
        let result = call_callback_builtin(&list, "filter", vec![xs, double()], |_, args| {
            calls.push(shown(&args));
            Ok(args[0].clone())
        })
        .unwrap();
        let Value::List(kept) = &result else {
            panic!("filter returns a list");
        };
        assert_eq!(
            shown(&kept.borrow()),
            ["a", "7", "true", "[1]", "(1, 2)"],
            "false, 0, 0.0, an empty string, null and an empty list are dropped"
        );
        assert_eq!(calls.len(), 11, "one call per element, whatever its answer");
        let Value::List(kept_inner) = &kept.borrow()[3] else {
            panic!("the fourth kept element is the inner list");
        };
        assert!(
            Rc::ptr_eq(kept_inner, &inner),
            "a kept element is the element, not a copy"
        );
    }

    #[test]
    fn list_filter_shares_the_checks_and_ends_with_the_error_of_the_predicate() {
        let list = list_module();
        let wrong_count = error_of(call_callback_builtin(
            &list,
            "filter",
            vec![ints(&[1])],
            |_, _| unreachable!("no call before the checks"),
        ));
        assert!(matches!(
            wrong_count,
            RuntimeError::WrongArgCount {
                expected: 2,
                got: 1
            }
        ));
        let not_a_list = error_of(call_callback_builtin(
            &list,
            "filter",
            vec![Value::Int(5), double()],
            |_, _| unreachable!("the list is checked first"),
        ));
        assert!(
            matches!(not_a_list, RuntimeError::TypeError { ref msg } if msg == "first argument must be a list")
        );
        let not_callable = error_of(call_callback_builtin(
            &list,
            "filter",
            vec![ints(&[]), Value::None],
            |_, _| unreachable!("a value that is not callable is never called"),
        ));
        assert!(
            matches!(not_callable, RuntimeError::NotCallable { ref name } if name == "NoneType")
        );

        let mut calls = 0;
        let error = error_of(call_callback_builtin(
            &list,
            "filter",
            vec![ints(&[1, 2, 3]), double()],
            |_, _| {
                calls += 1;
                if calls == 2 {
                    return Err(RuntimeError::ArithmeticError {
                        msg: "division by zero".into(),
                    });
                }
                Ok(Value::Bool(true))
            },
        ));
        assert!(
            matches!(error, RuntimeError::ArithmeticError { ref msg } if msg == "division by zero")
        );
        assert_eq!(calls, 2, "the call after the error does not run");
    }
}
#[cfg(test)]
mod env_set_validation_regression_tests {
    use super::test_support::call_builtin;
    use super::{RuntimeError, Value, env_module};

    #[test]
    fn env_set_rejects_an_empty_key_with_an_azro_error() {
        let error = call_builtin(
            &env_module(),
            "set",
            vec![Value::Str(String::new()), Value::Str("x".into())],
        )
        .err()
        .expect("an empty key must be rejected");
        assert!(matches!(error, RuntimeError::ValueError { .. }));
    }

    #[test]
    fn env_set_rejects_a_key_containing_an_equals_sign() {
        let error = call_builtin(
            &env_module(),
            "set",
            vec![Value::Str("A=B".into()), Value::Str("x".into())],
        )
        .err()
        .expect("a key containing '=' must be rejected");
        assert!(matches!(error, RuntimeError::ValueError { .. }));
    }

    #[test]
    fn env_set_rejects_a_key_containing_a_nul_byte() {
        let error = call_builtin(
            &env_module(),
            "set",
            vec![Value::Str("A\0B".into()), Value::Str("x".into())],
        )
        .err()
        .expect("a key containing a NUL byte must be rejected");
        assert!(matches!(error, RuntimeError::ValueError { .. }));
    }

    #[test]
    fn env_set_rejects_a_value_containing_a_nul_byte() {
        let error = call_builtin(
            &env_module(),
            "set",
            vec![
                Value::Str("AZRO_ENV_SET_NUL".into()),
                Value::Str("a\0b".into()),
            ],
        )
        .err()
        .expect("a value containing a NUL byte must be rejected");
        assert!(matches!(error, RuntimeError::ValueError { .. }));
    }

    #[test]
    fn env_set_still_accepts_a_valid_key_and_value() {
        let env = env_module();
        // Only the key is checked for '='; a value may contain it.
        let key = format!("AZRO_ENV_SET_VALID_{}", std::process::id());
        let value = call_builtin(
            &env,
            "set",
            vec![Value::Str(key.clone()), Value::Str("a=b".into())],
        )
        .unwrap();
        assert!(matches!(value, Value::None));
        assert!(matches!(
            call_builtin(&env, "get", vec![Value::Str(key.clone())]).unwrap(),
            Value::Str(stored) if stored == "a=b"
        ));
    }
}

#[cfg(test)]
mod process_output_collection_regression_tests {
    use super::{OrdKey, RuntimeError, Value, run_command_bounded};
    use std::sync::mpsc;
    use std::time::{Duration, Instant};

    /// `setsid` starts a child in a new session, so it survives the process-group
    /// kill and keeps the inherited output pipes open.
    fn setsid_available() -> bool {
        std::process::Command::new("setsid")
            .arg("--version")
            .output()
            .is_ok()
    }

    /// What the helper thread reports back. `Value` is not `Send`, so only
    /// plain data crosses the thread boundary.
    enum Report {
        Output { stdout: String, success: bool },
        Failed { operation_failed: bool },
    }

    /// Run the command on a helper thread so that a hang fails this test
    /// instead of blocking the whole test suite.
    fn run_bounded(command: &str, limit: Duration) -> Option<Report> {
        let (sender, receiver) = mpsc::channel();
        let command = command.to_string();
        std::thread::spawn(move || {
            let report = match run_command_bounded(&command) {
                Ok(Value::Dict(result)) => {
                    let result = result.borrow();
                    let stdout = match result.get(&OrdKey::Str("stdout".into())) {
                        Some(Value::Str(value)) => value.clone(),
                        _ => String::new(),
                    };
                    let success = matches!(
                        result.get(&OrdKey::Str("success".into())),
                        Some(Value::Bool(true))
                    );
                    Report::Output { stdout, success }
                }
                Ok(_) => panic!("expected result dictionary"),
                Err(error) => Report::Failed {
                    operation_failed: matches!(error, RuntimeError::OperationFailed { .. }),
                },
            };
            let _ = sender.send(report);
        });
        receiver.recv_timeout(limit).ok()
    }

    #[cfg(unix)]
    #[test]
    fn output_collection_stops_one_second_after_a_descendant_keeps_the_pipes_open() {
        if !setsid_available() {
            eprintln!("skipping: setsid is not installed");
            return;
        }
        let started = Instant::now();
        let Some(report) = run_bounded("setsid sleep 30 & printf started", Duration::from_secs(20))
        else {
            panic!("process.run did not return while a descendant kept the output pipes open");
        };
        let elapsed = started.elapsed();
        let Report::Output { stdout, success } = report else {
            panic!("the shell itself exits normally, so the command must succeed");
        };
        assert_eq!(stdout, "started");
        assert!(success);
        assert!(
            elapsed < Duration::from_secs(5),
            "process.run took {elapsed:?} after the shell exited"
        );
    }

    #[cfg(unix)]
    #[test]
    fn timeout_is_reported_while_a_descendant_keeps_the_pipes_open() {
        if !setsid_available() {
            eprintln!("skipping: setsid is not installed");
            return;
        }
        let started = Instant::now();
        let Some(report) = run_bounded("setsid sleep 30 & sleep 16", Duration::from_secs(20))
        else {
            panic!(
                "process.run did not return after its timeout while a descendant kept the pipes open"
            );
        };
        let Report::Failed { operation_failed } = report else {
            panic!("the command exceeds the 15 second limit");
        };
        assert!(operation_failed);
        assert!(
            started.elapsed() < Duration::from_secs(20),
            "the timeout took {:?} to be reported",
            started.elapsed()
        );
    }
}

#[cfg(test)]
mod api_authority_validation_regression_tests {
    use super::{RuntimeError, Value, http_request};

    #[test]
    fn https_urls_with_an_invalid_port_are_rejected_before_any_connection() {
        for url in [
            "https://127.0.0.1:99999/",
            "https://127.0.0.1:0/",
            "https://127.0.0.1:abc/",
            "https://127.0.0.1:/",
            "https://127.0.0.1:1:2/",
        ] {
            let error = http_request("GET", &[Value::Str(url.into())])
                .err()
                .unwrap_or_else(|| panic!("{url} must be rejected"));
            assert!(
                matches!(error, RuntimeError::TypeError { .. }),
                "{url}: unexpected error {error}"
            );
        }
    }
}

#[cfg(test)]
mod fs_directory_removal_regression_tests {
    use super::test_support::call_builtin;
    use super::{RuntimeError, Value, fs_module};
    use std::path::{Path, PathBuf};

    /// Create `<temp>/azro-fs-rmdir-<pid>-<name>/tree/inner/file.txt` and return the root.
    fn test_tree(name: &str) -> PathBuf {
        let root =
            std::env::temp_dir().join(format!("azro-fs-rmdir-{}-{}", std::process::id(), name));
        let _ = std::fs::remove_dir_all(&root);
        std::fs::create_dir_all(root.join("tree/inner")).expect("create test tree");
        std::fs::write(root.join("tree/inner/file.txt"), b"keep").expect("create test file");
        root
    }

    fn path_value(path: &Path) -> Value {
        Value::Str(path.to_string_lossy().into_owned())
    }

    #[test]
    fn rmdir_removes_an_empty_directory() {
        let root = test_tree("empty");
        let inner = root.join("tree/inner");
        std::fs::remove_file(inner.join("file.txt")).unwrap();
        let result = call_builtin(&fs_module(), "rmdir", vec![path_value(&inner)]).unwrap();
        assert!(matches!(result, Value::None));
        assert!(!inner.exists());
        assert!(root.join("tree").is_dir());
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn rmdir_leaves_a_non_empty_directory_untouched() {
        let root = test_tree("non-empty");
        let tree = root.join("tree");
        let error = call_builtin(&fs_module(), "rmdir", vec![path_value(&tree)])
            .err()
            .expect("a non-empty directory must be reported as an error");
        assert!(matches!(error, RuntimeError::OperationFailed { .. }));
        assert_eq!(
            std::fs::read(tree.join("inner/file.txt")).expect("file must still exist"),
            b"keep"
        );
        assert!(tree.join("inner").is_dir());
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn rmdir_reports_a_missing_directory() {
        let root = test_tree("missing");
        let error = call_builtin(
            &fs_module(),
            "rmdir",
            vec![path_value(&root.join("absent"))],
        )
        .err()
        .expect("a missing directory must be reported as an error");
        assert!(matches!(error, RuntimeError::OperationFailed { .. }));
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn rmtree_removes_a_directory_tree() {
        let root = test_tree("rmtree");
        let tree = root.join("tree");
        let result = call_builtin(&fs_module(), "rmtree", vec![path_value(&tree)]).unwrap();
        assert!(matches!(result, Value::None));
        assert!(!tree.exists());
        assert!(root.is_dir());
        std::fs::remove_dir_all(root).unwrap();
    }

    #[cfg(unix)]
    #[test]
    fn rmtree_does_not_follow_a_symlink_out_of_the_tree() {
        use std::os::unix::fs::symlink;
        let root = test_tree("symlink");
        let outside = root.join("outside");
        std::fs::create_dir(&outside).unwrap();
        std::fs::write(outside.join("keep.txt"), b"keep").unwrap();
        let tree = root.join("tree");
        symlink(&outside, tree.join("link")).unwrap();

        call_builtin(&fs_module(), "rmtree", vec![path_value(&tree)]).unwrap();

        assert!(!tree.exists());
        assert_eq!(
            std::fs::read(outside.join("keep.txt")).expect("symlink target must survive"),
            b"keep"
        );
        std::fs::remove_dir_all(root).unwrap();
    }
}

#[cfg(test)]
mod entropy_source_regression_tests {
    use super::test_support::call_builtin;
    use super::{Value, crypto_module, random_module, uuid_module};
    use std::time::{SystemTime, UNIX_EPOCH};

    /// Bound for the offline search below; a call normally takes microseconds.
    const MAX_CLOCK_WINDOW_NS: u64 = 1 << 24;

    /// The nanosecond readings that surround one generator call.
    struct ClockWindow {
        start_ns: u64,
        end_ns: u64,
    }

    impl ClockWindow {
        fn between(before: SystemTime, after: SystemTime) -> Self {
            let nanos = |time: SystemTime| {
                time.duration_since(UNIX_EPOCH)
                    .map(|d| d.as_nanos() as u64)
                    .unwrap_or(0)
            };
            let end_ns = nanos(after);
            Self {
                start_ns: nanos(before).max(end_ns.saturating_sub(MAX_CLOCK_WINDOW_NS)),
                end_ns,
            }
        }

        /// Whether any clock reading inside the window explains the output.
        fn explains(&self, is_match: impl Fn(u64) -> bool) -> bool {
            (self.start_ns..=self.end_ns).any(is_match)
        }
    }

    fn xorshift(state: &mut u64) -> u64 {
        *state ^= *state << 13;
        *state ^= *state >> 7;
        *state ^= *state << 17;
        *state
    }

    /// The generators as they were before AZ-0007: seeded only by the clock
    /// (and the process id), so anyone who knows roughly when a value was
    /// created can recompute it.
    fn legacy_random_hex(mut state: u64, len: usize) -> Vec<u8> {
        (0..len)
            .map(|_| (xorshift(&mut state) & 0xFF) as u8)
            .collect()
    }

    fn legacy_uuid_v4(mut state: u64) -> String {
        let a = xorshift(&mut state);
        let b = xorshift(&mut state);
        let c = xorshift(&mut state);
        format!(
            "{:08x}-{:04x}-{:04x}-{:04x}-{:012x}",
            a as u32,
            (b >> 48) as u16,
            (b >> 32) as u16 & 0x0FFF | 0x4000,
            (c >> 48) as u16 & 0x3FFF | 0x8000,
            c & 0xFFFFFFFFFFFF
        )
    }

    fn legacy_uuid_short(mut state: u64) -> String {
        format!("{:08x}", xorshift(&mut state) as u32)
    }

    fn legacy_uuid_v7(now_ms: u64, counter: u64) -> String {
        let mut state = now_ms
            .wrapping_mul(6364136223846793005)
            .wrapping_add(std::process::id() as u64)
            .wrapping_add(counter.wrapping_mul(1442695040888963407));
        let rand_a = (xorshift(&mut state) >> 4) & 0x0FFF;
        let rand_b_hi = (xorshift(&mut state) >> 2) & 0x3FFF;
        let rand_b_lo = xorshift(&mut state) & 0xFFFFFFFFFFFF;
        format!(
            "{:08x}-{:04x}-{:04x}-{:04x}-{:012x}",
            (now_ms >> 16) as u32,
            (now_ms & 0xFFFF) as u16,
            0x7000 | (rand_a as u16),
            0x8000 | (rand_b_hi as u16),
            rand_b_lo
        )
    }

    fn hex_to_bytes(hex: &str) -> Vec<u8> {
        assert!(hex.len().is_multiple_of(2));
        (0..hex.len() / 2)
            .map(|index| u8::from_str_radix(&hex[index * 2..index * 2 + 2], 16).unwrap())
            .collect()
    }

    fn generated(
        module: &super::HashMap<String, Value>,
        name: &str,
        args: Vec<Value>,
    ) -> (String, ClockWindow) {
        let before = SystemTime::now();
        let Value::Str(text) = call_builtin(module, name, args).unwrap() else {
            panic!("{name} must return a string");
        };
        (text, ClockWindow::between(before, SystemTime::now()))
    }

    #[test]
    fn random_hex_is_not_reproducible_from_the_clock() {
        let crypto = crypto_module();
        let (token, window) = generated(&crypto, "random_hex", vec![Value::Int(16)]);
        let bytes = hex_to_bytes(&token);
        let explained = window.explains(|seed| {
            legacy_random_hex(seed, 1)[0] == bytes[0] && legacy_random_hex(seed, 16) == bytes
        });
        assert!(
            !explained,
            "crypto.random_hex(16) was recomputed from the clock alone"
        );
    }

    #[test]
    fn uuid_v4_is_not_reproducible_from_the_clock() {
        let (id, window) = generated(&uuid_module(), "v4", Vec::new());
        assert_eq!(id.len(), 36);
        let pid = std::process::id() as u64;
        let explained = window.explains(|seed| legacy_uuid_v4(seed ^ pid) == id);
        assert!(!explained, "uuid.v4() was recomputed from the clock alone");
    }

    #[test]
    fn uuid_short_is_not_reproducible_from_the_clock() {
        // 32 bits per value: a single value can coincide with one clock reading
        // by chance, so require that the clock explains at least one of several.
        let uuid = uuid_module();
        let before = SystemTime::now();
        let values: Vec<String> = (0..8)
            .map(
                |_| match call_builtin(&uuid, "short", Vec::new()).unwrap() {
                    Value::Str(value) => value,
                    other => panic!("uuid.short must return a string: {other}"),
                },
            )
            .collect();
        let window = ClockWindow::between(before, SystemTime::now());
        let pid = std::process::id() as u64;
        let unexplained = values
            .iter()
            .filter(|value| !window.explains(|seed| legacy_uuid_short(seed ^ pid) == **value))
            .count();
        assert!(
            unexplained >= 2,
            "uuid.short() values were recomputed from the clock alone"
        );
    }

    #[test]
    fn uuid_v7_random_bits_are_not_reproducible_from_the_clock() {
        let (id, window) = generated(&uuid_module(), "v7", Vec::new());
        let explained = window.explains(|seed| {
            let now_ms = seed / 1_000_000;
            (0..=8).any(|counter| legacy_uuid_v7(now_ms, counter) == id)
        });
        assert!(!explained, "uuid.v7() was recomputed from the clock alone");
    }

    #[test]
    fn random_seed_without_argument_does_not_use_the_clock() {
        let random = random_module();
        // The window must include the call to seed(), not only the later draws.
        let before = SystemTime::now();
        call_builtin(&random, "seed", Vec::new()).unwrap();
        let first = match call_builtin(&random, "random", Vec::new()).unwrap() {
            Value::Float(value) => value,
            other => panic!("random.random must return a float: {other}"),
        };
        let second = match call_builtin(&random, "random", Vec::new()).unwrap() {
            Value::Float(value) => value,
            other => panic!("random.random must return a float: {other}"),
        };
        let window = ClockWindow::between(before, SystemTime::now());
        let to_bits = |value: f64| (value * (1u64 << 53) as f64) as u64;
        let (first, second) = (to_bits(first), to_bits(second));
        let explained = window.explains(|seed| {
            let mut state = seed ^ 0x9E3779B97F4A7C15;
            (xorshift(&mut state) >> 11) == first && (xorshift(&mut state) >> 11) == second
        });
        assert!(
            !explained,
            "random.random() after random.seed() was recomputed from the clock alone"
        );
    }

    #[test]
    fn random_without_seed_does_not_use_the_clock() {
        // The generator state is thread-local: a new thread starts unseeded.
        let (first, second, window) = std::thread::spawn(|| {
            let random = random_module();
            let before = SystemTime::now();
            let first = match call_builtin(&random, "random", Vec::new()).unwrap() {
                Value::Float(value) => value,
                other => panic!("random.random must return a float: {other}"),
            };
            let second = match call_builtin(&random, "random", Vec::new()).unwrap() {
                Value::Float(value) => value,
                other => panic!("random.random must return a float: {other}"),
            };
            (
                first,
                second,
                ClockWindow::between(before, SystemTime::now()),
            )
        })
        .join()
        .expect("the helper thread must not panic");
        let to_bits = |value: f64| (value * (1u64 << 53) as f64) as u64;
        let (first, second) = (to_bits(first), to_bits(second));
        let explained = window.explains(|seed| {
            let mut state = seed ^ 0x9E3779B97F4A7C15;
            (xorshift(&mut state) >> 11) == first && (xorshift(&mut state) >> 11) == second
        });
        assert!(
            !explained,
            "random.random() without a seed was recomputed from the clock alone"
        );
    }

    #[test]
    fn consecutive_values_differ_and_keep_their_format() {
        let crypto = crypto_module();
        let uuid = uuid_module();
        let (first, _) = generated(&crypto, "random_hex", vec![Value::Int(16)]);
        let (second, _) = generated(&crypto, "random_hex", vec![Value::Int(16)]);
        assert_eq!(first.len(), 32);
        assert!(first.bytes().all(|byte| byte.is_ascii_hexdigit()));
        assert_ne!(first, second);
        let (empty, _) = generated(&crypto, "random_hex", vec![Value::Int(0)]);
        assert_eq!(empty, "");

        let (v4, _) = generated(&uuid, "v4", Vec::new());
        assert_eq!(&v4[14..15], "4");
        assert!(matches!(&v4[19..20], "8" | "9" | "a" | "b"));
        let (v7, _) = generated(&uuid, "v7", Vec::new());
        assert_eq!(&v7[14..15], "7");
        assert!(matches!(&v7[19..20], "8" | "9" | "a" | "b"));
        let (short, _) = generated(&uuid, "short", Vec::new());
        assert_eq!(short.len(), 8);
    }
}

#[cfg(test)]
mod stdlib_hardening_helper_tests {
    #[cfg(unix)]
    use super::set_pipe_nonblocking;
    use super::test_support::call_builtin;
    use super::{
        PipeEvent, PipeOutput, RuntimeError, Value, forward_pipe_output, os_entropy_u64,
        os_random_bytes, parse_authority, random_module, validate_env_entry,
    };
    use std::sync::Arc;
    use std::sync::atomic::{AtomicBool, Ordering};
    use std::sync::mpsc;
    use std::time::Duration;

    #[test]
    fn operating_system_entropy_differs_between_calls() {
        let first = os_entropy_u64().expect("entropy must be available");
        let second = os_entropy_u64().expect("entropy must be available");
        let third = os_entropy_u64().expect("entropy must be available");
        assert!(
            first != second || second != third,
            "three consecutive entropy draws must not all be equal"
        );
    }

    #[test]
    fn operating_system_entropy_fills_the_buffer_and_accepts_an_empty_one() {
        let mut buffer = [0u8; 32];
        os_random_bytes(&mut buffer).expect("entropy must be available");
        assert!(buffer.iter().any(|byte| *byte != 0));
        let mut empty: [u8; 0] = [];
        assert!(os_random_bytes(&mut empty).is_ok());
    }

    #[test]
    fn env_entry_validation_applies_the_rules_of_set_var() {
        assert!(validate_env_entry("NAME", "value=1").is_ok());
        for (key, value) in [("", "v"), ("A=B", "v"), ("A\0B", "v"), ("A", "v\0")] {
            assert!(
                matches!(
                    validate_env_entry(key, value),
                    Err(RuntimeError::ValueError { .. })
                ),
                "{key:?} = {value:?} must be rejected with a ValueError"
            );
        }
    }

    fn rejection(scheme: &str, authority: &str, default_port: u16) -> String {
        match parse_authority(scheme, authority, default_port) {
            Err(RuntimeError::TypeError { msg }) => msg,
            other => panic!("{scheme} authority {authority:?} was not rejected: {other:?}"),
        }
    }

    #[test]
    fn authority_validation_applies_the_same_rules_to_http_and_https() {
        for (scheme, default_port) in [("HTTP", 80), ("HTTPS", 443)] {
            assert_eq!(
                parse_authority(scheme, "example.com", default_port).unwrap(),
                ("example.com".to_string(), default_port)
            );
            assert_eq!(
                parse_authority(scheme, "example.com:8080", default_port).unwrap(),
                ("example.com".to_string(), 8080)
            );
            assert_eq!(
                parse_authority(scheme, "127.0.0.1:65535", default_port).unwrap(),
                ("127.0.0.1".to_string(), 65535)
            );
            let unsupported = format!("api: invalid or unsupported {scheme} authority");
            assert_eq!(rejection(scheme, "", default_port), unsupported);
            assert_eq!(rejection(scheme, "user@host", default_port), unsupported);
            assert_eq!(rejection(scheme, "[::1]", default_port), unsupported);
            assert_eq!(rejection(scheme, "[::1]:443", default_port), unsupported);
            assert_eq!(
                rejection(scheme, "host:0", default_port),
                "api: port must be between 1 and 65535"
            );
            assert_eq!(
                rejection(scheme, "host:65536", default_port),
                "api: invalid port number"
            );
            assert_eq!(
                rejection(scheme, "host:abc", default_port),
                "api: invalid port number"
            );
            assert_eq!(
                rejection(scheme, "host:", default_port),
                "api: invalid port number"
            );
            assert_eq!(
                rejection(scheme, "host:1:2", default_port),
                "api: IPv6 authorities are not supported by this client"
            );
            let hostname = format!("api: invalid {scheme} hostname");
            assert_eq!(rejection(scheme, ":80", default_port), hostname);
            assert_eq!(rejection(scheme, "bad_host", default_port), hostname);
        }
    }

    #[test]
    fn an_explicit_seed_keeps_the_sequence_reproducible() {
        let random = random_module();
        let draws = |seed: i64| -> Vec<f64> {
            call_builtin(&random, "seed", vec![Value::Int(seed)]).unwrap();
            (0..5)
                .map(
                    |_| match call_builtin(&random, "random", Vec::new()).unwrap() {
                        Value::Float(value) => value,
                        other => panic!("random.random must return a float: {other}"),
                    },
                )
                .collect()
        };
        let first = draws(42);
        assert_eq!(
            first,
            draws(42),
            "the same seed must reproduce the sequence"
        );
        assert_ne!(first, draws(7), "a different seed must change the sequence");
        // The documented algorithm is unchanged: xorshift64 steps from the
        // seed, each value the top 53 bits divided by 2^53.
        let mut state = 42u64;
        let expected: Vec<f64> = (0..5)
            .map(|_| {
                state ^= state << 13;
                state ^= state >> 7;
                state ^= state << 17;
                (state >> 11) as f64 / (1u64 << 53) as f64
            })
            .collect();
        assert_eq!(first, expected);
    }

    #[cfg(unix)]
    #[test]
    fn a_pipe_reader_stops_when_asked_to_while_the_pipe_stays_open() {
        use std::io::Write;

        let (reader, mut writer) = std::io::pipe().expect("a pipe must be creatable");
        set_pipe_nonblocking(&reader).expect("the pipe must accept non-blocking mode");
        let (events, receiver) = mpsc::channel();
        let stop = Arc::new(AtomicBool::new(false));
        let reader_thread = {
            let stop = stop.clone();
            std::thread::spawn(move || forward_pipe_output(reader, 1024, events, stop))
        };
        writer.write_all(b"hello").unwrap();
        match receiver.recv_timeout(Duration::from_secs(5)) {
            Ok(PipeEvent::Data(data)) => assert_eq!(data, b"hello"),
            other => panic!("the written bytes must arrive first: {other:?}"),
        }

        // The writer is still open, so the pipe has no end: the reader has
        // nothing to report until it is asked to stop.
        assert!(matches!(
            receiver.recv_timeout(Duration::from_millis(200)),
            Err(mpsc::RecvTimeoutError::Timeout)
        ));
        stop.store(true, Ordering::Release);
        match receiver.recv_timeout(Duration::from_secs(5)) {
            Ok(PipeEvent::Finished(Ok(()))) => {}
            other => panic!("the reader must report that it stopped: {other:?}"),
        }
        reader_thread
            .join()
            .expect("the reader thread must end after the stop request");
        drop(writer);
        assert!(matches!(
            receiver.try_recv(),
            Err(mpsc::TryRecvError::Disconnected)
        ));
    }

    #[test]
    fn collected_output_reports_the_limit_read_errors_and_a_lost_reader() {
        let (events, receiver) = mpsc::channel();
        events.send(PipeEvent::Data(vec![b'x'; 5])).unwrap();
        events.send(PipeEvent::Finished(Ok(()))).unwrap();
        let mut output = PipeOutput::new("stdout", 4);
        output.collect(&receiver, Duration::from_secs(1));
        assert!(output.is_finished());
        assert!(matches!(
            output.finish(),
            Err(RuntimeError::SizeLimitExceeded { limit: 4 })
        ));

        let (events, receiver) = mpsc::channel();
        events.send(PipeEvent::Data(b"partial".to_vec())).unwrap();
        events
            .send(PipeEvent::Finished(Err("read failed".into())))
            .unwrap();
        let mut output = PipeOutput::new("stderr", 1024);
        output.collect(&receiver, Duration::from_secs(1));
        match output.finish() {
            Err(RuntimeError::OperationFailed { msg }) => {
                assert_eq!(msg, "process.run stderr: read failed")
            }
            other => panic!("a read error must be reported: {other:?}"),
        }

        let (events, receiver) = mpsc::channel();
        drop(events);
        let mut output = PipeOutput::new("stdout", 1024);
        output.collect(&receiver, Duration::from_secs(1));
        match output.finish() {
            Err(RuntimeError::OperationFailed { msg }) => {
                assert_eq!(
                    msg,
                    "process.run stdout: reader thread exited without a result"
                )
            }
            other => panic!("a lost reader must be reported: {other:?}"),
        }

        let (events, receiver) = mpsc::channel();
        events.send(PipeEvent::Data(b"ok".to_vec())).unwrap();
        events.send(PipeEvent::Finished(Ok(()))).unwrap();
        let mut output = PipeOutput::new("stdout", 1024);
        output.collect(&receiver, Duration::from_secs(1));
        assert_eq!(output.finish().unwrap(), b"ok");
    }
}
