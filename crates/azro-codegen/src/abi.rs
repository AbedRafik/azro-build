//! The facts of the Runtime ABI v1 (`docs/architecture/RUNTIME_ABI.md`) the
//! backend lowers against: symbol names, box kinds, error codes, the field
//! indices of the thread state and the mangling of generated functions.
//!
//! No Inkwell type appears here: the numbers and names are the ABI's, and the
//! `llvm23-1` feature decides whether anything is emitted for them.

use azro_ir::{ErrorCode, Kind};

/// The one export of the generated object (4.2, 6.5).
pub const PROGRAM_ENTRY: &str = "azro_program_main";
/// The version marker of Section 7, referenced by the link step.
pub const ABI_VERSION_SYMBOL: &str = "azro_abi_version_1";
/// `(major << 16) | minor`, the value of `azro_abi_version_1` (7).
pub const ABI_VERSION_1: i32 = 65536;

/// R3, `print` of one value.
pub const R3_PRINT_VALUE: &str = "azro_io_print_value";
/// R5, integer floor division.
pub const R5_FLOOR_DIV_I64: &str = "azro_num_floor_div_i64";
/// R6, integer remainder.
pub const R6_REM_I64: &str = "azro_num_rem_i64";
/// R7, raise an error the lowering detects itself.
pub const R7_RAISE: &str = "azro_err_raise";
/// R17, the lexicographic comparison of two static strings by their borrowed
/// pair of address and byte length: `-1`, 0 or 1 in an `i64`. It is numbered
/// after the sixteen services the design of the ABI reserves (6.2 does not
/// list it yet).
pub const R17_STR_CMP_STATIC: &str = "azro_str_cmp_static";
/// The LLVM intrinsic of the floor of a `double`, for `fmod` and
/// `ffloor_div`: the modulo and the floor division of the interpreter floor
/// the quotient (`a - b * floor(a / b)`, `floor(a / b)`).
pub const LLVM_FLOOR_F64: &str = "llvm.floor.f64";
/// The LLVM intrinsic of the power of two `double`s, for `fpow`: the `powf`
/// of the interpreter. An intrinsic needs no service of the runtime.
pub const LLVM_POW_F64: &str = "llvm.pow.f64";

/// `AZ_OK` (6.1).
pub const AZ_OK: i32 = 0;
/// `AZVK_INVALID`: the all-zero box returned on an error return (4.1).
pub const AZVK_INVALID: u64 = 0;
/// Field indices of `%azro.thread` (5.2): `pending_error` at offset 0,
/// `call_depth` at 8, `max_call_depth` at 16.
pub const THREAD_PENDING_ERROR: u32 = 0;
pub const THREAD_CALL_DEPTH: u32 = 2;
pub const THREAD_MAX_CALL_DEPTH: u32 = 3;

/// The subset this backend lowers, as a sentence for diagnostics.
pub const SLICE_SUBSET: &str = "int and bool constants and bindings, a float constant as a double \
     (boxed and printed, also passed to and returned by a function, and bound as a value), \
     boxing into a box, \
     a str constant as its box, printed inside one expression or crossing a block edge or a \
     function boundary (a block parameter, a parameter, an argument or a returned value), \
     the null value as its box, print, wrapping int + - * & | ^ ~, the shifts << and >> of a \
     constant count in 0..=63, int // and % with their errors, the true division / (int / int \
     as a float, float / and float % with an int operand converted to a float) with its \
     division by zero and modulo by zero errors, \
     the float arithmetic + - * // ** with an int operand converted to a float (// floors its \
     quotient; ** on two ints is an int for a constant exponent of at least 0 and a float for a \
     negative one), the unary - of a float, the comparisons < <= > >= == != of floats with their \
     IEEE semantics (nan differs from everything, itself included), the conversion float(x) of \
     an int or of a string literal, \
     the augmented assignments += -= *= /= %= on numbers, \
     int, bool and str comparisons (two str values by the lexicographic order of their UTF-8 \
     bytes, a prefix less than its extension, through the comparison of two static strings), \
     truthiness of int and bool, not of a bool, calls and returns of static \
     int/float/bool/str/none functions, if, unless and the conditional expression, while, \
     until and repeat with break and continue (the branches and the loops lower as the \
     existing br and jump shapes), jump, br and the error return";

/// The prefix of the name of the private constant holding the bytes of a
/// string literal: `@azro.str.<n>`, numbered from 1 in the module, one per
/// distinct literal.
pub const STR_CONSTANT_PREFIX: &str = "azro.str.";
/// `AZVK_STR_STATIC` (3.3): the address of the first byte is in `payload`
/// and the byte length in bits 8 to 63 of `meta`, above the kind byte.
pub const STR_STATIC_LEN_SHIFT: u64 = 8;

/// The number of a kind of 3.3, in the ABI's numbering.
#[must_use]
pub const fn kind_code(kind: Kind) -> u64 {
    match kind {
        Kind::Invalid => 0,
        Kind::Int => 1,
        Kind::Float => 2,
        Kind::Bool => 3,
        Kind::StrStatic => 4,
        Kind::None => 5,
        Kind::List => 6,
        Kind::Dict => 7,
        Kind::Tuple => 8,
        Kind::Function => 9,
        Kind::NativeFunction => 10,
        Kind::Class => 11,
        Kind::Instance => 12,
        Kind::Ref => 16,
        Kind::Str => 17,
    }
}

/// The number of an error code of 6.1, in the ABI's numbering.
#[must_use]
pub const fn error_code(code: ErrorCode) -> i32 {
    match code {
        ErrorCode::DivByZero => 1,
        ErrorCode::IntDivOverflow => 2,
        ErrorCode::ModByZero => 3,
        ErrorCode::IntModOverflow => 4,
        ErrorCode::StackOverflow => 5,
        ErrorCode::Output => 6,
        ErrorCode::Internal => 7,
        ErrorCode::Type => 8,
        ErrorCode::Value => 9,
        ErrorCode::UndefinedName => 10,
        ErrorCode::NotCallable => 11,
        ErrorCode::WrongArgCount => 12,
        ErrorCode::SizeLimit => 13,
        ErrorCode::Unsupported => 14,
    }
}

/// The bytes of a name that are not ASCII letters or digits, each written as
/// `_` and two hex digits and `_`: `_` is `_5f_`, so no separator built from
/// `_` can be confused with a byte of a name.
#[must_use]
pub fn escape_name(name: &str) -> String {
    let mut escaped = String::with_capacity(name.len());
    for byte in name.bytes() {
        if byte.is_ascii_alphanumeric() {
            escaped.push(char::from(byte));
        } else {
            use std::fmt::Write as _;
            let _ = write!(escaped, "_{byte:02x}_");
        }
    }
    escaped
}

/// `azro_fn_<mangled module and function>` (7): the module name and the
/// function name, both escaped by [`escape_name`], each preceded by its
/// length in bytes, so that no separator built from `_` can be confused with
/// a byte of a name and the mangling is injective.
#[must_use]
pub fn mangle_function(module: &str, function: &str) -> String {
    let module = escape_name(module);
    let function = escape_name(function);
    format!(
        "azro_fn_{}_{}_{}_{}",
        module.len(),
        module,
        function.len(),
        function
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn kinds_and_codes_follow_the_tables() {
        assert_eq!(kind_code(Kind::Invalid), 0);
        assert_eq!(kind_code(Kind::Int), 1);
        // `AZVK_FLOAT` (3.3): the kind the lowering writes above the bit
        // pattern of the double, which `azro_runtime::kind::FLOAT` names 2.
        assert_eq!(kind_code(Kind::Float), 2);
        assert_eq!(kind_code(Kind::Bool), 3);
        assert_eq!(kind_code(Kind::NativeFunction), 10);
        assert_eq!(kind_code(Kind::Str), 17);
        assert_eq!(error_code(ErrorCode::StackOverflow), 5);
        assert_eq!(error_code(ErrorCode::Unsupported), 14);
    }

    #[test]
    fn mangling_is_injective_and_ascii() {
        assert_eq!(escape_name("a_"), "a_5f_");
        assert_eq!(escape_name("main"), "main");
        assert_eq!(escape_name("a.b"), "a_2e_b");
        assert!(escape_name("é").starts_with("_c3_"));
        assert_eq!(mangle_function("arith", "add"), "azro_fn_5_arith_3_add");
        assert_ne!(mangle_function("a", "b_c"), mangle_function("a_b", "c"));
        assert_ne!(mangle_function("a_5f", "b"), mangle_function("a", "5f_b"));
    }

    /// The sentence names every row the backend lowers: the ones of the first
    /// slices, the ones the native entry added (a `str` that crosses an
    /// edge or a boundary, the null value, `not`, the shifts, the three loop
    /// forms), the floats of slice R1d and the comparison of two `str` values
    /// of slice R1e, so that a diagnostic which quotes it does not understate
    /// what compiles.
    #[test]
    fn the_subset_names_the_rows_the_backend_lowers() {
        for row in [
            "int // and % with their errors",
            "a float constant as a double",
            "crossing a block edge or a function boundary",
            "the null value as its box",
            "constant count in 0..=63",
            "not of a bool",
            "int/float/bool/str/none functions",
            "unless",
            "until and repeat with break and continue",
            "the true division / (int / int as a float",
            "the augmented assignments += -= *= /= %= on numbers",
            "the float arithmetic + - * // ** with an int operand converted to a float",
            "the unary - of a float",
            "the comparisons < <= > >= == != of floats",
            "nan differs from everything, itself included",
            "the conversion float(x) of an int or of a string literal",
            "int, bool and str comparisons (two str values by the lexicographic order of their UTF-8 bytes",
        ] {
            assert!(
                SLICE_SUBSET.contains(row),
                "the subset does not name {row:?}"
            );
        }
    }

    /// The names of the runtime services the lowering calls are the C names
    /// of the module of the runtime: a renamed service fails to link.
    #[test]
    fn the_services_are_named_as_the_runtime_exports_them() {
        assert_eq!(R3_PRINT_VALUE, "azro_io_print_value");
        assert_eq!(R5_FLOOR_DIV_I64, "azro_num_floor_div_i64");
        assert_eq!(R6_REM_I64, "azro_num_rem_i64");
        assert_eq!(R7_RAISE, "azro_err_raise");
        assert_eq!(R17_STR_CMP_STATIC, "azro_str_cmp_static");
    }
}
