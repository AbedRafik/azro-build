//! The rules the second part refused, with the input that distinguishes the
//! two sides, and the conditions the accepted rules need.
//!
//! The table of the pass holds I04, I05, I06, I11 and I12, the two shift
//! identities of I08 and F01 to F08 in the forms that never raise. This file
//! records why the other forms stay out: on the inputs below, the two sides
//! of the refused rule differ, or one of them raises.

#![forbid(unsafe_code)]

use azro_egraph::term::{
    BinOp, Float, Instr, Node, Region, RegionError, ShiftOp, Ty, UnOp, Value, floor_div, floor_rem,
};

fn input(index: u32) -> Node<Instr> {
    Node::Input(index)
}

fn ci(value: i64) -> Node<Instr> {
    Node::ConstInt(value)
}

fn cf(value: f64) -> Node<Instr> {
    Node::ConstFloat(Float::of(value))
}

fn bin(op: BinOp, lhs: Instr, rhs: Instr) -> Node<Instr> {
    Node::Binary { op, lhs, rhs }
}

fn shift(op: ShiftOp, operand: Instr, count: u32) -> Node<Instr> {
    Node::Shift { op, operand, count }
}

fn region(inputs: Vec<Ty>, instrs: Vec<Node<Instr>>, root: Instr) -> Region {
    Region {
        inputs,
        instrs,
        roots: vec![root],
    }
}

/// The values of the two sides on one input of each kind.
fn sides(left: &Region, right: &Region, values: &[Value]) -> (Value, Value) {
    let lhs = left.eval_roots(values).expect("the left side is a region");
    let rhs = right
        .eval_roots(values)
        .expect("the right side is a region");
    (lhs[0], rhs[0])
}

fn bits(value: Value) -> u64 {
    match value {
        Value::Float(f) => f.bits(),
        other => panic!("not a float: {other:?}"),
    }
}

#[test]
fn i05_and_i06_differ_when_the_constant_is_the_smallest_int() {
    // `2^63` as a constant is the smallest int, a negative divisor: the
    // floor division and the remainder take its sign.
    let one = [Value::Int(1)];
    let left = region(
        vec![Ty::Int],
        vec![input(0), ci(1 << 63), bin(BinOp::IFloorDiv, 0, 1)],
        2,
    );
    let right = region(
        vec![Ty::Int],
        vec![input(0), shift(ShiftOp::Right, 0, 63)],
        1,
    );
    assert_eq!(sides(&left, &right, &one), (Value::Int(-1), Value::Int(0)));
    let left = region(
        vec![Ty::Int],
        vec![input(0), ci(1 << 63), bin(BinOp::IMod, 0, 1)],
        2,
    );
    let right = region(
        vec![Ty::Int],
        vec![input(0), ci(i64::MAX), bin(BinOp::BAnd, 0, 1)],
        2,
    );
    assert_eq!(
        sides(&left, &right, &one),
        (Value::Int(i64::MIN + 1), Value::Int(1))
    );
    // I04 stays valid at 63: a multiplication wraps like a shift.
    let left = region(
        vec![Ty::Int],
        vec![input(0), ci(1 << 63), bin(BinOp::IMul, 0, 1)],
        2,
    );
    let right = region(
        vec![Ty::Int],
        vec![input(0), shift(ShiftOp::Left, 0, 63)],
        1,
    );
    for a in [i64::MIN, -3, -1, 0, 1, 3, i64::MAX] {
        assert_eq!(
            sides(&left, &right, &[Value::Int(a)]).0,
            sides(&left, &right, &[Value::Int(a)]).1
        );
    }
}

#[test]
fn i11_does_not_merge_two_shifts_whose_sum_leaves_the_range() {
    // `(a << 63) << 1` would merge into `a << 64`, which raises: the count
    // 64 is refused by the check of a region, and the evaluation of a shift
    // of such a count gives no value.
    let merged = region(
        vec![Ty::Int],
        vec![input(0), shift(ShiftOp::Left, 0, 64)],
        1,
    );
    assert_eq!(
        merged.check(),
        Err(RegionError::ShiftCount {
            instr: 1,
            count: 64
        })
    );
    assert_eq!(ShiftOp::Left.eval(1, 64), None);
    assert_eq!(ShiftOp::Right.eval(1, 64), None);
    // The left side is a value: the two shifts are not one instruction.
    let chain = region(
        vec![Ty::Int],
        vec![
            input(0),
            shift(ShiftOp::Left, 0, 63),
            shift(ShiftOp::Left, 1, 1),
        ],
        2,
    );
    assert_eq!(
        chain.eval_roots(&[Value::Int(-1)]),
        Some(vec![Value::Int(0)])
    );
    // The sum of 63 is accepted: `(a << 62) << 1` is `a << 63`.
    let chain = region(
        vec![Ty::Int],
        vec![
            input(0),
            shift(ShiftOp::Left, 0, 62),
            shift(ShiftOp::Left, 1, 1),
        ],
        2,
    );
    let merged = region(
        vec![Ty::Int],
        vec![input(0), shift(ShiftOp::Left, 0, 63)],
        1,
    );
    for a in [i64::MIN, -3, -1, 0, 1, 3, i64::MAX] {
        assert_eq!(
            sides(&chain, &merged, &[Value::Int(a)]).0,
            sides(&chain, &merged, &[Value::Int(a)]).1
        );
    }
}

#[test]
fn i12_raises_on_a_divisor_of_zero_or_minus_one() {
    assert_eq!(floor_div(i64::MIN, -1), None);
    assert_eq!(floor_rem(i64::MIN, -1), None);
    assert_eq!(floor_div(7, 0), None);
    assert_eq!(floor_rem(7, 0), None);
    // The regions of these forms are outside the subset.
    let by_zero = region(
        vec![Ty::Int],
        vec![input(0), ci(0), bin(BinOp::IFloorDiv, 0, 1)],
        2,
    );
    assert_eq!(
        by_zero.check(),
        Err(RegionError::DivisorCanRaise { instr: 2 })
    );
    let by_minus_one = region(
        vec![Ty::Int],
        vec![input(0), ci(-1), bin(BinOp::IMod, 0, 1)],
        2,
    );
    assert_eq!(
        by_minus_one.check(),
        Err(RegionError::DivisorCanRaise { instr: 2 })
    );
    let by_value = region(
        vec![Ty::Int, Ty::Int],
        vec![input(0), input(1), bin(BinOp::IFloorDiv, 0, 1)],
        2,
    );
    assert_eq!(
        by_value.check(),
        Err(RegionError::DivisorCanRaise { instr: 2 })
    );
    // On every other constant the identity holds, with a negative divisor
    // and the smallest dividend included.
    for divisor in [i64::MIN, -7, -3, -2, 2, 3, i64::MAX] {
        for a in [i64::MIN, -9, -1, 0, 1, 9, i64::MAX] {
            let q = floor_div(a, divisor).expect("the division does not raise");
            let r = floor_rem(a, divisor).expect("the remainder does not raise");
            assert_eq!(
                q.wrapping_mul(divisor).wrapping_add(r),
                a,
                "{a} by {divisor}"
            );
        }
    }
}

#[test]
fn the_float_rules_that_change_bits_are_refused() {
    let floats = |value: f64| [Value::Float(Float::of(value))];
    // `a + 0.0 = a`: a = -0.0 gives +0.0 on the left.
    let left = region(
        vec![Ty::Float],
        vec![input(0), cf(0.0), bin(BinOp::FAdd, 0, 1)],
        2,
    );
    let right = region(vec![Ty::Float], vec![input(0)], 0);
    let (lhs, rhs) = sides(&left, &right, &floats(-0.0));
    assert_ne!(bits(lhs), bits(rhs));
    assert_eq!(bits(lhs), 0.0f64.to_bits());
    // `a - a = 0.0`: a = inf gives NaN on the left.
    let left = region(vec![Ty::Float], vec![input(0), bin(BinOp::FSub, 0, 0)], 1);
    let right = region(vec![Ty::Float], vec![cf(0.0)], 0);
    let (lhs, rhs) = sides(&left, &right, &floats(f64::INFINITY));
    assert!(matches!(lhs, Value::Float(f) if f.is_nan()));
    assert_eq!(bits(rhs), 0.0f64.to_bits());
    // `a * 0.0 = 0.0`: a negative a gives -0.0, an infinite a gives NaN.
    let left = region(
        vec![Ty::Float],
        vec![input(0), cf(0.0), bin(BinOp::FMul, 0, 1)],
        2,
    );
    let (lhs, rhs) = sides(&left, &right, &floats(-1.0));
    assert_ne!(bits(lhs), bits(rhs));
    let (lhs, _) = sides(&left, &right, &floats(f64::INFINITY));
    assert!(matches!(lhs, Value::Float(f) if f.is_nan()));
    // `a == a = true` and `nan = nan`: a NaN is not equal to itself.
    let left = region(vec![Ty::Float], vec![input(0), bin(BinOp::FEq, 0, 0)], 1);
    let right = region(vec![Ty::Float], vec![Node::ConstBool(true)], 0);
    assert_eq!(
        sides(&left, &right, &floats(f64::NAN)),
        (Value::Bool(false), Value::Bool(true))
    );
    assert_ne!(Float::of(f64::NAN), Float::of(-f64::NAN));
}

#[test]
fn the_float_reassociation_and_distributivity_are_refused() {
    let floats = |a: f64, b: f64, c: f64| {
        [
            Value::Float(Float::of(a)),
            Value::Float(Float::of(b)),
            Value::Float(Float::of(c)),
        ]
    };
    let inputs = vec![Ty::Float, Ty::Float, Ty::Float];
    let left = region(
        inputs.clone(),
        vec![
            input(0),
            input(1),
            input(2),
            bin(BinOp::FAdd, 0, 1),
            bin(BinOp::FAdd, 3, 2),
        ],
        4,
    );
    let right = region(
        inputs.clone(),
        vec![
            input(0),
            input(1),
            input(2),
            bin(BinOp::FAdd, 1, 2),
            bin(BinOp::FAdd, 0, 3),
        ],
        4,
    );
    assert_eq!(
        sides(&left, &right, &floats(1.0, 1e100, -1e100)),
        (Value::Float(Float::of(0.0)), Value::Float(Float::of(1.0)))
    );
    let left = region(
        inputs.clone(),
        vec![
            input(0),
            input(1),
            input(2),
            bin(BinOp::FMul, 0, 1),
            bin(BinOp::FMul, 0, 2),
            bin(BinOp::FAdd, 3, 4),
        ],
        5,
    );
    let right = region(
        inputs,
        vec![
            input(0),
            input(1),
            input(2),
            bin(BinOp::FAdd, 1, 2),
            bin(BinOp::FMul, 0, 3),
        ],
        4,
    );
    let (lhs, rhs) = sides(&left, &right, &floats(1e200, 1e200, -1e200));
    assert!(matches!(lhs, Value::Float(f) if f.is_nan()));
    assert_eq!(bits(rhs), 0.0f64.to_bits());
    // `a / 3.0 = a * (1/3)`: the reciprocal is not exact.
    let left = region(
        vec![Ty::Float],
        vec![input(0), cf(3.0), bin(BinOp::FDiv, 0, 1)],
        2,
    );
    let right = region(
        vec![Ty::Float],
        vec![input(0), cf(1.0 / 3.0), bin(BinOp::FMul, 0, 1)],
        2,
    );
    let differing = [0.3, 1.0, 2.0, 3.0, 5.0, 7.0, 1e10, -1.5]
        .into_iter()
        .filter(|a| {
            bits(sides(&left, &right, &[Value::Float(Float::of(*a))]).0)
                != bits(sides(&left, &right, &[Value::Float(Float::of(*a))]).1)
        })
        .count();
    assert!(differing >= 1, "no value distinguishes the two sides");
    eprintln!("{differing} of 8 values distinguish `a / 3.0` from `a * (1/3)`");
}

#[test]
fn the_accepted_float_rules_keep_the_bits_except_for_a_nan() {
    // The two sides of F01 to F07 agree on the small domain, bits against
    // bits, and give two NaNs where the language does not fix the bits.
    let domain = [
        0.0,
        -0.0,
        1.0,
        -1.0,
        0.5,
        2.0,
        f64::INFINITY,
        f64::NEG_INFINITY,
        f64::from_bits(1),
        -f64::from_bits(1),
        f64::MAX,
        f64::from_bits((1u64 << 52) + 1),
        f64::NAN,
        -f64::NAN,
    ];
    let check = |name: &str, left: Vec<Node<Instr>>, right: Vec<Node<Instr>>| {
        let left = region(vec![Ty::Float], left.clone(), left.len() - 1);
        let right = region(vec![Ty::Float], right.clone(), right.len() - 1);
        for a in domain {
            let (lhs, rhs) = sides(&left, &right, &[Value::Float(Float::of(a))]);
            let (Value::Float(x), Value::Float(y)) = (lhs, rhs) else {
                panic!("{name}: not floats");
            };
            assert!(
                x == y || (x.is_nan() && y.is_nan()),
                "{name}: {a} gives {} and {}",
                x.get(),
                y.get()
            );
        }
    };
    check(
        "F01",
        vec![input(0), cf(-0.0), bin(BinOp::FAdd, 0, 1)],
        vec![input(0)],
    );
    check(
        "F02",
        vec![input(0), cf(0.0), bin(BinOp::FSub, 0, 1)],
        vec![input(0)],
    );
    check(
        "F03",
        vec![input(0), cf(1.0), bin(BinOp::FMul, 0, 1)],
        vec![input(0)],
    );
    check(
        "F04",
        vec![input(0), bin(BinOp::FAdd, 0, 0)],
        vec![input(0), cf(2.0), bin(BinOp::FMul, 0, 1)],
    );
    check(
        "F05",
        vec![
            input(0),
            Node::Unary {
                op: UnOp::FNeg,
                operand: 0,
            },
            Node::Unary {
                op: UnOp::FNeg,
                operand: 1,
            },
        ],
        vec![input(0)],
    );
    check(
        "F06 / 2.0",
        vec![input(0), cf(2.0), bin(BinOp::FDiv, 0, 1)],
        vec![input(0), cf(0.5), bin(BinOp::FMul, 0, 1)],
    );
    check(
        "F06 / 1.0",
        vec![input(0), cf(1.0), bin(BinOp::FDiv, 0, 1)],
        vec![input(0)],
    );
}
