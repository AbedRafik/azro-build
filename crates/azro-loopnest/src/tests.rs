//! Tests of the crate: equivalence on exhaustive small inputs, refusal of an
//! illegal transformation, guard and fallback.

use crate::eval::{BoundedReport, Fault, Input, Memory, Word, validate_bounded};
use crate::nest::{Base, Elem, Expr, FloatOp, IntOp, Kind, Limits, Loop, Nest, Stmt};
use crate::{
    Affine, AliasPolicy, OutOfSubset, Refused, Rewritten, Transformation, Undecided, analyze, fuse,
    interchange, skew, split, tile,
};

type Init<'a> = &'a dyn Fn(&[i64], usize, i64) -> Vec<Word>;

pub(super) const LIMITS: Limits = Limits {
    max_depth: 3,
    max_params: 8,
    max_bases: 16,
    max_statements: 64,
    max_step: 1024,
};

pub(super) fn base(elem: Elem, len: usize, class: usize) -> Base {
    Base { elem, len, class }
}

pub(super) fn stmt(target: usize, index: Affine, value: Expr) -> Stmt {
    Stmt::new(target, index, value)
}

pub(super) fn read(base: usize, index: Affine) -> Expr {
    Expr::read(base, index)
}

pub(super) fn c(v: i64) -> Affine {
    Affine::constant(v)
}

pub(super) fn i(k: usize) -> Affine {
    Affine::counter(k)
}

pub(super) fn n(p: usize) -> Affine {
    Affine::param(p)
}

pub(super) fn plus(a: Affine, b: Affine) -> Affine {
    a.add(&b).unwrap()
}

pub(super) fn lp(lower: Affine, upper: Affine) -> Loop {
    Loop::new(lower, upper)
}

pub(super) fn nest(bases: Vec<Base>, loops: Vec<Loop>, body: Vec<Stmt>) -> Nest {
    Nest {
        params: 8,
        bases,
        loops,
        body,
        proven_distinct: Vec::new(),
    }
}

fn product(ranges: &[Vec<i64>]) -> Vec<Vec<i64>> {
    let mut out = vec![Vec::new()];
    for range in ranges {
        let mut next = Vec::new();
        for prefix in &out {
            for x in range {
                let mut prefix = prefix.clone();
                prefix.push(*x);
                next.push(prefix);
            }
        }
        out = next;
    }
    out
}

fn default_values(params: &[i64], base: usize, len: i64) -> Vec<Word> {
    (0..len)
        .map(|k| {
            Word::Int((k * 7 + base as i64 * 3 + params.iter().sum::<i64>() * 5).rem_euclid(5) - 2)
        })
        .collect()
}

/// One input per choice of the parameters, with one object per class and
/// lists filled by `init`.
fn inputs_with(nest: &Nest, ranges: &[Vec<i64>], init: Init<'_>) -> Vec<Input> {
    let mut out = Vec::new();
    for params in product(ranges) {
        let mut memory = Memory {
            objects: vec![Vec::new(); nest.bases.len()],
        };
        for (b, info) in nest.bases.iter().enumerate() {
            memory.objects[info.class] = init(&params, b, params[info.len]);
        }
        let objects = (0..nest.bases.len()).collect();
        out.push(Input {
            params,
            objects,
            memory,
        });
    }
    out
}

fn inputs(nest: &Nest, ranges: &[Vec<i64>]) -> Vec<Input> {
    inputs_with(nest, ranges, &default_values)
}

fn assert_equivalent(original: &Nest, rewritten: &Rewritten, ranges: &[Vec<i64>]) -> BoundedReport {
    let inputs = inputs(original, ranges);
    let report = validate_bounded(original, rewritten, &inputs);
    assert!(
        report.mismatches.is_empty(),
        "mismatches at {:?}",
        report.mismatches
    );
    assert_eq!(report.equivalent, report.inputs);
    report
}

/// `for i in 0..n: a[i] = b[i]`
pub(super) fn copy_nest() -> Nest {
    nest(
        vec![base(Elem::Int, 0, 0), base(Elem::Int, 0, 1)],
        vec![lp(c(0), n(0))],
        vec![stmt(0, i(0), read(1, i(0)))],
    )
}

/// `for i in 1..n: a[i] = a[i - 1] + 1`
pub(super) fn shift_nest() -> Nest {
    let value = Expr::int(IntOp::Add, read(0, plus(i(0), c(-1))), Expr::ConstInt(1));
    nest(
        vec![base(Elem::Int, 0, 0)],
        vec![lp(c(1), n(0))],
        vec![stmt(0, i(0), value)],
    )
}

/// `for i in 0..n: for j in 0..n: a[i + j] = b[i + j] + 1` (`a` and `b` have
/// length `m`, the second parameter).
pub(super) fn sum_nest() -> Nest {
    let index = plus(i(0), i(1));
    let value = Expr::int(IntOp::Add, read(1, index.clone()), Expr::ConstInt(1));
    nest(
        vec![base(Elem::Int, 1, 0), base(Elem::Int, 1, 1)],
        vec![lp(c(0), n(0)), lp(c(0), n(0))],
        vec![stmt(0, index, value)],
    )
}

/// `for i in 0..n: for j in 0..n: a[i + j] = a[i + j + 1]`
pub(super) fn wave_nest() -> Nest {
    let index = plus(i(0), i(1));
    nest(
        vec![base(Elem::Int, 1, 0)],
        vec![lp(c(0), n(0)), lp(c(0), n(0))],
        vec![stmt(0, index.clone(), read(0, plus(index, c(1))))],
    )
}

/// `for i in 0..n: for j in i..n: a[j] = a[j] + 1`
pub(super) fn trapezoid_nest() -> Nest {
    let value = Expr::int(IntOp::Add, read(0, i(1)), Expr::ConstInt(1));
    nest(
        vec![base(Elem::Int, 0, 0)],
        vec![lp(c(0), n(0)), lp(i(0), n(0))],
        vec![stmt(0, i(1), value)],
    )
}

/// `for i in 0..n: s[0] = s[0] op x[i]`
pub(super) fn accumulate(elem: Elem, int_op: IntOp, float_op: FloatOp, source: usize) -> Nest {
    let value = match elem {
        Elem::Int => Expr::int(int_op, read(0, c(0)), read(source, i(0))),
        Elem::Float => Expr::float(float_op, read(0, c(0)), read(source, i(0))),
    };
    nest(
        vec![base(elem, 1, 0), base(elem, 0, 1)],
        vec![lp(c(0), n(0))],
        vec![stmt(0, c(0), value)],
    )
}

fn violated(err: &Refused) -> bool {
    matches!(err, Refused::Violated { .. })
}

#[test]
fn affine_compose_and_display() {
    let e = plus(plus(c(3), i(0)), n(1));
    let composed = e.compose(&[times(i(1), 2), c(5)]).unwrap();
    assert_eq!(composed.evaluate(&[0, 7], &[1, 4]), Some(3 + 14 + 4));
    assert_eq!(format!("{e}"), "3 + i0 + n1");
    assert_eq!(
        format!("{}", Affine::constant(-2).divided_by(3)),
        "(-2) / 3"
    );
    let (low, high) = plus(i(0), n(0))
        .param_range(&[(vec![c(1)], vec![c(4)])])
        .unwrap();
    assert_eq!(low, vec![plus(c(1), n(0))]);
    assert_eq!(high, vec![plus(c(4), n(0))]);
}

fn times(e: Affine, k: i64) -> Affine {
    e.scale(k).unwrap()
}

#[test]
fn dependence_lattice_and_reductions() {
    let shift = shift_nest();
    let analysis = analyze(&shift, &LIMITS, AliasPolicy::Conservative).unwrap();
    assert!(analysis.reductions.is_empty());
    assert_eq!(analysis.dependences.len(), 1);
    let dep = &analysis.dependences[0];
    assert_eq!(dep.alpha, vec![1]);
    assert_eq!(dep.delta, -1);
    assert!(dep.contains(&[-1]));
    assert!(!dep.contains(&[1]));

    let int_reduction = accumulate(Elem::Int, IntOp::Add, FloatOp::Add, 1);
    // The accumulator and the list are two distinct objects.
    let analysis = analyze(&int_reduction, &LIMITS, AliasPolicy::GuardIdentity).unwrap();
    assert_eq!(analysis.reductions, vec![0]);
    assert_eq!(int_reduction.accesses()[0].update, Some(IntOp::Add));
    assert!(analysis.dependences.is_empty());

    let float_sum = accumulate(Elem::Float, IntOp::Add, FloatOp::Add, 1);
    let analysis = analyze(&float_sum, &LIMITS, AliasPolicy::GuardIdentity).unwrap();
    assert!(analysis.reductions.is_empty());
    assert!(!analysis.dependences.is_empty());
    let accesses = float_sum.accesses();
    // The update of a float is not a reduction: it keeps its order.
    assert_eq!(accesses[0].update, None);
    assert_eq!(accesses[0].kind, Kind::Read);
}

#[test]
fn undecided_and_out_of_subset_are_refused() {
    // a[i] = a[2 * i]: the two index functions have different coefficients.
    let gather = nest(
        vec![base(Elem::Int, 0, 0)],
        vec![lp(c(0), n(0))],
        vec![stmt(0, i(0), read(0, times(i(0), 2)))],
    );
    assert_eq!(
        tile(&gather, &[2], &LIMITS, AliasPolicy::Conservative),
        Err(Refused::Undecided {
            reason: Undecided::UnequalCoefficients,
            first: 0,
            second: 0
        })
    );

    let mut deep = sum_nest();
    deep.loops.push(lp(c(0), n(0)));
    deep.loops.push(lp(c(0), n(0)));
    assert_eq!(
        tile(&deep, &[2], &LIMITS, AliasPolicy::Conservative),
        Err(Refused::OutOfSubset(OutOfSubset::TooDeep))
    );

    let mut divided = copy_nest();
    divided.body[0].index = i(0).divided_by(2);
    assert_eq!(
        tile(&divided, &[2], &LIMITS, AliasPolicy::Conservative),
        Err(Refused::OutOfSubset(OutOfSubset::Divided))
    );

    let mut stepped = copy_nest();
    stepped.loops[0].step = 2;
    assert_eq!(
        tile(&stepped, &[2], &LIMITS, AliasPolicy::Conservative),
        Err(Refused::NonUnitStep { level: 0 })
    );

    let mut typed = copy_nest();
    typed.body[0].value = Expr::ConstFloat(1.0);
    assert_eq!(
        analyze(&typed, &LIMITS, AliasPolicy::Conservative),
        Err(Refused::OutOfSubset(OutOfSubset::TypeMismatch { stmt: 0 }))
    );
}

#[test]
fn interchange_is_equivalent_on_exhaustive_inputs() {
    let original = sum_nest();
    // `a` and `b` are two distinct lists: the guard checks it at run time.
    let rewritten = interchange(&original, 0, 1, &LIMITS, AliasPolicy::GuardIdentity).unwrap();
    assert_eq!(
        rewritten.transformation,
        Transformation::Interchange { p: 0, q: 1 }
    );
    assert_eq!(rewritten.counter_map, vec![i(1), i(0)]);
    assert_eq!(rewritten.nest.depth(), 2);
    let report = assert_equivalent(
        &original,
        &rewritten,
        &[vec![0, 1, 2, 3], (0..=9).collect()],
    );
    assert!(
        report.fallbacks > 0,
        "the inputs where the lists are too short must take the fallback"
    );
    assert!(
        report.fallbacks < report.inputs,
        "the inputs where the guard holds must take the fast path"
    );
}

#[test]
fn interchange_is_refused_when_it_reverses_a_dependence() {
    let original = wave_nest();
    let err = interchange(&original, 0, 1, &LIMITS, AliasPolicy::GuardIdentity).unwrap_err();
    assert!(violated(&err), "{err:?}");
    let Refused::Violated { distance, .. } = err else {
        panic!()
    };
    assert!(original.accesses().len() == 2);
    assert!(distance[0] > 0 && distance[1] < 0, "{distance:?}");
    assert_eq!(
        interchange(&original, 0, 0, &LIMITS, AliasPolicy::GuardIdentity),
        Err(Refused::NotALoopPair)
    );
    assert_eq!(
        interchange(&original, 1, 0, &LIMITS, AliasPolicy::GuardIdentity),
        Err(Refused::NotALoopPair)
    );
    // The bound of the inner loop uses the counter of the outer loop.
    let trapezoid = trapezoid_nest();
    assert_eq!(
        interchange(&trapezoid, 0, 1, &LIMITS, AliasPolicy::GuardIdentity),
        Err(Refused::BoundUsesMovedCounter {
            level: 1,
            counter: 0
        })
    );
}

#[test]
fn skew_keeps_the_order_on_a_trapezoid_then_tile() {
    let original = trapezoid_nest();
    let skewed = skew(&original, 0, 1, 1, &LIMITS, AliasPolicy::Conservative).unwrap();
    assert_eq!(
        skewed.transformation,
        Transformation::Skew {
            p: 0,
            q: 1,
            factor: 1
        }
    );
    assert_eq!(skewed.counter_map[1], plus(i(1), times(i(0), -1)));
    assert_eq!(skewed.nest.loops[1].lowers, vec![times(i(0), 2)]);
    assert_eq!(skewed.nest.loops[1].uppers, vec![plus(n(0), i(0))]);
    assert_equivalent(&original, &skewed, &[vec![0, 1, 2, 3, 4]]);

    let tiled = tile(&skewed.nest, &[2, 2], &LIMITS, AliasPolicy::Conservative).unwrap();
    assert_eq!(tiled.nest.depth(), 4);
    assert_eq!(tiled.nest.loops[0].step, 2);
    assert_eq!(tiled.nest.loops[1].step, 2);
    assert_equivalent(&skewed.nest, &tiled, &[vec![0, 1, 2, 3, 4, 5]]);
}

#[test]
fn skew_refuses_a_bad_factor_or_pair() {
    let original = sum_nest();
    assert_eq!(
        skew(&original, 0, 1, 0, &LIMITS, AliasPolicy::Conservative),
        Err(Refused::BadSkewFactor)
    );
    assert_eq!(
        skew(&original, 0, 1, 1 << 21, &LIMITS, AliasPolicy::Conservative),
        Err(Refused::BadSkewFactor)
    );
    assert_eq!(
        skew(&original, 1, 1, 1, &LIMITS, AliasPolicy::Conservative),
        Err(Refused::NotALoopPair)
    );
    // A skew by a factor of -2 on the nest whose inner loop starts at i.
    let trapezoid = trapezoid_nest();
    let skewed = skew(&trapezoid, 0, 1, -2, &LIMITS, AliasPolicy::Conservative).unwrap();
    assert_equivalent(&trapezoid, &skewed, &[vec![0, 1, 2, 3, 4]]);
}

#[test]
fn tile_is_equivalent_on_exhaustive_inputs() {
    let original = shift_nest();
    let tiled = tile(&original, &[2], &LIMITS, AliasPolicy::Conservative).unwrap();
    assert_eq!(
        tiled.transformation,
        Transformation::Tile { tiles: vec![2] }
    );
    assert_eq!(tiled.nest.depth(), 2);
    assert_eq!(tiled.nest.loops[0].step, 2);
    assert_eq!(tiled.nest.loops[0].uppers, vec![plus(n(0), c(-1))]);
    assert_eq!(
        tiled.nest.loops[1].uppers,
        vec![c(2), plus(plus(n(0), times(i(0), -1)), c(-1))]
    );
    assert_eq!(tiled.counter_map, vec![plus(plus(c(1), i(0)), i(1))]);
    // Every memory of at most three elements over {-1, 0, 1}.
    let tiny = |params: &[i64], b: usize, len: i64| -> Vec<Word> {
        let len = len.min(3);
        let mut words = Vec::new();
        for k in 0..len {
            words.push(Word::Int(
                (params[0] * 3 + b as i64 + k * 2).rem_euclid(3) - 1,
            ));
        }
        words
    };
    let inputs = inputs_with(&original, &[vec![0, 1, 2, 3]], &tiny);
    let report = validate_bounded(&original, &tiled, &inputs);
    assert_eq!(report.inputs, 4);
    assert_eq!(report.mismatches, Vec::<usize>::new());

    let cube = sum_nest();
    let mut cube3 = cube.clone();
    cube3.loops.push(lp(c(0), n(0)));
    cube3.body[0].index = plus(plus(i(0), i(1)), i(2));
    cube3.body[0].value = Expr::int(
        IntOp::Add,
        read(1, plus(plus(i(0), i(1)), i(2))),
        Expr::ConstInt(1),
    );
    let tiled3 = tile(&cube3, &[2, 2, 2], &LIMITS, AliasPolicy::GuardIdentity).unwrap();
    assert_eq!(tiled3.nest.depth(), 6);
    assert_equivalent(&cube3, &tiled3, &[vec![0, 1, 2], (0..=7).collect()]);
    let interchanged = interchange(&cube3, 0, 2, &LIMITS, AliasPolicy::GuardIdentity).unwrap();
    assert_equivalent(&cube3, &interchanged, &[vec![0, 1, 2], (0..=7).collect()]);
}

#[test]
fn tile_is_refused_when_it_reverses_a_dependence() {
    let original = wave_nest();
    let err = tile(&original, &[2, 2], &LIMITS, AliasPolicy::Conservative).unwrap_err();
    assert!(violated(&err), "{err:?}");
    // Tiling the outer loop only keeps the order.
    assert!(tile(&original, &[2], &LIMITS, AliasPolicy::Conservative).is_ok());
    assert_eq!(
        tile(&original, &[], &LIMITS, AliasPolicy::Conservative),
        Err(Refused::BadTile)
    );
    assert_eq!(
        tile(&original, &[2, 2, 2], &LIMITS, AliasPolicy::Conservative),
        Err(Refused::BadTile)
    );
    assert_eq!(
        tile(&original, &[1, 2], &LIMITS, AliasPolicy::Conservative),
        Err(Refused::BadTile)
    );
    assert_eq!(
        tile(&original, &[2, 65], &LIMITS, AliasPolicy::Conservative),
        Err(Refused::BadTile)
    );
    let mut bounded = original.clone();
    bounded.loops[0].lowers.push(c(0));
    assert_eq!(
        tile(&bounded, &[2], &LIMITS, AliasPolicy::Conservative),
        Err(Refused::SeveralLowerBounds)
    );
    // The tiles of a trapezoidal loop start at its diagonal: a column of the
    // list is then visited out of order. The conservative policy sees the
    // read of `b` and the write of `a` as a dependence.
    let trapezoid = nest(
        vec![base(Elem::Int, 0, 0), base(Elem::Int, 0, 1)],
        vec![lp(c(0), n(0)), lp(i(0), n(0))],
        vec![stmt(0, i(1), read(1, i(1)))],
    );
    let err = tile(&trapezoid, &[2, 2], &LIMITS, AliasPolicy::Conservative).unwrap_err();
    assert!(violated(&err), "{err:?}");
}

#[test]
fn fuse_is_equivalent_and_reductions_commute() {
    let first = accumulate(Elem::Int, IntOp::Add, FloatOp::Add, 1);
    let second = accumulate(Elem::Int, IntOp::Add, FloatOp::Add, 1);
    let fused = fuse(&first, &second, &LIMITS, AliasPolicy::GuardIdentity).unwrap();
    assert_eq!(fused.transformation, Transformation::Fuse);
    assert_eq!(fused.nest.body.len(), 2);
    assert_eq!(fused.dependences.len(), 0);
    // The second parameter is the length of the accumulator: it is 1.
    // An addition then a multiplication would not commute: the fusion is refused.
    let product = accumulate(Elem::Int, IntOp::Mul, FloatOp::Mul, 1);
    assert!(violated(
        &fuse(&first, &product, &LIMITS, AliasPolicy::GuardIdentity).unwrap_err()
    ));
    assert_equivalent(&first, &fused, &[vec![0, 1, 2, 3, 4], vec![1]]);

    let a = copy_nest();
    let mut b = copy_nest();
    b.body[0] = stmt(1, i(0), read(0, i(0)));
    let fused = fuse(&a, &b, &LIMITS, AliasPolicy::GuardIdentity).unwrap();
    assert_equivalent(&a, &fused, &[vec![0, 1, 2, 3, 4]]);
}

#[test]
fn fuse_is_refused_when_it_reverses_a_dependence() {
    let first = copy_nest();
    let mut second = copy_nest();
    second.body[0] = stmt(1, i(0), read(0, plus(i(0), c(1))));
    let err = fuse(&first, &second, &LIMITS, AliasPolicy::GuardIdentity).unwrap_err();
    assert!(violated(&err), "{err:?}");
    let Refused::Violated {
        first: f,
        second: s,
        distance,
    } = err
    else {
        panic!()
    };
    assert_eq!((f, s), (0, 1));
    assert_eq!(distance, vec![-1]);

    let float_first = accumulate(Elem::Float, IntOp::Add, FloatOp::Add, 1);
    let float_second = accumulate(Elem::Float, IntOp::Sub, FloatOp::Sub, 1);
    let err = fuse(
        &float_first,
        &float_second,
        &LIMITS,
        AliasPolicy::GuardIdentity,
    )
    .unwrap_err();
    assert!(violated(&err), "{err:?}");

    let mut other = copy_nest();
    other.loops[0].uppers.push(c(3));
    assert_eq!(
        fuse(&first, &other, &LIMITS, AliasPolicy::GuardIdentity),
        Err(Refused::DifferentLoops)
    );
}

#[test]
fn split_is_equivalent_and_refused() {
    // c[i] = a[i + 1]; a[i] = b[i]: the first half reads the old a.
    let legal = nest(
        vec![
            base(Elem::Int, 0, 0),
            base(Elem::Int, 0, 1),
            base(Elem::Int, 0, 2),
        ],
        vec![lp(c(0), plus(n(0), c(-1)))],
        vec![
            stmt(2, i(0), read(0, plus(i(0), c(1)))),
            stmt(0, i(0), read(1, i(0))),
        ],
    );
    let split_nest = split(&legal, 1, &LIMITS, AliasPolicy::Conservative).unwrap();
    assert_eq!(split_nest.transformation, Transformation::Split { at: 1 });
    assert_eq!(split_nest.nest.body.len(), 1);
    assert_eq!(split_nest.second.as_ref().unwrap().body.len(), 1);
    assert_equivalent(&legal, &split_nest, &[vec![0, 1, 2, 3, 4]]);

    // c[i] = a[i - 1]; a[i] = b[i]: the first half reads the new a.
    let illegal = nest(
        vec![
            base(Elem::Int, 0, 0),
            base(Elem::Int, 0, 1),
            base(Elem::Int, 0, 2),
        ],
        vec![lp(c(1), n(0))],
        vec![
            stmt(2, i(0), read(0, plus(i(0), c(-1)))),
            stmt(0, i(0), read(1, i(0))),
        ],
    );
    let err = split(&illegal, 1, &LIMITS, AliasPolicy::Conservative).unwrap_err();
    assert!(violated(&err), "{err:?}");
    assert_eq!(
        split(&illegal, 0, &LIMITS, AliasPolicy::Conservative),
        Err(Refused::BadSplit)
    );
    assert_eq!(
        split(&illegal, 2, &LIMITS, AliasPolicy::Conservative),
        Err(Refused::BadSplit)
    );
}

#[test]
fn guard_falls_back_on_alias_and_on_large_parameters() {
    // a and b may be the same list: the identity guard sends it to the fallback.
    let original = sum_nest();
    let rewritten = interchange(&original, 0, 1, &LIMITS, AliasPolicy::GuardIdentity).unwrap();
    assert_eq!(rewritten.guard.distinct, vec![(0, 1)]);
    let ranges = [vec![0, 1, 2], (0..=5).collect()];
    let mut aliased = inputs(&original, &ranges);
    for input in &mut aliased {
        input.objects[1] = 0;
    }
    let report = validate_bounded(&original, &rewritten, &aliased);
    assert_eq!(report.fallbacks, report.inputs);
    assert_eq!(report.mismatches, Vec::<usize>::new());

    let copy = copy_nest();
    let tiled = tile(&copy, &[2], &LIMITS, AliasPolicy::GuardIdentity).unwrap();
    assert_eq!(tiled.guard.distinct, vec![(0, 1)]);
    let mut large = inputs(&copy, &[vec![0, 1, 2, 3, 4, 5]]);
    large[0].params[0] = i64::MAX;
    let report = validate_bounded(&copy, &tiled, &large);
    assert_eq!(report.fallbacks, 1);
    assert_eq!(report.mismatches, Vec::<usize>::new());

    let analysis = analyze(&copy, &LIMITS, AliasPolicy::GuardIdentity).unwrap();
    assert_eq!(analysis.guard_pairs, vec![(0, 1)]);
}

#[test]
fn conservative_policy_and_proven_distinct_pairs() {
    let mut copy = copy_nest();
    copy.body[0] = stmt(0, i(0), read(1, plus(i(0), c(1))));
    let analysis = analyze(&copy, &LIMITS, AliasPolicy::Conservative).unwrap();
    assert_eq!(analysis.dependences.len(), 1);
    let mut proven = copy.clone();
    proven.proven_distinct = vec![(0, 1)];
    let analysis = analyze(&proven, &LIMITS, AliasPolicy::Conservative).unwrap();
    assert!(analysis.dependences.is_empty());
    assert!(analysis.guard_pairs.is_empty());
}

#[test]
fn wrap_values_equivalent() {
    let original = copy_nest();
    let mut wrapping = original.clone();
    wrapping.body[0].value = Expr::int(IntOp::Mul, read(1, i(0)), Expr::ConstInt(3));
    let tiled = tile(&wrapping, &[3], &LIMITS, AliasPolicy::GuardIdentity).unwrap();
    let inputs = inputs_with(&wrapping, &[vec![4]], &|_, _, _| {
        vec![
            Word::Int(i64::MAX),
            Word::Int(i64::MIN),
            Word::Int(1),
            Word::Int(-1),
        ]
    });
    let report = validate_bounded(&wrapping, &tiled, &inputs);
    assert_eq!(report.mismatches, Vec::<usize>::new());
    let memory = crate::eval::run(&wrapping, &inputs[0]).unwrap();
    assert_eq!(memory.objects[0][0], Word::Int(i64::MAX.wrapping_mul(3)));
}

#[test]
fn faults_are_reported_and_compared() {
    let original = shift_nest();
    let mut short = inputs(&original, &[vec![3]]);
    short[0].memory.objects[0].truncate(2);
    let err = crate::eval::run(&original, &short[0]).unwrap_err();
    assert_eq!(
        err,
        Fault::OutOfBounds {
            stmt: 0,
            base: 0,
            index: 2
        }
    );
    let tiled = tile(&original, &[2], &LIMITS, AliasPolicy::Conservative).unwrap();
    // The guard trusts the length parameter: the fast path runs and stops on
    // the same fault as the original nest.
    let report = validate_bounded(&original, &tiled, &short);
    assert_eq!(report.fallbacks, 0);
    assert_eq!(report.mismatches, Vec::<usize>::new());
}
