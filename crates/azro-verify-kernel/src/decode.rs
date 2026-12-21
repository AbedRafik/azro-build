//! The binary format of the proof terms, and the canonical encoding of the
//! propositions and of the contexts that the digests are computed on.
//!
//! The format is fixed and versioned: a header of four bytes of magic and a
//! version on two bytes, then exactly one term. Every integer is little-endian
//! and has a fixed width, every node starts with a tag byte, and an input
//! that does not end exactly after its term is refused. The decoder is the
//! only way for bytes to become a term.

use crate::syntax::{Decl, Expr, OwnRule, OwnState, Prop, Term, Type, Weight};

/// The magic of a proof artifact.
pub const MAGIC: [u8; 4] = *b"AZPF";
/// The version of the format that this kernel reads.
pub const FORMAT_VERSION: u16 = 1;

const WEIGHT_BYTES: usize = 16;

#[derive(Debug, Clone, PartialEq, Eq)]
/// Why bytes are not a proof term of this kernel.
pub enum DecodeError {
    /// The bytes are not a term of the format.
    Malformed(&'static str),
    /// The bytes end before the term is complete.
    Truncated(&'static str),
    /// The bytes are in a version of the format that this kernel does not read.
    UnsupportedVersion(u16),
    /// The term is deeper than the bound of the kernel.
    DepthLimit,
    /// The bytes are longer than the bound of the kernel.
    TooLarge,
}

mod tag {
    pub const HYP: u8 = 0x01;
    pub const AXIOM: u8 = 0x02;
    pub const TRUE_I: u8 = 0x03;
    pub const IMPLY_I: u8 = 0x04;
    pub const IMPLY_E: u8 = 0x05;
    pub const AND_I: u8 = 0x06;
    pub const AND_E: u8 = 0x07;
    pub const EQ_I: u8 = 0x08;
    pub const REWRITE: u8 = 0x09;
    pub const BOOL_CASE: u8 = 0x0A;
    pub const ARITH_LE: u8 = 0x0B;
    pub const ARITH_EQ: u8 = 0x0C;
    pub const OWN_STEP: u8 = 0x0D;
    pub const HOLE: u8 = 0x7F;

    pub const P_TRUE: u8 = 0x21;
    pub const P_FALSE: u8 = 0x22;
    pub const P_EQ: u8 = 0x23;
    pub const P_LE: u8 = 0x24;
    pub const P_LT: u8 = 0x25;
    pub const P_AND: u8 = 0x26;
    pub const P_IMPLIES: u8 = 0x27;
    pub const P_OWN: u8 = 0x28;

    pub const E_INT: u8 = 0x41;
    pub const E_BOOL: u8 = 0x42;
    pub const E_VAR: u8 = 0x43;
    pub const E_NEG: u8 = 0x44;
    pub const E_ADD: u8 = 0x45;
    pub const E_SUB: u8 = 0x46;
    pub const E_MUL: u8 = 0x47;
    pub const E_NOT: u8 = 0x48;
    pub const E_AND: u8 = 0x49;
    pub const E_OR: u8 = 0x4A;

    pub const D_HYP: u8 = 0x51;
    pub const D_VAR: u8 = 0x52;
    pub const D_PLACE: u8 = 0x53;
}

struct Reader<'a> {
    rest: &'a [u8],
    depth: u32,
    max_depth: u32,
}

impl<'a> Reader<'a> {
    fn new(bytes: &'a [u8], max_depth: u32) -> Self {
        Self {
            rest: bytes,
            depth: 0,
            max_depth,
        }
    }

    fn take<const N: usize>(&mut self, what: &'static str) -> Result<&'a [u8; N], DecodeError> {
        let (head, tail) = self
            .rest
            .split_first_chunk::<N>()
            .ok_or(DecodeError::Truncated(what))?;
        self.rest = tail;
        Ok(head)
    }

    fn u8(&mut self) -> Result<u8, DecodeError> {
        Ok(self.take::<1>("a byte")?[0])
    }

    fn u16(&mut self) -> Result<u16, DecodeError> {
        Ok(u16::from_le_bytes(*self.take::<2>("a u16")?))
    }

    fn u32(&mut self) -> Result<u32, DecodeError> {
        Ok(u32::from_le_bytes(*self.take::<4>("a u32")?))
    }

    fn i64(&mut self) -> Result<i64, DecodeError> {
        Ok(i64::from_le_bytes(*self.take::<8>("an i64")?))
    }

    fn enter(&mut self) -> Result<Guard, DecodeError> {
        self.depth = self.depth.checked_add(1).ok_or(DecodeError::DepthLimit)?;
        if self.depth > self.max_depth {
            return Err(DecodeError::DepthLimit);
        }
        Ok(Guard)
    }

    fn leave(&mut self, _guard: Guard) {
        self.depth = self.depth.saturating_sub(1);
    }

    fn count(&mut self, item_bytes: usize, what: &'static str) -> Result<usize, DecodeError> {
        let n = self.u32()?;
        let n = usize::try_from(n).map_err(|_| DecodeError::Malformed("a count too large"))?;
        if item_bytes > 0 && n.saturating_mul(item_bytes) > self.rest.len() {
            return Err(DecodeError::Truncated(what));
        }
        Ok(n)
    }

    fn term(&mut self) -> Result<Term, DecodeError> {
        let guard = self.enter()?;
        let t = match self.u8()? {
            tag::HYP => Term::Hyp(self.u32()?),
            tag::AXIOM => Term::Axiom(self.u16()?),
            tag::TRUE_I => Term::TrueI,
            tag::IMPLY_I => {
                let hyp = self.prop()?;
                let body = self.term()?;
                Term::ImplyI {
                    hyp: Box::new(hyp),
                    body: Box::new(body),
                }
            }
            tag::IMPLY_E => {
                let prem = self.prop()?;
                let left = self.term()?;
                let right = self.term()?;
                Term::ImplyE {
                    prem: Box::new(prem),
                    left: Box::new(left),
                    right: Box::new(right),
                }
            }
            tag::AND_I => {
                let left = self.term()?;
                let right = self.term()?;
                Term::AndI {
                    left: Box::new(left),
                    right: Box::new(right),
                }
            }
            tag::AND_E => {
                let left = self.prop()?;
                let right = self.prop()?;
                let side = self.u8()?;
                let take_left = match side {
                    0 => false,
                    1 => true,
                    _ => return Err(DecodeError::Malformed("the side of a conjunction")),
                };
                let conj = self.term()?;
                Term::AndE {
                    left: Box::new(left),
                    right: Box::new(right),
                    take_left,
                    conj: Box::new(conj),
                }
            }
            tag::EQ_I => Term::EqI {
                lhs: Box::new(self.expr()?),
            },
            tag::REWRITE => {
                let hole_type = self.ty()?;
                let motive = self.prop()?;
                let lhs = self.expr()?;
                let rhs = self.expr()?;
                let eq = self.term()?;
                let body = self.term()?;
                Term::Rewrite {
                    hole_type,
                    motive: Box::new(motive),
                    lhs: Box::new(lhs),
                    rhs: Box::new(rhs),
                    eq: Box::new(eq),
                    body: Box::new(body),
                }
            }
            tag::BOOL_CASE => {
                let scrutinee = self.expr()?;
                let then_branch = self.term()?;
                let else_branch = self.term()?;
                Term::BoolCase {
                    scrutinee: Box::new(scrutinee),
                    then_branch: Box::new(then_branch),
                    else_branch: Box::new(else_branch),
                }
            }
            tag::ARITH_LE => Term::ArithLe {
                weights: self.weights()?,
            },
            tag::ARITH_EQ => {
                let upper = self.weights()?;
                let lower = self.weights()?;
                Term::ArithEq { upper, lower }
            }
            tag::OWN_STEP => {
                let code = self.u8()?;
                let rule = OwnRule::from_code(code)
                    .ok_or(DecodeError::Malformed("the code of an ownership rule"))?;
                let place = self.u32()?;
                let premise = self.term()?;
                Term::OwnStep {
                    rule,
                    place,
                    premise: Box::new(premise),
                }
            }
            tag::HOLE => Term::Hole(self.u32()?),
            _ => return Err(DecodeError::Malformed("the tag of a proof term")),
        };
        self.leave(guard);
        Ok(t)
    }

    fn weights(&mut self) -> Result<Vec<Weight>, DecodeError> {
        let n = self.count(WEIGHT_BYTES, "the weights of a certificate")?;
        let mut out = Vec::with_capacity(n);
        for _ in 0..n {
            let hyp = self.u32()?;
            let num = self.i64()?;
            let den = self.i64()?;
            if den == 0 {
                return Err(DecodeError::Malformed("a zero denominator"));
            }
            out.push(Weight { hyp, num, den });
        }
        Ok(out)
    }

    fn prop(&mut self) -> Result<Prop, DecodeError> {
        let guard = self.enter()?;
        let p = match self.u8()? {
            tag::P_TRUE => Prop::True,
            tag::P_FALSE => Prop::False,
            tag::P_EQ => {
                let a = self.expr()?;
                let b = self.expr()?;
                Prop::Eq(Box::new(a), Box::new(b))
            }
            tag::P_LE => {
                let a = self.expr()?;
                let b = self.expr()?;
                Prop::Le(Box::new(a), Box::new(b))
            }
            tag::P_LT => {
                let a = self.expr()?;
                let b = self.expr()?;
                Prop::Lt(Box::new(a), Box::new(b))
            }
            tag::P_AND => {
                let a = self.prop()?;
                let b = self.prop()?;
                Prop::And(Box::new(a), Box::new(b))
            }
            tag::P_IMPLIES => {
                let a = self.prop()?;
                let b = self.prop()?;
                Prop::Implies(Box::new(a), Box::new(b))
            }
            tag::P_OWN => {
                let state = match self.u8()? {
                    0 => OwnState::Init,
                    1 => OwnState::Uninit,
                    _ => return Err(DecodeError::Malformed("the state of an ownership fact")),
                };
                Prop::Own(state, self.u32()?)
            }
            _ => return Err(DecodeError::Malformed("the tag of a proposition")),
        };
        self.leave(guard);
        Ok(p)
    }

    fn expr(&mut self) -> Result<Expr, DecodeError> {
        let guard = self.enter()?;
        let e = match self.u8()? {
            tag::E_INT => Expr::Int(self.i64()?),
            tag::E_BOOL => match self.u8()? {
                0 => Expr::Bool(false),
                1 => Expr::Bool(true),
                _ => return Err(DecodeError::Malformed("a boolean literal")),
            },
            tag::E_VAR => Expr::Var(self.u32()?),
            tag::E_NEG => Expr::Neg(Box::new(self.expr()?)),
            tag::E_ADD => {
                let a = self.expr()?;
                let b = self.expr()?;
                Expr::Add(Box::new(a), Box::new(b))
            }
            tag::E_SUB => {
                let a = self.expr()?;
                let b = self.expr()?;
                Expr::Sub(Box::new(a), Box::new(b))
            }
            tag::E_MUL => {
                let a = self.expr()?;
                let b = self.expr()?;
                Expr::Mul(Box::new(a), Box::new(b))
            }
            tag::E_NOT => Expr::Not(Box::new(self.expr()?)),
            tag::E_AND => {
                let a = self.expr()?;
                let b = self.expr()?;
                Expr::And(Box::new(a), Box::new(b))
            }
            tag::E_OR => {
                let a = self.expr()?;
                let b = self.expr()?;
                Expr::Or(Box::new(a), Box::new(b))
            }
            _ => return Err(DecodeError::Malformed("the tag of an expression")),
        };
        self.leave(guard);
        Ok(e)
    }

    fn ty(&mut self) -> Result<Type, DecodeError> {
        match self.u8()? {
            1 => Ok(Type::Int),
            2 => Ok(Type::Bool),
            _ => Err(DecodeError::Malformed("a type code")),
        }
    }
}

/// A marker that a nested node was entered.
struct Guard;

/// Reads a proof term from the bytes of an artifact. The bound on the depth
/// is applied while the term is read, before a deep term is ever built.
pub fn decode_term(bytes: &[u8], max_depth: u32) -> Result<Term, DecodeError> {
    let mut r = Reader::new(bytes, max_depth);
    if r.take::<4>("the magic")? != &MAGIC {
        return Err(DecodeError::Malformed("the magic of a proof artifact"));
    }
    let version = r.u16()?;
    if version != FORMAT_VERSION {
        return Err(DecodeError::UnsupportedVersion(version));
    }
    let term = r.term()?;
    if !r.rest.is_empty() {
        return Err(DecodeError::Malformed("bytes after the proof term"));
    }
    Ok(term)
}

fn put_u32(out: &mut Vec<u8>, v: u32) {
    out.extend_from_slice(&v.to_le_bytes());
}

fn put_i64(out: &mut Vec<u8>, v: i64) {
    out.extend_from_slice(&v.to_le_bytes());
}

/// Writes the artifact of a proof term: the header and the term.
pub fn encode_artifact(term: &Term, out: &mut Vec<u8>) {
    out.extend_from_slice(&MAGIC);
    out.extend_from_slice(&FORMAT_VERSION.to_le_bytes());
    encode_term(term, out);
}

/// Writes a proof term without its header.
pub fn encode_term(term: &Term, out: &mut Vec<u8>) {
    match term {
        Term::Hyp(l) => {
            out.push(tag::HYP);
            put_u32(out, *l);
        }
        Term::Axiom(id) => {
            out.push(tag::AXIOM);
            out.extend_from_slice(&id.to_le_bytes());
        }
        Term::TrueI => out.push(tag::TRUE_I),
        Term::ImplyI { hyp, body } => {
            out.push(tag::IMPLY_I);
            encode_prop(hyp, out);
            encode_term(body, out);
        }
        Term::ImplyE { prem, left, right } => {
            out.push(tag::IMPLY_E);
            encode_prop(prem, out);
            encode_term(left, out);
            encode_term(right, out);
        }
        Term::AndI { left, right } => {
            out.push(tag::AND_I);
            encode_term(left, out);
            encode_term(right, out);
        }
        Term::AndE {
            left,
            right,
            take_left,
            conj,
        } => {
            out.push(tag::AND_E);
            encode_prop(left, out);
            encode_prop(right, out);
            out.push(u8::from(*take_left));
            encode_term(conj, out);
        }
        Term::EqI { lhs } => {
            out.push(tag::EQ_I);
            encode_expr(lhs, out);
        }
        Term::Rewrite {
            hole_type,
            motive,
            lhs,
            rhs,
            eq,
            body,
        } => {
            out.push(tag::REWRITE);
            encode_type(*hole_type, out);
            encode_prop(motive, out);
            encode_expr(lhs, out);
            encode_expr(rhs, out);
            encode_term(eq, out);
            encode_term(body, out);
        }
        Term::BoolCase {
            scrutinee,
            then_branch,
            else_branch,
        } => {
            out.push(tag::BOOL_CASE);
            encode_expr(scrutinee, out);
            encode_term(then_branch, out);
            encode_term(else_branch, out);
        }
        Term::ArithLe { weights } => {
            out.push(tag::ARITH_LE);
            encode_weights(weights, out);
        }
        Term::ArithEq { upper, lower } => {
            out.push(tag::ARITH_EQ);
            encode_weights(upper, out);
            encode_weights(lower, out);
        }
        Term::OwnStep {
            rule,
            place,
            premise,
        } => {
            out.push(tag::OWN_STEP);
            out.push(rule.code());
            put_u32(out, *place);
            encode_term(premise, out);
        }
        Term::Hole(id) => {
            out.push(tag::HOLE);
            put_u32(out, *id);
        }
    }
}

fn encode_weights(weights: &[Weight], out: &mut Vec<u8>) {
    put_u32(out, weights.len() as u32);
    for w in weights {
        put_u32(out, w.hyp);
        put_i64(out, w.num);
        put_i64(out, w.den);
    }
}

/// Writes the canonical encoding of a proposition.
pub fn encode_prop(prop: &Prop, out: &mut Vec<u8>) {
    match prop {
        Prop::True => out.push(tag::P_TRUE),
        Prop::False => out.push(tag::P_FALSE),
        Prop::Eq(a, b) => {
            out.push(tag::P_EQ);
            encode_expr(a, out);
            encode_expr(b, out);
        }
        Prop::Le(a, b) => {
            out.push(tag::P_LE);
            encode_expr(a, out);
            encode_expr(b, out);
        }
        Prop::Lt(a, b) => {
            out.push(tag::P_LT);
            encode_expr(a, out);
            encode_expr(b, out);
        }
        Prop::And(a, b) => {
            out.push(tag::P_AND);
            encode_prop(a, out);
            encode_prop(b, out);
        }
        Prop::Implies(a, b) => {
            out.push(tag::P_IMPLIES);
            encode_prop(a, out);
            encode_prop(b, out);
        }
        Prop::Own(state, place) => {
            out.push(tag::P_OWN);
            out.push(match state {
                OwnState::Init => 0,
                OwnState::Uninit => 1,
            });
            put_u32(out, *place);
        }
    }
}

/// Writes the canonical encoding of an expression.
pub fn encode_expr(expr: &Expr, out: &mut Vec<u8>) {
    match expr {
        Expr::Int(v) => {
            out.push(tag::E_INT);
            put_i64(out, *v);
        }
        Expr::Bool(b) => {
            out.push(tag::E_BOOL);
            out.push(u8::from(*b));
        }
        Expr::Var(l) => {
            out.push(tag::E_VAR);
            put_u32(out, *l);
        }
        Expr::Neg(a) => {
            out.push(tag::E_NEG);
            encode_expr(a, out);
        }
        Expr::Add(a, b) => {
            out.push(tag::E_ADD);
            encode_expr(a, out);
            encode_expr(b, out);
        }
        Expr::Sub(a, b) => {
            out.push(tag::E_SUB);
            encode_expr(a, out);
            encode_expr(b, out);
        }
        Expr::Mul(a, b) => {
            out.push(tag::E_MUL);
            encode_expr(a, out);
            encode_expr(b, out);
        }
        Expr::Not(a) => {
            out.push(tag::E_NOT);
            encode_expr(a, out);
        }
        Expr::And(a, b) => {
            out.push(tag::E_AND);
            encode_expr(a, out);
            encode_expr(b, out);
        }
        Expr::Or(a, b) => {
            out.push(tag::E_OR);
            encode_expr(a, out);
            encode_expr(b, out);
        }
    }
}

fn encode_type(t: Type, out: &mut Vec<u8>) {
    out.push(match t {
        Type::Int => 1,
        Type::Bool => 2,
    });
}

/// Writes the canonical encoding of a context: the declarations in the order
/// of their levels.
pub fn encode_context(context: &crate::syntax::Context, out: &mut Vec<u8>) {
    put_u32(out, context.decls.len() as u32);
    for decl in &context.decls {
        match decl {
            Decl::Hyp(p) => {
                out.push(tag::D_HYP);
                encode_prop(p, out);
            }
            Decl::Var(t) => {
                out.push(tag::D_VAR);
                encode_type(*t, out);
            }
            Decl::Place => out.push(tag::D_PLACE),
        }
    }
}

/// The canonical encoding of a proposition, as the digests are computed on
/// it.
pub fn prop_bytes(prop: &Prop) -> Vec<u8> {
    let mut out = Vec::new();
    encode_prop(prop, &mut out);
    out
}

/// The canonical encoding of a context, as the digests are computed on it.
pub fn context_bytes(context: &crate::syntax::Context) -> Vec<u8> {
    let mut out = Vec::new();
    encode_context(context, &mut out);
    out
}
