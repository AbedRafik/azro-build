//! The clauses of a function of a verified file into the contract of
//! `azro-analysis`.
//!
//! A clause is an integer or a boolean literal, a parameter by its name,
//! `result` in an `ensures`, `old(p)` for a parameter `p`, the unary `-` and
//! `not`, and `+`, `-`, `*`, the six comparisons, `and` and `or`. Anything
//! else is a translation diagnostic: the clause stays out of the contract
//! and the file fails closed. An `unsafe contract(...)` clause carries a
//! text, not an expression: it is counted and never becomes an obligation.

use azro_analysis::{Clause, Contract, ContractExpr};
use azro_ast::{BinOp, ContractKind, Expr, ExprKind, FnDef, UnaryOp};

use crate::lines::Lines;
use crate::{Outside, TranslationDiagnostic, op_name};

/// The contract of a function and what its translation could not express.
#[derive(Debug)]
pub struct Clauses {
    pub contract: Contract,
    pub diagnostics: Vec<TranslationDiagnostic>,
    pub unsafe_contracts: usize,
}

/// Translates the clauses of `def`.
pub fn translate(def: &FnDef, lines: &Lines) -> Clauses {
    let mut contract = Contract {
        requires: Vec::new(),
        ensures: Vec::new(),
    };
    let mut diagnostics = Vec::new();
    let mut unsafe_contracts = 0;
    let params: Vec<&str> = def.params.iter().map(|param| param.name.as_str()).collect();
    for clause in &def.contracts {
        let position = lines.loc(clause.span.start);
        match clause.kind {
            ContractKind::Requires => match clause_expr(&clause.expr, &params, false) {
                Ok(expr) => contract.requires.push(Clause { position, expr }),
                Err(outside) => {
                    diagnostics.push(TranslationDiagnostic::new(&def.name, outside, lines))
                }
            },
            ContractKind::Ensures => match clause_expr(&clause.expr, &params, true) {
                Ok(expr) => contract.ensures.push(Clause { position, expr }),
                Err(outside) => {
                    diagnostics.push(TranslationDiagnostic::new(&def.name, outside, lines))
                }
            },
            ContractKind::UnsafeContract => unsafe_contracts += 1,
        }
    }
    Clauses {
        contract,
        diagnostics,
        unsafe_contracts,
    }
}

fn clause_expr(expr: &Expr, params: &[&str], allows_result: bool) -> Result<ContractExpr, Outside> {
    let at = expr.span;
    match &expr.node {
        ExprKind::Int(value) => Ok(ContractExpr::Int(*value)),
        ExprKind::Bool(value) => Ok(ContractExpr::Bool(*value)),
        ExprKind::Name(name) if name == "result" => {
            if allows_result {
                Ok(ContractExpr::Result)
            } else {
                Err(Outside::new("`result` outside an `ensures` clause", at))
            }
        }
        ExprKind::Name(name) => match params.iter().position(|param| param == name) {
            Some(index) => Ok(ContractExpr::Param(index)),
            None => Err(Outside::new(
                &format!("`{name}`, which is not a parameter of the function"),
                at,
            )),
        },
        ExprKind::UnaryOp {
            op: UnaryOp::Neg,
            operand,
        } => {
            if let ExprKind::Int(value) = operand.node {
                return value
                    .checked_neg()
                    .map(ContractExpr::Int)
                    .ok_or_else(|| Outside::new("an integer literal out of range", at));
            }
            Ok(ContractExpr::neg(clause_expr(
                operand,
                params,
                allows_result,
            )?))
        }
        ExprKind::UnaryOp {
            op: UnaryOp::Not,
            operand,
        } => Ok(ContractExpr::not(clause_expr(
            operand,
            params,
            allows_result,
        )?)),
        ExprKind::BinOp { left, op, right } => {
            let lhs = clause_expr(left, params, allows_result)?;
            let rhs = clause_expr(right, params, allows_result)?;
            let expr = match op {
                BinOp::Add => ContractExpr::add(lhs, rhs),
                BinOp::Sub => ContractExpr::sub(lhs, rhs),
                BinOp::Mul => ContractExpr::mul(lhs, rhs),
                BinOp::Eq => ContractExpr::eq(lhs, rhs),
                BinOp::Ne => ContractExpr::ne(lhs, rhs),
                BinOp::Lt => ContractExpr::lt(lhs, rhs),
                BinOp::Le => ContractExpr::le(lhs, rhs),
                BinOp::Gt => ContractExpr::gt(lhs, rhs),
                BinOp::Ge => ContractExpr::ge(lhs, rhs),
                BinOp::And => ContractExpr::and(lhs, rhs),
                BinOp::Or => ContractExpr::or(lhs, rhs),
                other => {
                    return Err(Outside::new(
                        &format!("the operator `{}` in a clause", op_name(*other)),
                        at,
                    ));
                }
            };
            Ok(expr)
        }
        ExprKind::Call {
            callee,
            args,
            kwargs,
        } if matches!(&callee.node, ExprKind::Name(name) if name == "old")
            && kwargs.is_empty()
            && args.len() == 1 =>
        {
            match &args[0].node {
                ExprKind::Name(name) => match params.iter().position(|param| param == name) {
                    Some(index) => Ok(ContractExpr::old(ContractExpr::Param(index))),
                    None => Err(Outside::new(
                        &format!("`old({name})`: not a parameter of the function"),
                        at,
                    )),
                },
                _ => Err(Outside::new("`old` of something else than a parameter", at)),
            }
        }
        _ => Err(Outside::new(
            &format!("{} in a clause", super::translate::describe_expr(expr)),
            at,
        )),
    }
}
