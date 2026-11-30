// Copyright Bret Taylor

//! Reconstruct a read-only logical judgment from a resolved source contract.
//!
//! The subject describes entailment from the contract's premises. Compiling
//! the function and verifying its implementation are separate checks.

use super::Checked;
use crate::{
    ir::{Element, Function, Ty},
    portable_logic::{NodeTag, ParameterSort, SubjectBuilder},
    proof::{
        Comparison, Predicate, PrefixProjection, PrefixRhs, PrefixSpec, QuantifiedAction,
        QuantifiedBody, QuantifiedPlace, QuantifiedTerm, Term,
    },
};

const OUTSIDE: &str = "contract is outside the portable read-only judgment fragment";

pub(crate) fn encode(function: &Function) -> Checked<Vec<u8>> {
    if function.host_io || !function.proof.writes.is_empty() || function.borrowed_result.is_some() {
        return Err(OUTSIDE.into());
    }
    let sorts = function.locals[..function.parameters]
        .iter()
        .map(|ty| {
            Ok(match ty {
                Ty::Unsigned(8) => ParameterSort::UInt8,
                Ty::Unsigned(16) => ParameterSort::UInt16,
                Ty::Unsigned(32) => ParameterSort::UInt32,
                Ty::Unsigned(64) => ParameterSort::UInt64,
                Ty::Slice {
                    element: Element::Unsigned(8),
                    mutable: false,
                } => ParameterSort::Bytes,
                Ty::Slice {
                    element: Element::Unsigned(64),
                    mutable: false,
                } => ParameterSort::Words,
                _ => return Err(OUTSIDE.into()),
            })
        })
        .collect::<Checked<Vec<_>>>()?;
    let mut builder = SubjectBuilder::new(&sorts)?;
    let premises = function
        .proof
        .requires
        .iter()
        .map(|predicate| formula(&mut builder, predicate))
        .collect::<Checked<Vec<_>>>()?;
    let (_, ensures) = function.proof.ensures.as_ref().ok_or(OUTSIDE)?;
    let goal = formula(&mut builder, ensures)?;
    builder.finish(&premises, goal)
}

fn formula(builder: &mut SubjectBuilder, predicate: &Predicate) -> Checked<usize> {
    match predicate {
        Predicate::Compare(op, left, right) => {
            let lhs = term(builder, left, sequence_read(right))?;
            let rhs = term(builder, right, sequence_read(left))?;
            comparison(builder, *op, lhs, rhs)
        }
        Predicate::And(left, right) => {
            let left = formula(builder, left)?;
            let right = formula(builder, right)?;
            builder.node(NodeTag::And, left, right)
        }
        Predicate::Quantified(claim) if matches!(&claim.action, QuantifiedAction::Claim) => {
            quantified_formula(builder, &claim.formula, 0)
        }
        Predicate::SequencePrefix(prefix) => prefix_formula(builder, prefix),
        _ => Err(OUTSIDE.into()),
    }
}

fn prefix_formula(builder: &mut SubjectBuilder, prefix: &PrefixSpec) -> Checked<usize> {
    let PrefixSpec {
        local,
        storage_offset: None,
        entry: false,
        bound,
        shift: None,
        projection: PrefixProjection::Integer(Ty::Unsigned(8 | 64)),
        comparison: op,
        rhs: PrefixRhs::Fixed(rhs @ Term::Local(_)),
        lower: None,
        excluded: None,
        mask: None,
        witness: None,
    } = prefix
    else {
        return Err(OUTSIDE.into());
    };
    let extent = term(builder, bound, false)?;
    let index = builder.node(NodeTag::Index, 0, 0)?;
    let lhs = builder.node(NodeTag::Read, *local, index)?;
    let rhs = term(builder, rhs, true)?;
    let body = comparison(builder, *op, lhs, rhs)?;
    builder.node(NodeTag::Forall, extent, body)
}

fn comparison(
    builder: &mut SubjectBuilder,
    comparison: Comparison,
    left: usize,
    right: usize,
) -> Checked<usize> {
    let (tag, left, right) = match comparison {
        Comparison::Less => (NodeTag::Less, left, right),
        Comparison::Greater => (NodeTag::Less, right, left),
        Comparison::LessEqual => (NodeTag::LessEqual, left, right),
        Comparison::GreaterEqual => (NodeTag::LessEqual, right, left),
        Comparison::Equal => (NodeTag::Equal, left, right),
        Comparison::NotEqual => (NodeTag::NotEqual, left, right),
    };
    builder.node(tag, left, right)
}

fn sequence_read(term: &Term) -> bool {
    matches!(
        term,
        Term::Index {
            ty: Ty::Unsigned(8 | 64),
            ..
        }
    )
}

fn term(builder: &mut SubjectBuilder, value: &Term, element: bool) -> Checked<usize> {
    match value {
        Term::Local(slot) => builder.node(
            if element {
                NodeTag::ElementParameter
            } else {
                NodeTag::Parameter
            },
            *slot,
            0,
        ),
        Term::Length(slot) => builder.node(NodeTag::Length, *slot, 0),
        Term::Constant(value) => builder.node(
            NodeTag::Literal,
            usize::from(u16::try_from(*value).map_err(|_| OUTSIDE)?),
            0,
        ),
        Term::Add(left, right) | Term::Subtract(left, right) => {
            let tag = if matches!(value, Term::Add(..)) {
                NodeTag::Add
            } else {
                NodeTag::Subtract
            };
            let left = term(builder, left, false)?;
            let right = term(builder, right, false)?;
            builder.node(tag, left, right)
        }
        Term::Index {
            local,
            index,
            ty: Ty::Unsigned(8 | 64),
        } => {
            let index = term(builder, index, false)?;
            builder.node(NodeTag::Read, *local, index)
        }
        _ => Err(OUTSIDE.into()),
    }
}

fn quantified_formula(
    builder: &mut SubjectBuilder,
    predicate: &QuantifiedBody<Term, QuantifiedPlace>,
    depth: usize,
) -> Checked<usize> {
    match predicate {
        QuantifiedBody::Compare(op, left, right) => {
            let lhs = quantified_term(builder, left, depth, quantified_read(right))?;
            let rhs = quantified_term(builder, right, depth, quantified_read(left))?;
            comparison(builder, *op, lhs, rhs)
        }
        QuantifiedBody::And(left, right) => {
            let left = quantified_formula(builder, left, depth)?;
            let right = quantified_formula(builder, right, depth)?;
            builder.node(NodeTag::And, left, right)
        }
        QuantifiedBody::Quantify {
            existential,
            extent,
            body,
        } => {
            let extent = quantified_term(builder, extent, depth, false)?;
            let body = quantified_formula(builder, body, depth + 1)?;
            let tag = if *existential {
                NodeTag::Exists
            } else {
                NodeTag::Forall
            };
            builder.node(tag, extent, body)
        }
        _ => Err(OUTSIDE.into()),
    }
}

fn quantified_read(term: &QuantifiedTerm<Term, QuantifiedPlace>) -> bool {
    match term {
        QuantifiedTerm::Free(term) => sequence_read(term),
        QuantifiedTerm::Read {
            ty: Ty::Unsigned(8 | 64),
            ..
        } => true,
        _ => false,
    }
}

fn quantified_term(
    builder: &mut SubjectBuilder,
    value: &QuantifiedTerm<Term, QuantifiedPlace>,
    depth: usize,
    element: bool,
) -> Checked<usize> {
    match value {
        QuantifiedTerm::Free(value) => term(builder, value, element),
        QuantifiedTerm::Bound(index) if *index < depth => {
            builder.node(NodeTag::Index, depth - 1 - index, 0)
        }
        QuantifiedTerm::Add(left, right) | QuantifiedTerm::Subtract(left, right) => {
            let tag = if matches!(value, QuantifiedTerm::Add(..)) {
                NodeTag::Add
            } else {
                NodeTag::Subtract
            };
            let left = quantified_term(builder, left, depth, false)?;
            let right = quantified_term(builder, right, depth, false)?;
            builder.node(tag, left, right)
        }
        QuantifiedTerm::Read {
            sequence:
                QuantifiedPlace {
                    local,
                    field: None,
                    old: false,
                    ..
                },
            index,
            ty: Ty::Unsigned(8 | 64),
            projection: None,
        } => {
            let index = quantified_term(builder, index, depth, false)?;
            builder.node(NodeTag::Read, *local, index)
        }
        _ => Err(OUTSIDE.into()),
    }
}
