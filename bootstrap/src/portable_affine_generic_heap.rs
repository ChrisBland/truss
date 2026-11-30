// Copyright Bret Taylor

use super::{
    Check, Expr, OUTSIDE, Op, Predicate, PrefixProjection, PrefixRhs, PrefixSpec, ProjectionType,
    Projector, Scope, Ty, integer_literal, proof_branch,
};
use crate::proof::Comparison;
use std::collections::BTreeMap;

fn binder(expr: &Expr, name: &str) -> bool {
    matches!(expr, Expr::Name(current) if current == name)
}

fn affine_expression(expr: &Expr, formal: &str) -> Option<(i128, i128)> {
    let Expr::Binary(Op::Add, doubled, offset, _) = expr else {
        return None;
    };
    let Expr::Binary(Op::Multiply, factor, point, _) = doubled.as_ref() else {
        return None;
    };
    if !binder(point, formal) {
        return None;
    }
    let scale = integer_literal(factor)?;
    let offset = integer_literal(offset)?;
    (scale >= 0 && offset >= 0).then_some((scale, offset))
}

fn adjacent_shift<'a>(index: &'a Expr, formal: &str) -> Option<Option<&'a Expr>> {
    if binder(index, formal) {
        return Some(None);
    }
    let Expr::Binary(Op::Add, left, right, _) = index else {
        return None;
    };
    if binder(right, formal) {
        Some(Some(left))
    } else if binder(left, formal) {
        Some(Some(right))
    } else {
        None
    }
}

fn adjacent_successor(base: Option<&Expr>, next: &Expr) -> bool {
    let Some(base) = base else {
        return matches!(next, Expr::Number(1));
    };
    let Expr::Binary(Op::Add, left, right, _) = next else {
        return false;
    };
    matches!(right.as_ref(), Expr::Number(1))
        && match (base, left.as_ref()) {
            (Expr::Name(first), Expr::Name(second)) => first == second,
            (Expr::Number(first), Expr::Number(second)) => first == second,
            _ => false,
        }
}

impl Projector<'_> {
    pub(super) fn affine_model(&self, name: &str) -> Option<(i128, i128)> {
        let model = self
            .models
            .iter()
            .find(|model| model.name == name && model.ranked.is_none())?;
        let [parent] = model.params.as_slice() else {
            return None;
        };
        if super::scalar(&parent.ty, &super::Binders::new()) != Ok(super::WIDE) {
            return None;
        }
        affine_expression(&model.body, &parent.name)
    }

    fn heap_bias(&self, edge: &Expr, name: &str) -> Option<i128> {
        let (scale, offset) = if let Expr::Call {
            path,
            type_arguments,
            args,
            ..
        } = edge
        {
            let [arg] = args.as_slice() else {
                return None;
            };
            if path.len() != 1 || !type_arguments.is_empty() || !binder(arg, name) {
                return None;
            }
            self.affine_model(&path[0])?
        } else {
            affine_expression(edge, name)?
        };
        (scale == 2 && matches!(offset, 1 | 2)).then_some(offset)
    }

    pub(super) fn heap_prefix(
        &self,
        form: &str,
        args: &[Expr],
        scope: &Scope<'_>,
        payloads: &BTreeMap<&str, usize>,
    ) -> Check<Predicate> {
        let (name, extent, clause, witness) = match (form, args) {
            ("forall", [Expr::Name(name), extent, clause]) => (name, extent, clause, None),
            ("instantiate", [Expr::Name(name), extent, clause, witness]) => {
                (name, extent, clause, Some(witness))
            }
            _ => return Err(OUTSIDE.into()),
        };
        if scope.contains_key(name.as_str()) || payloads.contains_key(name.as_str()) {
            return Err(OUTSIDE.into());
        }
        let (work, lower, excluded) = if let Expr::If {
            condition,
            then_block,
            else_block: Some(otherwise),
        } = clause
        {
            if !matches!(proof_branch(otherwise)?, Expr::Bool(true)) {
                return Err(OUTSIDE.into());
            }
            let (minimum, omitted) = match condition.as_ref() {
                Expr::Binary(Op::And, minimum, omitted, _) => {
                    (Some(minimum.as_ref()), Some(omitted.as_ref()))
                }
                Expr::Binary(Op::NotEqual, ..) => (None, Some(condition.as_ref())),
                _ => (Some(condition.as_ref()), None),
            };
            let bound = |part: &Expr, op| {
                let Expr::Binary(found, left, right, _) = part else {
                    return Err(OUTSIDE.into());
                };
                if *found != op || !binder(left, name) {
                    return Err(OUTSIDE.into());
                }
                self.term(right, scope, payloads).map(Box::new)
            };
            let lower = minimum
                .map(|part| bound(part, Op::GreaterEqual))
                .transpose()?;
            let excluded = omitted.map(|part| bound(part, Op::NotEqual)).transpose()?;
            (proof_branch(then_block)?, lower, excluded)
        } else {
            (clause, None, None)
        };
        if lower.is_none()
            && excluded.is_none()
            && let Expr::Binary(op, before, bound, _) = work
            && matches!(
                op,
                Op::Less | Op::LessEqual | Op::Greater | Op::GreaterEqual
            )
            && let Expr::Index(base, index) = before.as_ref()
            && binder(index, name)
            && let Expr::Name(base) = base.as_ref()
            && let Some(&(local, ProjectionType::PlainView { payload: None, .. })) =
                scope.get(base.as_str())
            && let Expr::Name(threshold) = bound.as_ref()
            && scope
                .get(threshold.as_str())
                .is_some_and(|(_, ty)| *ty == super::WIDE)
        {
            let comparison = match op {
                Op::Less => Comparison::Less,
                Op::LessEqual => Comparison::LessEqual,
                Op::Greater => Comparison::Greater,
                Op::GreaterEqual => Comparison::GreaterEqual,
                _ => unreachable!(),
            };
            return Ok(Predicate::SequencePrefix(Box::new(PrefixSpec {
                local,
                storage_offset: None,
                entry: false,
                bound: self.term(extent, scope, payloads)?,
                shift: None,
                projection: PrefixProjection::Integer(Ty::Unsigned(64)),
                comparison,
                rhs: PrefixRhs::Fixed(self.term(bound, scope, payloads)?),
                lower: None,
                excluded: None,
                mask: None,
                witness: witness
                    .map(|value| self.term(value, scope, payloads))
                    .transpose()?,
            })));
        }
        if lower.is_none()
            && excluded.is_none()
            && witness.is_none()
            && let Expr::Binary(Op::LessEqual, left, right, _) = work
            && let Expr::Index(base, first) = left.as_ref()
            && let Expr::Name(base) = base.as_ref()
            && let Expr::Index(same, second) = right.as_ref()
            && binder(same, base)
            && let Some(shift) = adjacent_shift(first, name)
            && let Some(Some(next)) = adjacent_shift(second, name)
            && adjacent_successor(shift, next)
            && let Some(&(local, ProjectionType::PlainView { payload: None, .. })) =
                scope.get(base.as_str())
        {
            return Ok(Predicate::SequencePrefix(Box::new(PrefixSpec {
                local,
                storage_offset: None,
                entry: false,
                bound: self.term(extent, scope, payloads)?,
                shift: shift
                    .map(|offset| self.term(offset, scope, payloads).map(Box::new))
                    .transpose()?,
                projection: PrefixProjection::Integer(Ty::Unsigned(64)),
                comparison: Comparison::LessEqual,
                rhs: PrefixRhs::Adjacent,
                lower: None,
                excluded: None,
                mask: None,
                witness: None,
            })));
        }
        let Expr::Binary(Op::GreaterEqual, before, after, _) = work else {
            return Err(OUTSIDE.into());
        };
        let Expr::Index(keys, parent) = before.as_ref() else {
            return Err(OUTSIDE.into());
        };
        let Expr::Name(keys) = keys.as_ref() else {
            return Err(OUTSIDE.into());
        };
        if !binder(parent, name) {
            return Err(OUTSIDE.into());
        }
        let Expr::Index(same, edge) = after.as_ref() else {
            return Err(OUTSIDE.into());
        };
        if !binder(same, keys) {
            return Err(OUTSIDE.into());
        }
        let child = self.heap_bias(edge, name).ok_or(OUTSIDE)?;
        let &(local, ProjectionType::PlainView { payload: None, .. }) =
            scope.get(keys.as_str()).ok_or(OUTSIDE)?
        else {
            return Err(OUTSIDE.into());
        };
        Ok(Predicate::SequencePrefix(Box::new(PrefixSpec {
            local,
            storage_offset: None,
            entry: false,
            bound: self.term(extent, scope, payloads)?,
            shift: None,
            projection: PrefixProjection::Integer(Ty::Unsigned(64)),
            comparison: Comparison::GreaterEqual,
            rhs: PrefixRhs::HeapChild(child as u8),
            lower,
            excluded,
            mask: None,
            witness: witness
                .map(|witness| self.term(witness, scope, payloads))
                .transpose()?,
        })))
    }
}
