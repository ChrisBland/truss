// Copyright Bret Taylor

//! Transport quantified facts through checked equality of their observations.

use super::{
    Check, Checker, Comparison, Linear, LogicalBody, LogicalSequence, LogicalTerm, Prop,
    QuantifiedArgument, QuantifiedBody, QuantifiedSequence, QuantifiedTerm, State,
};

impl Checker<'_> {
    pub(in crate::proof) fn knows_exact_quantified(
        &self,
        state: &State,
        formula: &LogicalBody,
    ) -> bool {
        state
            .quantified
            .iter()
            .any(|known| known.1 && *known.0 == *formula)
    }

    pub(in crate::proof) fn knows_quantified(
        &mut self,
        state: &State,
        requested: &LogicalBody,
    ) -> bool {
        self.knows_signed_quantified(state, requested, true)
    }

    pub(in crate::proof) fn knows_signed_quantified(
        &mut self,
        state: &State,
        requested: &LogicalBody,
        truth: bool,
    ) -> bool {
        if truth
            && !state.prefixes.is_empty()
            && self
                .quantified_prefix_holds(state, requested)
                .unwrap_or(false)
        {
            return true;
        }
        if state.quantified.iter().any(|known| {
            known.1 == truth
                && congruent_formula(&known.0, requested, &|a, b| same_scalar(state, a, b))
        }) {
            return true;
        }
        // An equivalence check can open guarded subformulas. It may use
        // exact hypotheses there without recursively starting a new
        // equivalence search to justify the candidate being compared.
        if self.transporting_quantified {
            return false;
        }
        self.transporting_quantified = true;
        let known = state.quantified.iter().any(|known| {
            known.1 == truth
                && same_formula_shape(&known.0, requested)
                && self
                    .equal_quantified_formula(state.clone(), &known.0, requested, &[])
                    .unwrap_or(false)
        });
        self.transporting_quantified = false;
        known
    }

    fn equal_quantified_term(
        &mut self,
        state: &mut State,
        before: &LogicalTerm,
        after: &LogicalTerm,
        binders: &[Linear],
    ) -> Check<bool> {
        self.step()?;
        if before == after {
            return Ok(true);
        }
        match (before, after) {
            (LogicalTerm::Add(a, b), LogicalTerm::Add(c, d))
            | (LogicalTerm::Subtract(a, b), LogicalTerm::Subtract(c, d))
            | (LogicalTerm::Multiply(a, b), LogicalTerm::Multiply(c, d)) => {
                if self.equal_quantified_term(state, a, c, binders)?
                    && self.equal_quantified_term(state, b, d, binders)?
                {
                    return Ok(true);
                }
            }
            (
                LogicalTerm::Read {
                    sequence: a,
                    index: i,
                    ty,
                    projection,
                },
                LogicalTerm::Read {
                    sequence: b,
                    index: j,
                    ty: next,
                    projection: other,
                },
            ) if a == b
                && ty == next
                && projection == other
                && self.equal_quantified_term(state, i, j, binders)? =>
            {
                return Ok(true);
            }
            (
                LogicalTerm::SequenceRead {
                    sequence: a,
                    index: i,
                    ty,
                    projection,
                },
                LogicalTerm::SequenceRead {
                    sequence: b,
                    index: j,
                    ty: next,
                    projection: other,
                },
            ) if ty == next
                && projection == other
                && self.equal_quantified_term(state, i, j, binders)?
                && self.equal_quantified_sequence(state, a, b, binders)? =>
            {
                return Ok(true);
            }
            _ => {}
        }
        let before = self.eval_quantified_term(state, before, binders)?;
        let after = self.eval_quantified_term(state, after, binders)?;
        Ok(self.equal_index(state, &before, &after)?
            || self.byte_values_equal(state, &before, &after)?
            || self.integer_operations_equal(state, &before, &after)?)
    }

    fn equal_quantified_sequence(
        &mut self,
        state: &mut State,
        before: &LogicalSequence,
        after: &LogicalSequence,
        binders: &[Linear],
    ) -> Check<bool> {
        if congruent_sequence(before, after, &|a, b| same_scalar(state, a, b)) {
            return Ok(true);
        }
        match (before, after) {
            (
                LogicalSequence::Slice {
                    sequence: a,
                    first,
                    end,
                },
                LogicalSequence::Slice {
                    sequence: b,
                    first: start,
                    end: stop,
                },
            ) => Ok(self.equal_quantified_sequence(state, a, b, binders)?
                && self.equal_quantified_term(state, first, start, binders)?
                && self.equal_quantified_term(state, end, stop, binders)?),
            _ => Ok(false),
        }
    }

    /// Transfer is conditional on equality for every admitted index, even
    /// when two reads have the same original allocation. An older observation
    /// is valid at the new version only through an established point equality.
    pub(in crate::proof) fn equal_quantified_formula(
        &mut self,
        mut state: State,
        before: &LogicalBody,
        after: &LogicalBody,
        binders: &[Linear],
    ) -> Check<bool> {
        self.step()?;
        if before == after {
            return Ok(true);
        }
        Ok(match (before, after) {
            (LogicalBody::Compare(op, left, right), LogicalBody::Compare(next, a, b))
                if op == next =>
            {
                self.equal_quantified_term(&mut state, left, a, binders)?
                    && self.equal_quantified_term(&mut state, right, b, binders)?
            }
            (LogicalBody::And(guard, consequent), LogicalBody::And(next, after))
            | (LogicalBody::Or(guard, consequent), LogicalBody::Or(next, after)) => {
                if !self.equal_quantified_formula(state.clone(), guard, next, binders)? {
                    return Ok(false);
                }
                let truth = matches!(before, LogicalBody::And(..));
                for scope in self.assume_quantified(state, guard, binders, truth)? {
                    if !self.equal_quantified_formula(scope, consequent, after, binders)? {
                        return Ok(false);
                    }
                }
                true
            }
            (LogicalBody::If(guard, yes, no), LogicalBody::If(next, then_next, else_next)) => {
                if !self.equal_quantified_formula(state.clone(), guard, next, binders)? {
                    return Ok(false);
                }
                for (truth, source, target) in [(true, yes, then_next), (false, no, else_next)] {
                    for scope in self.assume_quantified(state.clone(), guard, binders, truth)? {
                        if !self.equal_quantified_formula(scope, source, target, binders)? {
                            return Ok(false);
                        }
                    }
                }
                true
            }
            (
                LogicalBody::Quantify {
                    existential,
                    extent,
                    body,
                },
                LogicalBody::Quantify {
                    existential: next,
                    extent: limit,
                    body: consequent,
                },
            ) if existential == next => {
                if !self.equal_quantified_term(&mut state, extent, limit, binders)? {
                    return Ok(false);
                }
                match self.quantified_domain(state, extent, binders)? {
                    Some((domain, binders)) => {
                        self.equal_quantified_formula(domain, body, consequent, &binders)?
                    }
                    None => true,
                }
            }
            _ => false,
        })
    }
}

/// Compare expressions in their current binder context. Proving the free
/// operands equal also proves equality beneath every retained bound index.
fn same_scalar(state: &State, a: &Linear, b: &Linear) -> bool {
    a.clone().sub(b.clone()).is_ok_and(|difference| {
        Checker::known_affine_guard(state, &Prop::Compare(Comparison::Equal, difference))
            == Some(true)
    })
}

fn congruent_term<View: PartialEq>(
    a: &QuantifiedTerm<Linear, View>,
    b: &QuantifiedTerm<Linear, View>,
    same_value: &impl Fn(&Linear, &Linear) -> bool,
) -> bool {
    if a == b {
        return true;
    }
    let term = |left, right| congruent_term(left, right, same_value);
    let sequence = |left, right| congruent_sequence(left, right, same_value);
    match (a, b) {
        (QuantifiedTerm::Free(a), QuantifiedTerm::Free(b)) => same_value(a, b),
        (
            QuantifiedTerm::WordArgument { value: a, ty },
            QuantifiedTerm::WordArgument { value: b, ty: next },
        ) => ty == next && term(a, b),
        (QuantifiedTerm::Add(a, b), QuantifiedTerm::Add(c, d))
        | (QuantifiedTerm::Subtract(a, b), QuantifiedTerm::Subtract(c, d))
        | (QuantifiedTerm::Multiply(a, b), QuantifiedTerm::Multiply(c, d)) => {
            term(a, c) && term(b, d)
        }
        (
            QuantifiedTerm::Read {
                sequence: a,
                index: i,
                ty,
                projection,
            },
            QuantifiedTerm::Read {
                sequence: b,
                index: j,
                ty: next,
                projection: other,
            },
        ) => a == b && ty == next && projection == other && term(i, j),
        (
            QuantifiedTerm::SequenceRead {
                sequence: a,
                index: i,
                ty,
                projection,
            },
            QuantifiedTerm::SequenceRead {
                sequence: b,
                index: j,
                ty: next,
                projection: other,
            },
        ) => ty == next && projection == other && sequence(a, b) && term(i, j),
        (QuantifiedTerm::SequenceLength(a), QuantifiedTerm::SequenceLength(b)) => sequence(a, b),
        (
            QuantifiedTerm::WordOperation {
                operator,
                width,
                left: a,
                right: b,
            },
            QuantifiedTerm::WordOperation {
                operator: op,
                width: bits,
                left: c,
                right: d,
            },
        ) => operator == op && width == bits && term(a, c) && term(b, d),
        (
            QuantifiedTerm::RankedCall {
                binding,
                name,
                arguments: a,
            },
            QuantifiedTerm::RankedCall {
                binding: owner,
                name: function,
                arguments: b,
            },
        ) => {
            binding == owner
                && name == function
                && a.len() == b.len()
                && a.iter().zip(b).all(|(a, b)| match (a, b) {
                    (QuantifiedArgument::Integer(a), QuantifiedArgument::Integer(b)) => term(a, b),
                    (QuantifiedArgument::Sequence(a), QuantifiedArgument::Sequence(b)) => {
                        sequence(a, b)
                    }
                    _ => false,
                })
        }
        _ => false,
    }
}

fn congruent_sequence<View: PartialEq>(
    a: &QuantifiedSequence<Linear, View>,
    b: &QuantifiedSequence<Linear, View>,
    same_value: &impl Fn(&Linear, &Linear) -> bool,
) -> bool {
    if a == b {
        return true;
    }
    let term = |left, right| congruent_term(left, right, same_value);
    let sequence = |left, right| congruent_sequence(left, right, same_value);
    match (a, b) {
        (
            QuantifiedSequence::Singleton { element, value: a },
            QuantifiedSequence::Singleton {
                element: next,
                value: b,
            },
        ) => element == next && term(a, b),
        (
            QuantifiedSequence::Update {
                sequence: a,
                index: i,
                value: x,
            },
            QuantifiedSequence::Update {
                sequence: b,
                index: j,
                value: y,
            },
        ) => sequence(a, b) && term(i, j) && term(x, y),
        (
            QuantifiedSequence::Slice {
                sequence: a,
                first: i,
                end: x,
            },
            QuantifiedSequence::Slice {
                sequence: b,
                first: j,
                end: y,
            },
        ) => sequence(a, b) && term(i, j) && term(x, y),
        (
            QuantifiedSequence::Concat { left: a, right: b },
            QuantifiedSequence::Concat { left: c, right: d },
        ) => sequence(a, c) && sequence(b, d),
        _ => false,
    }
}

/// Compare typed formulas under equality of their free scalar operands.
/// The view, nominal function, and binder identities remain exact.
pub(crate) fn congruent_formula<View: PartialEq>(
    a: &QuantifiedBody<Linear, View>,
    b: &QuantifiedBody<Linear, View>,
    same_value: &impl Fn(&Linear, &Linear) -> bool,
) -> bool {
    if a == b {
        return true;
    }
    let term = |left, right| congruent_term(left, right, same_value);
    let formula = |left, right| congruent_formula(left, right, same_value);
    match (a, b) {
        (QuantifiedBody::Compare(op, a, b), QuantifiedBody::Compare(next, c, d)) => {
            op == next && term(a, c) && term(b, d)
        }
        (QuantifiedBody::And(a, b), QuantifiedBody::And(c, d))
        | (QuantifiedBody::Or(a, b), QuantifiedBody::Or(c, d)) => formula(a, c) && formula(b, d),
        (QuantifiedBody::If(a, b, c), QuantifiedBody::If(d, e, f)) => {
            formula(a, d) && formula(b, e) && formula(c, f)
        }
        (
            QuantifiedBody::Quantify {
                existential,
                extent: a,
                body: b,
            },
            QuantifiedBody::Quantify {
                existential: next,
                extent: c,
                body: d,
            },
        ) => existential == next && term(a, c) && formula(b, d),
        _ => false,
    }
}

/// Limit failed application attempts to terms whose only differences are the
/// observed views. A matching shape never authorizes a proof by itself.
fn same_term_shape(before: &LogicalTerm, after: &LogicalTerm) -> bool {
    match (before, after) {
        (LogicalTerm::WordArgument { value, .. }, other)
        | (other, LogicalTerm::WordArgument { value, .. }) => same_term_shape(value, other),
        (LogicalTerm::Free(_), _) | (_, LogicalTerm::Free(_)) => true,
        (LogicalTerm::SequenceLength(_), LogicalTerm::SequenceLength(_)) => true,
        (
            LogicalTerm::Read {
                index,
                ty,
                projection,
                ..
            },
            LogicalTerm::Read {
                index: other,
                ty: other_ty,
                projection: other_projection,
                ..
            },
        ) => ty == other_ty && projection == other_projection && same_term_shape(index, other),
        (
            LogicalTerm::SequenceRead {
                index,
                ty,
                projection,
                ..
            },
            LogicalTerm::SequenceRead {
                index: other,
                ty: other_ty,
                projection: other_projection,
                ..
            },
        ) => ty == other_ty && projection == other_projection && same_term_shape(index, other),
        (
            LogicalTerm::WordOperation {
                operator,
                width,
                left,
                right,
            },
            LogicalTerm::WordOperation {
                operator: op,
                width: bits,
                left: a,
                right: b,
            },
        ) => {
            operator == op && width == bits && same_term_shape(left, a) && same_term_shape(right, b)
        }
        (LogicalTerm::Add(a, b), LogicalTerm::Add(c, d))
        | (LogicalTerm::Subtract(a, b), LogicalTerm::Subtract(c, d))
        | (LogicalTerm::Multiply(a, b), LogicalTerm::Multiply(c, d)) => {
            same_term_shape(a, c) && same_term_shape(b, d)
        }
        _ => before == after,
    }
}

fn same_formula_shape(before: &LogicalBody, after: &LogicalBody) -> bool {
    match (before, after) {
        (LogicalBody::Compare(op, a, b), LogicalBody::Compare(next, c, d)) => {
            op == next && same_term_shape(a, c) && same_term_shape(b, d)
        }
        (LogicalBody::And(a, b), LogicalBody::And(c, d))
        | (LogicalBody::Or(a, b), LogicalBody::Or(c, d)) => {
            same_formula_shape(a, c) && same_formula_shape(b, d)
        }
        (LogicalBody::If(a, b, c), LogicalBody::If(d, e, f)) => {
            same_formula_shape(a, d) && same_formula_shape(b, e) && same_formula_shape(c, f)
        }
        (
            LogicalBody::Quantify {
                existential,
                extent,
                body,
            },
            LogicalBody::Quantify {
                existential: next,
                extent: limit,
                body: consequent,
            },
        ) => {
            existential == next
                && same_term_shape(extent, limit)
                && same_formula_shape(body, consequent)
        }
        _ => before == after,
    }
}
