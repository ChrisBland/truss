// Copyright Bret Taylor

//! Check a bounded affine combination of exact radix folds.

use super::{Check, Checker, FoldAlphabet, RangeEquality, State, Term, fold::FoldEvidence};
use crate::linear::Linear;

#[derive(Debug)]
pub struct FoldPairSpec {
    pub local: usize,
    pub start: [Term; 2],
    pub width: u64,
    pub radix: u64,
    pub alphabet: FoldAlphabet,
    pub span: u64,
    pub minimum: [u64; 2],
    pub expected: Term,
}

impl Checker<'_> {
    pub(super) fn apply_fold_pair(
        &mut self,
        mut state: State,
        spec: &FoldPairSpec,
        truth: bool,
        old: bool,
    ) -> Check<Vec<State>> {
        let view = state.local_at(spec.local, old)?.sequence_view()?;
        let count = Linear::constant(i128::from(spec.width));
        let expected = self.proof_term(&mut state, &spec.expected, old)?;
        let mut residues = [Linear::constant(0), Linear::constant(0)];
        for ((position, minimum), output) in spec.start.iter().zip(spec.minimum).zip(&mut residues)
        {
            let start = self.proof_term(&mut state, position, old)?;
            let remaining = view.length.clone().sub(start.clone())?.sub(count.clone())?;
            for bound in [&start, &remaining] {
                if truth {
                    let Some(next) = state.add_fact(bound.clone()) else {
                        return Ok(vec![]);
                    };
                    state = next;
                } else if !self.cache.implies(&state.facts, bound)? {
                    return Ok(vec![state]);
                }
            }
            let point = state
                .sequence_point(&view, start, old)?
                .ok_or("radix_fold_pair needs a tracked byte slice")?;
            let mut known_value = None;
            for known in state.folds.iter().rev() {
                self.step()?;
                if known.radix == spec.radix
                    && known.alphabet == spec.alphabet
                    && self.equal_index(&state, &known.initial, &Linear::constant(0))?
                    && self.equal_index(&state, &known.count, &count)?
                    && self.range_holds(
                        &state,
                        &RangeEquality::bytes(point.clone(), known.point.clone(), count.clone()),
                    )?
                {
                    known_value = Some(known.expected.clone());
                    break;
                }
            }
            let value = match known_value {
                Some(value) => value,
                None if truth => {
                    let value = self.fresh_call_count(&mut state);
                    self.remember_fold(
                        &mut state,
                        FoldEvidence {
                            point,
                            count: count.clone(),
                            initial: Linear::constant(0),
                            radix: spec.radix,
                            alphabet: spec.alphabet,
                            expected: value.clone(),
                        },
                    )?;
                    value
                }
                None => return Ok(vec![state]),
            };
            let residue = value.sub(Linear::constant(i128::from(minimum)))?;
            let upper = Linear::constant(i128::from(spec.span) - 1).sub(residue.clone())?;
            for bound in [&residue, &upper] {
                if truth {
                    let Some(next) = state.add_fact(bound.clone()) else {
                        return Ok(vec![]);
                    };
                    state = next;
                } else if !self.cache.implies(&state.facts, bound)? {
                    return Ok(vec![state]);
                }
            }
            *output = residue;
        }
        let value = residues[0]
            .clone()
            .scale(i128::from(spec.span))?
            .add(residues[1].clone())?;
        if truth {
            let equality = value.sub(expected)?;
            let reverse = equality.clone().scale(-1)?;
            return Ok(state
                .add_fact(equality)
                .and_then(|constrained| constrained.add_fact(reverse))
                .into_iter()
                .collect());
        }
        Ok(if self.equal_index(&state, &value, &expected)? {
            vec![]
        } else {
            vec![state]
        })
    }
}
