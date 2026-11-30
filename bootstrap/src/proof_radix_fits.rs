// Copyright Bret Taylor

//! An erased bound v < radix^exponent for mathematical UInt64 values.

use crate::{
    diagnostic::{Code, Diagnostic},
    linear::Linear,
};

use super::{Check, Checker, State, Term};

const WORD_CUTOFF: u128 = 1 << 64;
const MAX_EVIDENCE: usize = 32;

#[derive(Debug)]
pub struct RadixFitSpec {
    pub value: Term,
    pub exponent: Term,
    pub radix: u64,
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct RadixFitEvidence {
    value: Linear,
    exponent: Linear,
    radix: u64,
}

pub(crate) fn concrete_cutoff(exponent: &Linear, radix: u64) -> Option<i128> {
    if !exponent.terms.is_empty() {
        return None;
    }
    let mut steps = u64::try_from(exponent.constant).ok()?;
    let mut cutoff = 1;
    while steps != 0 && cutoff < WORD_CUTOFF {
        cutoff = (cutoff * u128::from(radix)).min(WORD_CUTOFF);
        steps -= 1;
    }
    Some(cutoff as i128)
}

impl Checker<'_> {
    pub(super) fn apply_radix_fit(
        &mut self,
        mut state: State,
        spec: &RadixFitSpec,
        truth: bool,
        old: bool,
    ) -> Check<Vec<State>> {
        let value = self.proof_term(&mut state, &spec.value, old)?;
        let exponent = self.proof_term(&mut state, &spec.exponent, old)?;
        let maximum = Linear::constant(i128::from(u64::MAX));
        for bound in [
            value.clone(),
            maximum.clone().sub(value.clone())?,
            exponent.clone(),
            maximum.sub(exponent.clone())?,
        ] {
            if truth {
                let Some(next) = state.add_fact(bound) else {
                    return Ok(vec![]);
                };
                state = next;
            } else if !self.cache.implies(&state.facts, &bound)? {
                return Ok(vec![state]);
            }
        }
        let cutoff = concrete_cutoff(&exponent, spec.radix);
        if let Some(cutoff) = cutoff {
            let below = Linear::constant(cutoff - 1).sub(value.clone())?;
            if truth {
                return Ok(state.add_fact(below).into_iter().collect());
            }
            if self.cache.search_implication(&state.facts, &below)? {
                return Ok(vec![]);
            }
        }
        let wanted = RadixFitEvidence {
            value,
            exponent,
            radix: spec.radix,
        };
        if truth {
            if !state.radix_fits.contains(&wanted) {
                if state.radix_fits.len() >= MAX_EVIDENCE {
                    return Err(Diagnostic::new(
                        Code::Budget,
                        "radix fit evidence budget exhausted",
                    ));
                }
                state.radix_fits.push(wanted);
            }
        } else {
            let successor = wanted.exponent.clone().add(Linear::constant(1))?;
            for prior in &state.radix_fits {
                self.step()?;
                if prior.radix != wanted.radix {
                    continue;
                }
                let multiplier = if self.equal_index(&state, &prior.exponent, &wanted.exponent)? {
                    1
                } else if self.equal_index(&state, &prior.exponent, &successor)? {
                    i128::from(wanted.radix)
                } else {
                    continue;
                };
                let upper = prior
                    .value
                    .clone()
                    .sub(wanted.value.clone().scale(multiplier)?)?;
                if self.cache.search_implication(&state.facts, &upper)? {
                    return Ok(vec![]);
                }
            }
        }
        Ok(vec![state])
    }
}
