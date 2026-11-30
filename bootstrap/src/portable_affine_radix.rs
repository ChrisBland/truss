// Copyright Bret Taylor

//! Scalar radix bounds with explicit affine proof obligations.

use std::collections::BTreeMap;

use super::{
    Check, Conditions, Judgment, Key, OUTSIDE, Path, Value, compare, division, evaluate_term,
    record_goal, windows,
};
use crate::{
    linear::Linear,
    proof::{Comparison, RadixFitSpec, radix_cutoff},
};

#[derive(Clone, PartialEq, Eq)]
pub(super) struct Fact {
    value: Linear,
    exponent: Linear,
    radix: u64,
}

pub(super) fn evaluate(
    spec: &RadixFitSpec,
    mut path: Path,
    entry: &[Value],
    old: bool,
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Conditions> {
    if spec.radix < 2 {
        return Err(OUTSIDE.into());
    }
    let value = evaluate_term(&spec.value, &mut path, entry, old, remaining, roots)?;
    let exponent = evaluate_term(&spec.exponent, &mut path, entry, old, remaining, roots)?;
    let maximum = Linear::constant(i128::from(u64::MAX));
    for term in [&value, &exponent] {
        record_goal(roots, &path.facts, term.clone())?;
        record_goal(roots, &path.facts, maximum.clone().sub(term.clone())?)?;
    }
    let cutoff = division::known_word(&path.facts, &exponent, 0)
        .and_then(|count| radix_cutoff(&Linear::constant(count), spec.radix));
    let wanted = Fact {
        value,
        exponent,
        radix: spec.radix,
    };
    let factor = transfer_factor(&path, &wanted)?;
    if let Some(bound) = factor {
        record_goal(roots, &path.facts, bound)?;
        if let Some(cutoff) = cutoff {
            let upper = Linear::constant(cutoff - 1).sub(wanted.value.clone())?;
            return Ok(path
                .fact(upper)?
                .into_iter()
                .map(|path| (path, true))
                .collect());
        }
        remember(&mut path, wanted)?;
        return Ok(vec![(path, true)]);
    }
    if let Some(cutoff) = cutoff {
        return compare(
            path,
            wanted.value,
            Linear::constant(cutoff),
            Comparison::Less,
        );
    }
    let mut admitted = path.clone();
    remember(&mut admitted, wanted)?;
    Ok(vec![(path, false), (admitted, true)])
}

fn remember(path: &mut Path, fact: Fact) -> Check<()> {
    if !path.radix_fits.contains(&fact) {
        if path.radix_fits.len() == 16 {
            return Err("portable radix fact budget exhausted".into());
        }
        path.radix_fits.push(fact);
    }
    Ok(())
}

fn transfer_factor(path: &Path, wanted: &Fact) -> Check<Option<Linear>> {
    if path.radix_fits.contains(wanted) {
        return Ok(Some(Linear::constant(0)));
    }
    let successor = wanted.exponent.clone().add(Linear::constant(1))?;
    for prior in &path.radix_fits {
        if prior.radix != wanted.radix {
            continue;
        }
        let factor = if windows::direct_equality(path, &prior.exponent, &wanted.exponent)? {
            1
        } else if windows::direct_equality(path, &prior.exponent, &successor)? {
            i128::from(wanted.radix)
        } else {
            continue;
        };
        return Ok(Some(
            prior
                .value
                .clone()
                .sub(wanted.value.clone().scale(factor)?)?,
        ));
    }
    Ok(None)
}
