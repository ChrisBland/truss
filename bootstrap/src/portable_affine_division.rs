// Copyright Bret Taylor

//! Affine consequences of unsigned Euclidean division.

use super::{BTreeMap, Check, Judgment, Key, Linear, Path, known_inequality, record_goal};

const DECOMPOSITION_LIMIT: usize = 8;

#[derive(Clone)]
pub(super) struct Decomposition {
    numerator: Linear,
    divisor: i128,
    maximum: i128,
    modulo: bool,
    quotient: Linear,
    remainder: Linear,
}

impl Decomposition {
    fn part(&self, modulo: bool) -> Linear {
        if modulo {
            self.remainder.clone()
        } else {
            self.quotient.clone()
        }
    }
}

#[derive(Clone)]
pub(super) struct Remainder {
    numerator: Linear,
    divisor: Linear,
    maximum: i128,
    value: Linear,
}

pub(super) fn observed_remainder(
    path: &Path,
    divisor: &Linear,
    width: u8,
    same_numerator: impl Fn(&Linear) -> Check<bool>,
) -> Check<Option<Linear>> {
    let Some((_, maximum)) = super::bounds(crate::ir::Ty::Unsigned(width)) else {
        return Ok(None);
    };
    for observed in &path.remainders {
        if observed.maximum == maximum
            && super::windows::direct_equality(path, &observed.divisor, divisor)?
            && same_numerator(&observed.numerator)?
        {
            return Ok(Some(observed.value.clone()));
        }
    }
    Ok(None)
}

pub(super) fn unsigned(
    path: &mut Path,
    numerator: Linear,
    divisor: Linear,
    maximum: i128,
    modulo: bool,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Linear> {
    if modulo && (path.word_frame.is_some() || !path.chain_facts.is_empty()) {
        let value = unsigned_value(
            path,
            numerator.clone(),
            divisor.clone(),
            maximum,
            modulo,
            roots,
        )?;
        if path.remainders.len() + path.divisions.len() < DECOMPOSITION_LIMIT {
            path.remainders.push(Remainder {
                numerator,
                divisor,
                maximum,
                value: value.clone(),
            });
        }
        Ok(value)
    } else {
        unsigned_value(path, numerator, divisor, maximum, modulo, roots)
    }
}

fn unsigned_value(
    path: &mut Path,
    numerator: Linear,
    divisor: Linear,
    maximum: i128,
    modulo: bool,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Linear> {
    if divisor.terms.is_empty() {
        if divisor.constant <= 0 {
            return Err("unsigned division requires a positive divisor".into());
        }
        return divide_constant(path, numerator, divisor.constant, maximum, modulo);
    }
    let positive = divisor.clone().sub(Linear::constant(1))?;
    record_goal(roots, &path.facts, positive)?;
    if let Some(constant) = known_word(&path.facts, &divisor, 1) {
        return divide_constant(path, numerator, constant, maximum, modulo);
    }

    // When n >= 0 and d >= 1, both integer quotients and remainders
    // lie in [0, n], and the remainder is strictly below d. A fresh
    // value carries only these facts when n = d*q + r is nonlinear.
    let result = path.fresh_in_range(0, maximum)?;
    path.facts.push(numerator.sub(result.clone())?);
    if modulo {
        path.facts
            .push(divisor.sub(result.clone())?.sub(Linear::constant(1))?);
    }
    Ok(result)
}

// Equal bounded residues cannot differ by a nonzero multiple of their
// positive divisor. The paired affine equality supplies that multiple.
pub(super) fn same_bounded_residues(path: &Path, left: &Linear, right: &Linear) -> Check<bool> {
    let leaf = |value: &Linear| {
        value.constant == 0 && value.terms.len() == 1 && value.terms.values().next() == Some(&1)
    };
    if leaf(left) == leaf(right) {
        return Ok(false);
    }
    let difference = left.clone().sub(right.clone())?;
    if !difference.terms.values().any(|c| c.unsigned_abs() > 1) {
        return Ok(false);
    }
    for row in &path.facts {
        let Ok(residual) = difference.clone().add(row.clone()) else {
            continue;
        };
        if residual.constant != 0 || residual.terms.len() != 2 {
            continue;
        }
        let a = *residual.terms.first_key_value().ok_or(super::OUTSIDE)?.1;
        let b = *residual.terms.last_key_value().ok_or(super::OUTSIDE)?.1;
        if a.checked_neg() != Some(b)
            || !(2..=u128::from(u64::MAX)).contains(&a.unsigned_abs())
            || !row
                .clone()
                .scale(-1)
                .is_ok_and(|reverse| path.facts.contains(&reverse))
        {
            continue;
        }
        let Some(maximum) = i128::try_from(a.unsigned_abs() - 1).ok() else {
            continue;
        };
        let upper = Linear::constant(maximum);
        if known_inequality(&path.facts, left)
            && known_inequality(&path.facts, right)
            && known_inequality(&path.facts, &upper.clone().sub(left.clone())?)
            && known_inequality(&path.facts, &upper.sub(right.clone())?)
        {
            return Ok(true);
        }
    }
    Ok(false)
}

pub(super) fn known_word(facts: &[Linear], value: &Linear, minimum: i128) -> Option<i128> {
    let fits = |number| (minimum..=i128::from(u64::MAX)).contains(&number);
    if value.terms.is_empty() {
        return fits(value.constant).then_some(value.constant);
    }
    facts
        .iter()
        .filter(|fact| fact.terms == value.terms)
        .filter_map(|fact| {
            let candidate = value.constant.checked_sub(fact.constant)?;
            let opposite = fact.clone().scale(-1).ok()?;
            (fits(candidate) && facts.contains(&opposite)).then_some(candidate)
        })
        .min()
}

fn divide_constant(
    path: &mut Path,
    numerator: Linear,
    divisor: i128,
    maximum: i128,
    modulo: bool,
) -> Check<Linear> {
    if numerator.terms.is_empty() {
        let value = if modulo {
            numerator.constant % divisor
        } else {
            numerator.constant / divisor
        };
        return Ok(Linear::constant(value));
    }
    if divisor == 1 {
        return Ok(if modulo {
            Linear::constant(0)
        } else {
            numerator
        });
    }
    // The quotient and remainder of the same unsigned operands share one
    // Euclidean decomposition. Their relationship needs no affine search.
    if let Some(previous) = path.divisions.iter().find(|previous| {
        previous.numerator == numerator
            && previous.divisor == divisor
            && previous.maximum == maximum
            && previous.modulo != modulo
    }) {
        return Ok(previous.part(modulo));
    }
    let quotient = path.fresh_in_range(0, maximum / divisor)?;
    let remainder = path.fresh_in_range(0, divisor - 1)?;
    let identity = quotient
        .clone()
        .scale(divisor)?
        .add(remainder.clone())?
        .sub(numerator.clone())?;
    path.facts.push(identity.clone());
    path.facts.push(identity.scale(-1)?);
    let decomposition = Decomposition {
        numerator,
        divisor,
        maximum,
        modulo,
        quotient,
        remainder,
    };
    let result = decomposition.part(modulo);
    if path.divisions.len() + path.remainders.len() < DECOMPOSITION_LIMIT {
        path.divisions.push(decomposition);
    }
    Ok(result)
}
