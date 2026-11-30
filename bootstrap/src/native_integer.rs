// Copyright Bret Taylor

//! Mathematical signed integers and canonical machine words for native validation.

use super::{Check, Linear, Path, Relation, constrain, modulus, restrict};
use crate::ir::Ty;

pub(super) fn signed_paths(path: &Path, raw: &Linear, width: u8) -> Check<Vec<(Path, Linear)>> {
    let sign = raw.clone().sub(Linear::constant(modulus(width - 1)))?;
    let mut paths = Vec::new();
    for (relation, value) in [
        (Relation::Lt, raw.clone()),
        (
            Relation::Ge,
            raw.clone().sub(Linear::constant(modulus(width)))?,
        ),
    ] {
        paths.extend(
            restrict(path, &sign, relation)?
                .into_iter()
                .map(|path| (path, value.clone())),
        );
    }
    Ok(paths)
}

pub(super) fn value_paths(path: &Path, raw: &Linear, ty: Ty) -> Check<Vec<(Path, Linear)>> {
    match ty {
        Ty::Signed(width) => signed_paths(path, raw, width),
        _ => Ok(vec![(path.clone(), raw.clone())]),
    }
}

pub(super) fn encode_paths(path: &Path, value: &Linear, ty: Ty) -> Check<Vec<(Path, Linear)>> {
    let Ty::Signed(width) = ty else {
        return Ok(vec![(path.clone(), value.clone())]);
    };
    let mut paths = Vec::new();
    for (relation, encoded) in [
        (
            Relation::Lt,
            value.clone().add(Linear::constant(modulus(width)))?,
        ),
        (Relation::Ge, value.clone()),
    ] {
        paths.extend(
            restrict(path, value, relation)?
                .into_iter()
                .map(|path| (path, encoded.clone())),
        );
    }
    Ok(paths)
}

/// The low bits are the unique residue R of V = K*Q + R with 0 <= R < K.
/// Q is a fresh, per-instruction integer, independent of typed-core symbols.
/// Small bounded ranges are handled directly to retain simple affine proofs.
pub(super) fn low_word_paths(
    path: &Path,
    value: &Linear,
    width: u8,
    quotient_id: usize,
) -> Check<Vec<(Path, Linear)>> {
    let modulus = modulus(width);
    if value.terms.is_empty() {
        return Ok(vec![(
            path.clone(),
            Linear::constant(value.constant.rem_euclid(modulus)),
        )]);
    }
    if let Some(paths) = bounded_residue_paths(path, value, modulus)? {
        return Ok(paths);
    }
    let signed = value.clone().sub(Linear::constant(1_i128 << 64))?;
    if let Some(paths) = bounded_residue_paths(path, &signed, modulus)? {
        return Ok(paths);
    }
    let mut reduced = value.clone();
    reduced.constant = reduced.constant.rem_euclid(modulus);
    for coefficient in reduced.terms.values_mut() {
        *coefficient %= modulus;
    }
    reduced.terms.retain(|_, coefficient| *coefficient != 0);
    if let Some(paths) = bounded_residue_paths(path, &reduced, modulus)? {
        return Ok(paths);
    }
    let residue = reduced.sub(Linear::symbol(quotient_id).scale(modulus)?)?;
    Ok(fit_unsigned(path, &residue, modulus)?
        .into_iter()
        .map(|path| (path, residue.clone()))
        .collect())
}

fn bounded_residue_paths(
    path: &Path,
    value: &Linear,
    modulus: i128,
) -> Check<Option<Vec<(Path, Linear)>>> {
    let one_below = value.clone().add(Linear::constant(modulus))?;
    let two_above = Linear::constant(2 * modulus - 1).sub(value.clone())?;
    if !super::implies(path, &one_below)? || !super::implies(path, &two_above)? {
        return Ok(None);
    }
    let mut paths = Vec::new();
    for adjustment in [modulus, 0, -modulus] {
        let residue = value.clone().add(Linear::constant(adjustment))?;
        if let Some(path) = fit_unsigned(path, &residue, modulus)? {
            paths.push((path, residue));
        }
    }
    Ok(Some(paths))
}

fn fit_unsigned(path: &Path, value: &Linear, modulus: i128) -> Check<Option<Path>> {
    let Some(path) = constrain(path.clone(), value.clone())? else {
        return Ok(None);
    };
    constrain(path, Linear::constant(modulus - 1).sub(value.clone())?)
}

/// The bounds on a dividend's residue uniquely determine the quotient for
/// a constant nonzero divisor. The dividend sign governs truncating division.
pub(super) fn quotient_paths(
    path: &Path,
    dividend: &Linear,
    divisor: i128,
    quotient_id: usize,
    euclidean: bool,
) -> Check<Vec<(Path, Linear, Linear)>> {
    if divisor == 0 {
        return Err("quotient relation requires a nonzero divisor".into());
    }
    if dividend.terms.is_empty() {
        let (quotient, residue) = if euclidean {
            (
                dividend.constant.div_euclid(divisor),
                dividend.constant.rem_euclid(divisor),
            )
        } else {
            (dividend.constant / divisor, dividend.constant % divisor)
        };
        return Ok(vec![(
            path.clone(),
            Linear::constant(quotient),
            Linear::constant(residue),
        )]);
    }
    if divisor.abs() == 1 {
        return Ok(vec![(
            path.clone(),
            dividend.clone().scale(divisor)?,
            Linear::constant(0),
        )]);
    }
    let quotient = Linear::symbol(quotient_id);
    let residue = dividend.clone().sub(quotient.clone().scale(divisor)?)?;
    let intervals = if euclidean {
        vec![(path.clone(), 0, divisor.abs() - 1)]
    } else {
        let limit = divisor.abs() - 1;
        let mut intervals = Vec::new();
        for (relation, min, max) in [(Relation::Lt, -limit, 0), (Relation::Ge, 0, limit)] {
            intervals.extend(
                restrict(path, dividend, relation)?
                    .into_iter()
                    .map(|path| (path, min, max)),
            );
        }
        intervals
    };
    let mut paths = Vec::new();
    for (path, min, max) in intervals {
        if let Some(path) = constrain(path, residue.clone().sub(Linear::constant(min))?)?
            && let Some(path) = constrain(path, Linear::constant(max).sub(residue.clone())?)?
        {
            paths.push((path, quotient.clone(), residue.clone()));
        }
    }
    Ok(paths)
}
