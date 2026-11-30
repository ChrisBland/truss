// Copyright Bret Taylor

//! Bounded implication checks for affine inequalities over integers.
//!
//! Every premise and the goal has the form `expression >= 0`. We seek a
//! contradiction among the premises and `-goal - 1 >= 0`. Fourier–Motzkin
//! elimination uses nonnegative combinations of rows. Integer normalization
//! can tighten a row before elimination. Failure to derive a contradiction is
//! inconclusive.

use std::collections::{BTreeMap, BTreeSet};

use crate::diagnostic::{Code, Diagnostic};

const MAX_ROWS: usize = 256;
const MAX_SYMBOLS: usize = 128;
const MAX_PAIRS: usize = 16_384;
pub(crate) const MAX_STEPS: usize = MAX_PAIRS + MAX_ROWS + 1;

type Check<T> = Result<T, String>;

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct Linear {
    pub constant: i128,
    pub terms: BTreeMap<usize, i128>,
}

impl Linear {
    pub fn constant(constant: i128) -> Self {
        Self {
            constant,
            terms: BTreeMap::new(),
        }
    }

    pub fn symbol(id: usize) -> Self {
        Self {
            constant: 0,
            terms: BTreeMap::from([(id, 1)]),
        }
    }

    pub fn add(mut self, other: Self) -> Check<Self> {
        self.constant = self
            .constant
            .checked_add(other.constant)
            .ok_or_else(overflow)?;
        for (symbol, coefficient) in other.terms {
            let sum = self
                .terms
                .get(&symbol)
                .copied()
                .unwrap_or_default()
                .checked_add(coefficient)
                .ok_or_else(overflow)?;
            if sum == 0 {
                self.terms.remove(&symbol);
            } else {
                self.terms.insert(symbol, sum);
            }
        }
        Ok(self)
    }

    pub fn sub(self, other: Self) -> Check<Self> {
        self.add(other.scale(-1)?)
    }

    pub fn scale(mut self, factor: i128) -> Check<Self> {
        if factor == 0 {
            return Ok(Self::constant(0));
        }
        self.constant = self.constant.checked_mul(factor).ok_or_else(overflow)?;
        for coefficient in self.terms.values_mut() {
            *coefficient = coefficient.checked_mul(factor).ok_or_else(overflow)?;
        }
        Ok(self)
    }

    pub(crate) fn normalized(mut self) -> Self {
        self.terms.retain(|_, coefficient| *coefficient != 0);
        let divisor = self.terms.values().fold(0, |divisor, coefficient| {
            gcd(divisor, coefficient.unsigned_abs())
        });
        // The variable part is an exact multiple of this divisor for every
        // integer assignment, so flooring the constant preserves the inequality.
        if let Ok(divisor) = i128::try_from(divisor)
            && divisor > 1
        {
            self.constant = self.constant.div_euclid(divisor);
            for coefficient in self.terms.values_mut() {
                *coefficient /= divisor;
            }
        }
        self
    }

    fn negated_inequality(mut self) -> Check<Self> {
        self.constant = (-1_i128).checked_sub(self.constant).ok_or_else(overflow)?;
        for coefficient in self.terms.values_mut() {
            *coefficient = coefficient.checked_neg().ok_or_else(overflow)?;
        }
        Ok(self)
    }
}

fn overflow() -> String {
    "affine proof arithmetic overflow".into()
}

fn gcd(mut left: u128, mut right: u128) -> u128 {
    while right != 0 {
        (left, right) = (right, left % right);
    }
    left
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum Step {
    Premise(usize),
    NegatedGoal,
    Combine {
        left: usize,
        right: usize,
        left_weight: i128,
        right_weight: i128,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct Certificate(Vec<Step>);

impl Certificate {
    /// Keep only the earlier rows needed by the final contradiction.
    fn derived(steps: Vec<Step>) -> Self {
        let mut used = vec![false; steps.len()];
        used[steps.len() - 1] = true;
        for (id, step) in steps.iter().enumerate().rev() {
            if used[id]
                && let Step::Combine { left, right, .. } = *step
            {
                used[left] = true;
                used[right] = true;
            }
        }
        let mut ids = vec![0; steps.len()];
        let mut retained = Vec::new();
        for (id, mut step) in steps.into_iter().enumerate() {
            if used[id] {
                if let Step::Combine { left, right, .. } = &mut step {
                    *left = ids[*left];
                    *right = ids[*right];
                }
                ids[id] = retained.len();
                retained.push(step);
            }
        }
        Self(retained)
    }

    pub(crate) fn encoded_len(&self) -> usize {
        4 + self
            .0
            .iter()
            .map(|step| match step {
                Step::Premise(_) => 3,
                Step::NegatedGoal => 1,
                Step::Combine { .. } => 37,
            })
            .sum::<usize>()
    }

    pub(crate) fn step_count(&self) -> usize {
        self.0.len()
    }

    pub(crate) fn encode_into(&self, bytes: &mut Vec<u8>) {
        bytes.extend_from_slice(&(self.0.len() as u32).to_le_bytes());
        for step in &self.0 {
            match *step {
                Step::Premise(id) => {
                    bytes.push(0);
                    bytes.extend_from_slice(&(id as u16).to_le_bytes());
                }
                Step::NegatedGoal => bytes.push(1),
                Step::Combine {
                    left,
                    right,
                    left_weight,
                    right_weight,
                } => {
                    bytes.push(2);
                    bytes.extend_from_slice(&(left as u16).to_le_bytes());
                    bytes.extend_from_slice(&(right as u16).to_le_bytes());
                    bytes.extend_from_slice(&left_weight.to_le_bytes());
                    bytes.extend_from_slice(&right_weight.to_le_bytes());
                }
            }
        }
    }

    pub(crate) fn decode(mut bytes: &[u8]) -> Check<Self> {
        let count = u32::from_le_bytes(take(&mut bytes)?) as usize;
        if count == 0 || count > MAX_STEPS || count > bytes.len() {
            return Err("invalid affine certificate step count".into());
        }
        let mut steps = Vec::with_capacity(count);
        for index in 0..count {
            let step = match take(&mut bytes)? {
                [0] => {
                    let premise = usize::from(u16::from_le_bytes(take(&mut bytes)?));
                    if premise >= MAX_ROWS {
                        return Err("invalid affine certificate premise".into());
                    }
                    Step::Premise(premise)
                }
                [1] => Step::NegatedGoal,
                [2] => {
                    let left = usize::from(u16::from_le_bytes(take(&mut bytes)?));
                    let right = usize::from(u16::from_le_bytes(take(&mut bytes)?));
                    if left >= index || right >= index {
                        return Err("affine certificate references a non-earlier row".into());
                    }
                    let left_weight = i128::from_le_bytes(take(&mut bytes)?);
                    let right_weight = i128::from_le_bytes(take(&mut bytes)?);
                    if left_weight <= 0 || right_weight <= 0 {
                        return Err("affine certificate weights must be positive".into());
                    }
                    Step::Combine {
                        left,
                        right,
                        left_weight,
                        right_weight,
                    }
                }
                _ => return Err("unknown affine certificate step".into()),
            };
            steps.push(step);
        }
        if !bytes.is_empty() {
            return Err("trailing bytes in affine certificate".into());
        }
        Ok(Self(steps))
    }
}

fn take<const N: usize>(bytes: &mut &[u8]) -> Check<[u8; N]> {
    let (front, rest) = bytes
        .split_first_chunk()
        .ok_or("truncated affine certificate")?;
    *bytes = rest;
    Ok(*front)
}

/// Normalize integer inequalities and order the premises before assigning the
/// premise indices used by wire certificates. Keep the original symbol IDs.
pub(crate) fn canonical(premises: &[Linear], goal: &Linear) -> Option<(Vec<Linear>, Linear)> {
    let mut symbols = BTreeSet::<usize>::new();
    for row in premises.iter().chain(std::iter::once(goal)) {
        if row.terms.len() > MAX_SYMBOLS {
            return None;
        }
        symbols.extend(row.terms.keys().copied());
        if symbols.len() > MAX_SYMBOLS {
            return None;
        }
    }
    let mut rows: Vec<_> = premises.iter().cloned().map(Linear::normalized).collect();
    rows.sort_unstable();
    rows.dedup();
    if rows.len() > MAX_ROWS {
        // Keep the ordinary keys for in-budget obligations. Outside that
        // domain, equivalent coefficients need only their strongest bound.
        let strongest = strongest_constants(rows.iter());
        rows.retain(|row| strongest.get(&row.terms) == Some(&row.constant));
    }
    if rows.len() > MAX_ROWS {
        return None;
    }
    Some((rows, goal.clone().normalized()))
}

pub fn implies(premises: &[Linear], goal: &Linear) -> Check<bool> {
    implies_diagnostic(premises, goal).map_err(Into::into)
}

pub(crate) fn implies_diagnostic(premises: &[Linear], goal: &Linear) -> Result<bool, Diagnostic> {
    let Some(certificate) = derive(premises, goal)? else {
        return Ok(false);
    };
    replay(premises, goal, &certificate)?;
    Ok(true)
}

pub(crate) fn replay(premises: &[Linear], goal: &Linear, certificate: &Certificate) -> Check<()> {
    if certificate.0.len() > MAX_STEPS {
        return Err("affine certificate exceeds the step limit".into());
    }
    let mut rows: Vec<Linear> = Vec::new();
    for step in &certificate.0 {
        let row = match *step {
            Step::Premise(id) => premises.get(id).cloned().ok_or("unknown affine premise")?,
            Step::NegatedGoal => goal.clone().normalized().negated_inequality()?,
            Step::Combine {
                left,
                right,
                left_weight,
                right_weight,
            } => {
                if left_weight <= 0 || right_weight <= 0 {
                    return Err("affine certificate weights must be positive".into());
                }
                let left = rows
                    .get(left)
                    .cloned()
                    .ok_or("invalid earlier affine row")?;
                let right = rows
                    .get(right)
                    .cloned()
                    .ok_or("invalid earlier affine row")?;
                left.scale(left_weight)?.add(right.scale(right_weight)?)?
            }
        };
        rows.push(row.normalized());
    }
    if rows
        .last()
        .is_some_and(|row| row.terms.is_empty() && row.constant < 0)
    {
        Ok(())
    } else {
        Err("affine certificate does not derive a contradiction".into())
    }
}

pub(crate) fn derive(
    premises: &[Linear],
    goal: &Linear,
) -> Result<Option<Certificate>, Diagnostic> {
    derive_with_hint(premises, goal, premises.last())
}

pub(crate) fn derive_with_hint(
    premises: &[Linear],
    goal: &Linear,
    hint: Option<&Linear>,
) -> Result<Option<Certificate>, Diagnostic> {
    let goal = goal.clone().normalized();
    if goal.terms.is_empty() && goal.constant >= 0 {
        return Ok(Some(Certificate(vec![Step::NegatedGoal])));
    }
    if premises.len() > MAX_ROWS {
        return Err(Diagnostic::new(Code::Budget, row_limit()));
    }
    let all = premises.iter().enumerate();
    // Keep the ordinary elimination order. A bounded retry can use
    // opposite inequalities as exact substitutions.
    let budget = match derive_rows(all, &goal, false) {
        Err(error) if error.is_budget() => error,
        result => return result,
    };
    if let Ok(Some(certificate)) = derive_rows(premises.iter().enumerate(), &goal, true) {
        return Ok(Some(certificate));
    }
    // Grow the variable set from the goal. Contradiction checks can use
    // the last added premise as a search hint. Every trial keeps the
    // original premise indices for certificate replay.
    let relevant_term = if goal.terms.is_empty() {
        hint.unwrap_or(&goal)
    } else {
        &goal
    };
    let mut relevant = relevant_term.terms.keys().copied().collect::<BTreeSet<_>>();
    for _ in 0..4 {
        let supported = |row: &Linear| row.terms.keys().all(|symbol| relevant.contains(symbol));
        let selected = premises
            .iter()
            .enumerate()
            .filter(|(_, row)| supported(row));
        if selected.clone().count() < premises.len()
            && let Ok(Some(certificate)) = derive_rows(selected, &goal, true)
        {
            return Ok(Some(certificate));
        }
        let mut adjacent = relevant.clone();
        for row in premises {
            if row.terms.keys().any(|symbol| relevant.contains(symbol)) {
                adjacent.extend(row.terms.keys().copied());
            }
        }
        if adjacent == relevant {
            break;
        }
        relevant = adjacent;
    }
    Err(budget)
}

fn derive_rows<'a>(
    premises: impl Iterator<Item = (usize, &'a Linear)>,
    goal: &Linear,
    substitute_equalities: bool,
) -> Result<Option<Certificate>, Diagnostic> {
    let mut rows = BTreeMap::new();
    let mut steps = Vec::new();
    for (id, premise) in premises {
        let premise = premise.clone().normalized();
        if !insert(&mut rows, &mut steps, premise, Step::Premise(id))? {
            return Ok(Some(Certificate::derived(steps)));
        }
    }
    if !insert(
        &mut rows,
        &mut steps,
        goal.clone().negated_inequality()?.normalized(),
        Step::NegatedGoal,
    )? {
        return Ok(Some(Certificate::derived(steps)));
    }

    let mut budget = MAX_PAIRS;
    while let Some((symbol, pairs)) = elimination_step(rows.keys())? {
        if substitute_equalities && let Some((pivot, forward, backward)) = linear_equality(&rows) {
            let first = rows[&forward];
            let second = rows[&backward];
            budget = budget.checked_sub(rows.len()).ok_or_else(|| {
                Diagnostic::new(Code::Budget, "affine substitution budget exceeded")
            })?;
            let mut next = BTreeMap::new();
            for (row, id) in rows {
                let coefficient = row.terms.get(&pivot).copied().unwrap_or_default();
                if coefficient == 0 {
                    next.insert(row, id);
                } else {
                    // Pair this row with the half of the equality whose
                    // pivot coefficient has the opposite sign.
                    let forward_coefficient = forward.terms[&pivot];
                    let (identity, identity_id) =
                        if coefficient.signum() == forward_coefficient.signum() {
                            (&backward, second)
                        } else {
                            (&forward, first)
                        };
                    let magnitude = coefficient.unsigned_abs();
                    let scale = forward_coefficient.unsigned_abs();
                    let divisor = gcd(magnitude, scale);
                    let left_weight = i128::try_from(scale / divisor).map_err(|_| overflow())?;
                    let right_weight =
                        i128::try_from(magnitude / divisor).map_err(|_| overflow())?;
                    let combined = row
                        .scale(left_weight)?
                        .add(identity.clone().scale(right_weight)?)?
                        .normalized();
                    let step = Step::Combine {
                        left: id,
                        right: identity_id,
                        left_weight,
                        right_weight,
                    };
                    if !insert(&mut next, &mut steps, combined, step)? {
                        return Ok(Some(Certificate::derived(steps)));
                    }
                }
            }
            rows = next;
            continue;
        }
        budget = budget
            .checked_sub(pairs)
            .ok_or_else(|| Diagnostic::new(Code::Budget, "affine proof pair budget exceeded"))?;
        let mut positive = Vec::new();
        let mut negative = Vec::new();
        let mut next = BTreeMap::new();
        for (row, id) in rows {
            let coefficient = row.terms.get(&symbol).copied().unwrap_or_default();
            if coefficient > 0 {
                positive.push((row, id, coefficient as u128));
            } else if coefficient < 0 {
                negative.push((row, id, coefficient.unsigned_abs()));
            } else {
                next.insert(row, id);
            }
        }
        for (left, left_id, positive) in positive {
            for (right, right_id, negative) in &negative {
                let divisor = gcd(positive, *negative);
                let left_weight = i128::try_from(*negative / divisor).map_err(|_| overflow())?;
                let right_weight = i128::try_from(positive / divisor).map_err(|_| overflow())?;
                let combined = left
                    .clone()
                    .scale(left_weight)?
                    .add(right.clone().scale(right_weight)?)?
                    .normalized();
                let step = Step::Combine {
                    left: left_id,
                    right: *right_id,
                    left_weight,
                    right_weight,
                };
                if !insert(&mut next, &mut steps, combined, step)? {
                    return Ok(Some(Certificate::derived(steps)));
                }
            }
        }
        rows = next;
    }
    Ok(None)
}

fn linear_equality(rows: &BTreeMap<Linear, usize>) -> Option<(usize, Linear, Linear)> {
    rows.keys()
        .filter_map(|row| {
            let reverse = row.clone().scale(-1).ok()?;
            if row >= &reverse || !rows.contains_key(&reverse) {
                return None;
            }
            let pivot = row
                .terms
                .iter()
                .min_by_key(|(_, coefficient)| coefficient.unsigned_abs())?
                .0;
            Some((*pivot, row.clone(), reverse))
        })
        .min_by_key(|(_, row, _)| row.terms.len())
}

fn row_limit() -> String {
    format!("affine proof exceeds {MAX_ROWS} rows")
}

/// Returns false when the row is a constant contradiction.
fn insert(
    rows: &mut BTreeMap<Linear, usize>,
    steps: &mut Vec<Step>,
    row: Linear,
    step: Step,
) -> Result<bool, Diagnostic> {
    if row.terms.is_empty() {
        if row.constant < 0 {
            steps.push(step);
            return Ok(false);
        }
        return Ok(true);
    }
    if let std::collections::btree_map::Entry::Vacant(entry) = rows.entry(row) {
        entry.insert(steps.len());
        steps.push(step);
    }
    if rows.len() > MAX_ROWS {
        // With identical coefficients, the smaller constant gives the
        // stronger inequality. Its existing derivation remains valid.
        let strongest = strongest_constants(rows.keys());
        rows.retain(|row, _| strongest.get(&row.terms) == Some(&row.constant));
        if rows.len() > MAX_ROWS {
            return Err(Diagnostic::new(Code::Budget, row_limit()));
        }
    }
    Ok(true)
}

fn strongest_constants<'a>(
    rows: impl Iterator<Item = &'a Linear>,
) -> BTreeMap<BTreeMap<usize, i128>, i128> {
    let mut strongest = BTreeMap::new();
    for row in rows {
        strongest
            .entry(row.terms.clone())
            .and_modify(|constant: &mut i128| *constant = (*constant).min(row.constant))
            .or_insert(row.constant);
    }
    strongest
}

fn elimination_step<'a>(rows: impl Iterator<Item = &'a Linear>) -> Check<Option<(usize, usize)>> {
    let mut occurrences = BTreeMap::<usize, (usize, usize)>::new();
    for row in rows {
        for (symbol, coefficient) in &row.terms {
            let (positive, negative) = occurrences.entry(*symbol).or_default();
            if *coefficient > 0 {
                *positive += 1;
            } else {
                *negative += 1;
            }
            if occurrences.len() > MAX_SYMBOLS {
                return Err(format!("affine proof exceeds {MAX_SYMBOLS} symbols"));
            }
        }
    }
    // Prefer a variable that creates the fewest new rows. An unbounded
    // variable constrained in only one direction adds no rows.
    Ok(occurrences
        .into_iter()
        .map(|(symbol, (positive, negative))| (symbol, positive * negative))
        .min_by_key(|(_, pairs)| *pairs))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn proves_transitive_differences() -> Check<()> {
        let x = Linear::symbol(0);
        let y = Linear::symbol(1);
        let z = Linear::symbol(2);
        let x_at_least_y = x.clone().sub(y.clone())?;
        let y_at_least_z = y.sub(z.clone())?;
        assert!(implies(&[x_at_least_y, y_at_least_z], &x.sub(z)?)?);
        Ok(())
    }

    #[test]
    fn proves_affine_loop_step_and_rejects_an_excessive_step() -> Check<()> {
        let index = Linear::symbol(0);
        let length = Linear::symbol(1);
        let guarded = length
            .clone()
            .sub(index.clone())?
            .sub(Linear::constant(1))?;
        let premises = [index.clone(), guarded];
        let next = index.clone().add(Linear::constant(1))?;
        assert!(implies(&premises, &next)?);
        assert!(implies(&premises, &length.clone().sub(next)?)?);
        let too_far = index.add(Linear::constant(2))?;
        assert!(!implies(&premises, &length.sub(too_far)?)?);
        Ok(())
    }

    #[test]
    fn uses_integrality_and_refuses_an_invalid_implication() -> Check<()> {
        let x = Linear::symbol(0);
        let twice_x_at_least_one = x.clone().scale(2)?.sub(Linear::constant(1))?;
        let x_at_least_one = x.clone().sub(Linear::constant(1))?;
        let x_at_least_two = x.sub(Linear::constant(2))?;
        assert!(implies(
            std::slice::from_ref(&twice_x_at_least_one),
            &x_at_least_one
        )?);
        assert!(!implies(&[twice_x_at_least_one], &x_at_least_two)?);
        Ok(())
    }

    #[test]
    fn independently_rejects_tampered_certificates() -> Check<()> {
        let x = Linear::symbol(0);
        let premises = [x.clone().sub(Linear::constant(2))?];
        let goal = x.clone().sub(Linear::constant(1))?;
        let certificate = derive(&premises, &goal)?.unwrap();
        replay(&premises, &goal, &certificate)?;
        assert!(replay(&[x], &goal, &certificate).is_err());

        let mut invalid = certificate.clone();
        let Some(Step::Combine { left_weight, .. }) = invalid.0.last_mut() else {
            panic!("expected a contradiction built from two rows");
        };
        *left_weight = -1;
        assert!(replay(&premises, &goal, &invalid).is_err());
        assert!(replay(&premises, &goal, &Certificate(vec![Step::Premise(1)])).is_err());
        Ok(())
    }

    #[test]
    fn canonical_premises_count_repeated_rows_once() -> Check<()> {
        let premise = Linear::symbol(0).sub(Linear::constant(1))?;
        let repeated = vec![premise.clone(); MAX_ROWS + 1];
        let (rows, goal) = canonical(&repeated, &premise).unwrap();
        assert_eq!(rows, [premise]);
        let certificate = derive(&rows, &goal)?.unwrap();
        replay(&rows, &goal, &certificate)
    }

    #[test]
    fn canonical_compacts_dominated_rows_only_outside_the_ordinary_domain() -> Check<()> {
        let goal = Linear::symbol(0);
        let premises = (0..=MAX_ROWS)
            .map(|constant| goal.clone().add(Linear::constant(constant as i128)))
            .collect::<Check<Vec<_>>>()?;
        assert_eq!(canonical(&premises[..2], &goal).unwrap().0, premises[..2]);
        let (rows, goal) = canonical(&premises, &goal).unwrap();
        assert_eq!(rows, std::slice::from_ref(&goal));
        let certificate = derive(&rows, &goal)?.unwrap();
        replay(&rows, &goal, &certificate)
    }

    #[test]
    fn retries_dense_elimination_with_an_exact_equality() -> Check<()> {
        let mut premises: Vec<_> = (0..64)
            .map(|bound| Linear {
                constant: bound as i128,
                terms: (0..12)
                    .map(|symbol| {
                        let magnitude = ((bound + 1) * (2 * symbol + 1) + symbol * symbol) % 31 + 1;
                        let sign = if (bound + symbol) % 2 == 0 { 1 } else { -1 };
                        (symbol, sign * magnitude as i128)
                    })
                    .collect(),
            })
            .collect();
        let difference = Linear::symbol(0).sub(Linear::symbol(1))?;
        premises.push(difference.clone());
        premises.push(difference.clone().scale(-1)?);
        assert!(
            derive_rows(premises.iter().enumerate(), &difference, false)
                .unwrap_err()
                .is_budget()
        );
        let certificate = derive(&premises, &difference)?.unwrap();
        replay(&premises, &difference, &certificate)?;
        let stronger = difference.sub(Linear::constant(1))?;
        assert!(replay(&premises, &stronger, &certificate).is_err());
        Ok(())
    }

    #[test]
    fn refuses_overflow_and_excess_input() -> Check<()> {
        let overflowed = Linear::constant(i128::MAX).add(Linear::constant(1));
        assert_eq!(overflowed, Err(overflow()));
        let goal = Linear::symbol(0).scale(i128::MIN)?;
        assert_eq!(implies(&[], &goal), Err(overflow()));

        let premises = vec![Linear::constant(0); MAX_ROWS + 1];
        assert_eq!(implies(&premises, &Linear::symbol(0)), Err(row_limit()));
        let too_many_symbols = Linear {
            constant: 0,
            terms: (0..=MAX_SYMBOLS).map(|symbol| (symbol, 1)).collect(),
        };
        assert!(
            implies(&[], &too_many_symbols)
                .unwrap_err()
                .contains("symbols")
        );
        Ok(())
    }
}
