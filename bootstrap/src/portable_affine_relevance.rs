// Copyright Bret Taylor

//! Remove independent, satisfiable assumptions before sealing a judgment.

use super::difference_endpoints;
use crate::linear::Linear;
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn project(premises: &mut Vec<Linear>, goal: &Linear) {
    if goal.terms.is_empty() {
        return;
    }
    let mut relevant = goal.terms.keys().copied().collect::<BTreeSet<_>>();
    let mut keep = vec![false; premises.len()];
    loop {
        let mut increased = false;
        for (row, kept) in premises.iter().zip(&mut keep) {
            if !*kept
                && (row.terms.is_empty() || row.terms.keys().any(|key| relevant.contains(key)))
            {
                *kept = true;
                let previous = relevant.len();
                relevant.extend(row.terms.keys().copied());
                increased |= previous != relevant.len();
            }
        }
        if !increased {
            break;
        }
    }

    let mut edges = Vec::new();
    let mut potential = BTreeMap::new();
    for (row, kept) in premises.iter().zip(&keep) {
        if !kept {
            let Some((positive, negative)) = difference_endpoints(row) else {
                return;
            };
            // x - y + c >= 0 is exactly y <= x + c.
            edges.push((positive, negative, row.constant));
            potential.insert(positive, 0_i128);
            potential.insert(negative, 0_i128);
        }
    }
    if edges.is_empty() {
        return;
    }

    // If relaxation stabilizes, the potentials witness every omitted
    // inequality. Subtracting the zero endpoint's potential fixes it to zero.
    // Leave any contradictory or unsupported disconnected constraints intact.
    for _ in 0..potential.len() {
        let mut changed = false;
        for &(positive, negative, bound) in &edges {
            let Some(upper) = potential[&positive].checked_add(bound) else {
                return;
            };
            if upper < potential[&negative] {
                potential.insert(negative, upper);
                changed = true;
            }
        }
        if !changed {
            let mut keep = keep.into_iter();
            premises.retain(|_| keep.next().unwrap_or(false));
            return;
        }
    }
}
