// Copyright Bret Taylor

//! Checked immutable erased byte bindings without runtime ABI cells.

use std::collections::BTreeMap;

use crate::{
    ir::Ty,
    linear::Linear,
    proof::{ByteCapture, Comparison, Predicate, Term},
};

use super::{
    Check, Conditions, Judgment, Key, OUTSIDE, Path, Slice, Value, compare, evaluate_term, history,
    record_goal, windows,
};

const INPUT_ORIGIN: usize = 1 << 22;
const EMPTY_ORIGIN: usize = 1 << 23;
const OUTPUT_ORIGIN: usize = 1 << 24;

pub(super) fn is_origin(origin: usize) -> bool {
    (INPUT_ORIGIN..EMPTY_ORIGIN).contains(&origin)
        || origin == EMPTY_ORIGIN
        || (OUTPUT_ORIGIN..OUTPUT_ORIGIN + 32).contains(&origin)
}

#[derive(Clone)]
pub(super) struct Capture {
    pub(super) length: Linear,
    origin: usize,
    pub(super) quotient: Option<(u64, Linear)>,
}

pub(super) fn entry(
    path: &mut Path,
    requires: &[Predicate],
    params: &[Ty],
    entry: &[Value],
) -> Check<()> {
    for predicate in requires {
        let Predicate::CaptureArgument {
            slot,
            length,
            divisor,
        } = predicate
        else {
            continue;
        };
        if path.capture_argument.is_some() {
            return Err(OUTSIDE.into());
        }
        let length = match length {
            None => path.fresh(Ty::Unsigned(64))?,
            Some(Term::Constant(value)) if u64::try_from(*value).is_ok() => {
                Linear::constant(*value)
            }
            Some(Term::Local(id)) if matches!(params.get(*id), Some(Ty::Unsigned(_))) => {
                entry.get(*id).ok_or(OUTSIDE)?.clone().scalar()?
            }
            _ => return Err(OUTSIDE.into()),
        };
        path.capture_argument = Some(*slot);
        path.captures.insert(
            *slot,
            Capture {
                length,
                origin: INPUT_ORIGIN + *slot,
                quotient: None,
            },
        );
        if let Some(divisor) = *divisor {
            project(path, *slot, divisor)?;
        }
    }
    Ok(())
}

fn project(path: &mut Path, slot: usize, divisor: u64) -> Check<()> {
    let capture = path.captures.get(&slot).ok_or(OUTSIDE)?;
    if capture
        .quotient
        .as_ref()
        .is_some_and(|(known, _)| *known == divisor)
    {
        return Ok(());
    }
    if divisor == 0 {
        return Err(OUTSIDE.into());
    }
    let length = capture.length.clone();
    let divisor_value = i128::from(divisor);
    let quotient = if length.terms.is_empty() {
        Linear::constant(length.constant / divisor_value)
    } else if divisor == 1 {
        length
    } else {
        let q = path.fresh(Ty::Unsigned(64))?;
        let remaining = length.sub(q.clone().scale(divisor_value)?)?;
        path.facts.push(remaining.clone());
        path.facts
            .push(Linear::constant(divisor_value - 1).sub(remaining)?);
        q
    };
    path.captures.get_mut(&slot).ok_or(OUTSIDE)?.quotient = Some((divisor, quotient));
    Ok(())
}

pub(super) fn assertion(
    path: &mut Path,
    predicate: &Predicate,
    entry: &[Value],
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<bool> {
    match predicate {
        Predicate::CaptureProjection { slot, divisor } => {
            project(path, *slot, *divisor)?;
            Ok(true)
        }
        Predicate::CaptureBytes { slot, source } => {
            if path.capture_argument == Some(*slot) {
                return Err(OUTSIDE.into());
            }
            let capture = match source.as_ref() {
                ByteCapture::Alias(from) => path.captures.get(from).ok_or(OUTSIDE)?.clone(),
                ByteCapture::Arbitrary(Term::Constant(0)) => Capture {
                    length: Linear::constant(0),
                    origin: EMPTY_ORIGIN,
                    quotient: None,
                },
                ByteCapture::Windows(parts) => {
                    let first = &parts.first;
                    if let Some(last) = &parts.last {
                        let capture = concatenate(path, first, last, entry, remaining, roots)?;
                        path.captures.insert(*slot, capture);
                        return Ok(true);
                    }
                    let Some(from) = first.sequence.capture else {
                        return Err(OUTSIDE.into());
                    };
                    if first.sequence.old
                        || !matches!(first.start, Term::Constant(0))
                        || !matches!(first.length, Term::CaptureLength(slot) if slot == from)
                    {
                        return Err(OUTSIDE.into());
                    }
                    path.captures.get(&from).ok_or(OUTSIDE)?.clone()
                }
                _ => return Err(OUTSIDE.into()),
            };
            path.captures.insert(*slot, capture);
            Ok(true)
        }
        _ => Ok(false),
    }
}

fn concatenate(
    path: &mut Path,
    first: &crate::proof::ByteWindow,
    last: &crate::proof::ByteWindow,
    entry: &[Value],
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Capture> {
    for source in [first.sequence, last.sequence] {
        let (view, snapshot) = windows::view(source, path, entry, false)?;
        if snapshot
            || view.mutable
            || source.capture.is_none()
                && entry
                    .get(view.origin)
                    .ok_or(OUTSIDE)?
                    .clone()
                    .slice()?
                    .mutable
        {
            return Err(OUTSIDE.into());
        }
    }
    let first = history::current_window(first, path, entry, remaining, roots)?;
    let last = history::current_window(last, path, entry, remaining, roots)?;
    let split = first.length.clone();
    let length = split.clone().add(last.length.clone())?;
    record_goal(
        roots,
        &path.facts,
        Linear::constant(i128::from(u64::MAX)).sub(length.clone())?,
    )?;
    let origin = new_origin(path)?;
    windows::capture_component(path, origin, Linear::constant(0), first);
    windows::capture_component(path, origin, split, last);
    Ok(Capture {
        length,
        origin,
        quotient: None,
    })
}

pub(super) fn result(
    mut path: Path,
    slot: usize,
    length: Option<&Term>,
    divisor: Option<u64>,
    entry: &[Value],
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Conditions> {
    if path.capture_argument == Some(slot) {
        return Err(OUTSIDE.into());
    }
    if let Some(divisor) = divisor {
        project(&mut path, slot, divisor)?;
    }
    extent(path, slot, length, entry, remaining, roots)
}

pub(super) fn body_view(path: &Path, slot: usize) -> Check<Slice> {
    let bound = path.captures.get(&slot).ok_or(OUTSIDE)?;
    Ok(Slice {
        origin: bound.origin,
        offset: Linear::constant(0),
        length: bound.length.clone(),
        element: Ty::Unsigned(8),
        record_fields: None,
        mutable: false,
    })
}

#[derive(Clone)]
pub(super) struct CallFrame {
    caller: BTreeMap<usize, Capture>,
    argument: Option<usize>,
    result: Option<(usize, usize)>,
}

pub(super) fn call_entry(
    path: &mut Path,
    function: &crate::ir::Function,
    bindings: Option<crate::ir::ErasedCallBindings>,
) -> Check<Option<CallFrame>> {
    let input = function.proof.requires.iter().find_map(|predicate| {
        if let Predicate::CaptureArgument { slot, divisor, .. } = predicate {
            Some((*slot, *divisor))
        } else {
            None
        }
    });
    let output = capture_result(function);
    let Some(bindings) = bindings else {
        return if input.is_none() && output.is_none() {
            Ok(None)
        } else {
            Err(OUTSIDE.into())
        };
    };
    if input.is_some() != bindings.argument.is_some()
        || output.is_some() != bindings.result.is_some()
    {
        return Err(OUTSIDE.into());
    }
    let caller = std::mem::take(&mut path.captures);
    let argument = path.capture_argument.take();
    if let (Some((slot, divisor)), Some(source)) = (input, bindings.argument) {
        let actual = caller.get(&source).ok_or(OUTSIDE)?.clone();
        path.captures.insert(slot, actual);
        path.capture_argument = Some(slot);
        if let Some(divisor) = divisor {
            project(path, slot, divisor)?;
        }
    }
    let result = output.zip(bindings.result);
    if result.is_some_and(|(_, destination)| Some(destination) == argument) {
        return Err(OUTSIDE.into());
    }
    Ok(Some(CallFrame {
        caller,
        argument,
        result,
    }))
}

fn capture_result(function: &crate::ir::Function) -> Option<usize> {
    let (_, Predicate::And(marker, _)) = function.proof.ensures.as_ref()? else {
        return None;
    };
    let Predicate::CaptureResult { slot, .. } = marker.as_ref() else {
        return None;
    };
    Some(*slot)
}

pub(super) fn fresh_call_result(path: &mut Path, function: &crate::ir::Function) -> Check<()> {
    let Some(slot) = capture_result(function) else {
        return Ok(());
    };
    let extent = path.fresh(Ty::Unsigned(64))?;
    let origin = new_origin(path)?;
    path.captures.insert(
        slot,
        Capture {
            length: extent,
            origin,
            quotient: None,
        },
    );
    Ok(())
}

fn new_origin(path: &mut Path) -> Check<usize> {
    if path.capture_origins >= 32 {
        return Err(OUTSIDE.into());
    }
    let origin = OUTPUT_ORIGIN + path.capture_origins;
    path.capture_origins += 1;
    Ok(origin)
}

impl CallFrame {
    pub(super) fn restore(&self, path: &mut Path) -> Check<()> {
        let output = self
            .result
            .map(|(source, target)| {
                path.captures
                    .get(&source)
                    .cloned()
                    .map(|capture| (target, capture))
                    .ok_or(OUTSIDE)
            })
            .transpose()?;
        path.captures = self.caller.clone();
        path.capture_argument = self.argument;
        if let Some((slot, bound)) = output {
            path.captures.insert(slot, bound);
        }
        Ok(())
    }
}

pub(super) fn argument(
    path: Path,
    slot: usize,
    length: Option<&Term>,
    entry: &[Value],
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Conditions> {
    if path.capture_argument != Some(slot) {
        return Err(OUTSIDE.into());
    }
    extent(path, slot, length, entry, remaining, roots)
}

pub(super) fn extent(
    mut path: Path,
    slot: usize,
    length: Option<&Term>,
    entry: &[Value],
    remaining: &mut usize,
    roots: &mut BTreeMap<Key, Judgment>,
) -> Check<Conditions> {
    let extent = path.captures.get(&slot).ok_or(OUTSIDE)?.length.clone();
    let Some(length) = length else {
        return Ok(vec![(path, true)]);
    };
    let expected = evaluate_term(length, &mut path, entry, false, remaining, roots)?;
    compare(path, extent, expected, Comparison::Equal)
}
