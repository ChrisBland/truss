// Copyright Bret Taylor

//! Project checked source clauses through declaration ordinals before layout.

use super::super::super::{Place, Position, Projection, Root, Scope, tail};
use super::{Check, Checker, Expr, OUTSIDE, Op, Shape, ordering};
use crate::{ir::Ty, proof::Comparison};

#[path = "logical_storage_reserve_clause.rs"]
mod reserve;
pub(super) use reserve::matches_reserve;

#[derive(Clone, PartialEq, Eq)]
pub(super) struct LogicalPlace {
    pub(super) place: Place,
    pub(super) at_entry: bool,
}

#[derive(Clone, PartialEq, Eq)]
pub(super) enum Number {
    Literal(u64),
    Scalar(LogicalPlace),
    Length(LogicalPlace),
    Capacity(LogicalPlace),
    Add(Box<Self>, Box<Self>),
    Scale(u64, Box<Self>),
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct Compare {
    pub(super) op: Comparison,
    pub(super) lhs: Number,
    pub(super) rhs: Number,
}

#[derive(Clone, PartialEq, Eq)]
pub(super) enum Guard {
    Compare(Compare),
    Or(Box<Self>, Box<Self>),
}

pub(super) enum Clause {
    And(Box<Self>, Box<Self>),
    Truth(bool),
    Disjunction(Guard),
    Compare(Compare),
    If(Guard, Box<Self>, Box<Self>),
    Match(LogicalPlace, [Box<Self>; 2]),
    SameElements(LogicalPlace, LogicalPlace),
    SameAllocation(LogicalPlace, LogicalPlace),
    SameElement(LogicalPlace, LogicalPlace),
    Prefix {
        current: LogicalPlace,
        saved: LogicalPlace,
        start: Number,
        count: Number,
    },
    Stored {
        owner: LogicalPlace,
        index: Number,
        element: LogicalPlace,
    },
    Rejected {
        error: LogicalPlace,
        count: Number,
    },
}

pub(super) fn lower(
    checker: &mut Checker<'_, '_>,
    scope: &Scope<'_>,
    expression: &Expr,
) -> Check<Clause> {
    Ok(match expression {
        Expr::Bool(value) => Clause::Truth(*value),
        Expr::Binary(Op::Or, ..) => Clause::Disjunction(guard(checker, scope, expression)?),
        Expr::Binary(Op::And, lhs, rhs, _) => Clause::And(
            Box::new(lower(checker, scope, lhs)?),
            Box::new(lower(checker, scope, rhs)?),
        ),
        Expr::Binary(..) => Clause::Compare(comparison(checker, scope, expression)?),
        Expr::If {
            condition,
            then_block,
            else_block: Some(no),
        } => Clause::If(
            guard(checker, scope, condition)?,
            Box::new(lower(checker, scope, tail(then_block)?)?),
            Box::new(lower(checker, scope, tail(no)?)?),
        ),
        Expr::Match { value, arms } => {
            let value = place(checker, scope, false, value)?;
            let ty = checker.place_type(&value.place)?;
            let allocation_error = checker.types.shapes[ty] == Shape::AllocationError;
            if value.at_entry
                || value.place.root != Root::Result
                || !(matches!(checker.types.shapes[ty], Shape::Result(..)) || allocation_error)
            {
                return Err(OUTSIDE.into());
            }
            let mut options = [None, None];
            for (pattern, body) in arms {
                let (variant, bindings) = pattern.parts();
                let mut branch = scope.clone();
                let (tag, binding) = match (allocation_error, variant, bindings.as_slice()) {
                    (false, "Success", [Some(binding)]) => (0, Some(*binding)),
                    (false, "Error", [Some(binding)]) => (1, Some(*binding)),
                    (true, "SizeOverflow", []) => (0, None),
                    (true, "OutOfMemory", []) => (1, None),
                    _ => return Err(OUTSIDE.into()),
                };
                if let Some(binding) = binding {
                    branch.insert(
                        binding,
                        value
                            .place
                            .clone()
                            .project(Projection::Payload { tag, index: 0 }),
                    );
                }
                if options[tag]
                    .replace(Box::new(lower(checker, &branch, tail(body)?)?))
                    .is_some()
                {
                    return Err(OUTSIDE.into());
                }
            }
            let [success, failure] = options;
            Clause::Match(value, [success.ok_or(OUTSIDE)?, failure.ok_or(OUTSIDE)?])
        }
        Expr::Call { path, args, .. } => {
            let [name] = path.as_slice() else {
                return Err(OUTSIDE.into());
            };
            if name == "same_elements_range" {
                let [current, saved, start, count] = args.as_slice() else {
                    return Err(OUTSIDE.into());
                };
                let mut current = place(checker, scope, false, current)?;
                let mut saved = place(checker, scope, false, saved)?;
                if current.at_entry && !saved.at_entry {
                    std::mem::swap(&mut current, &mut saved);
                }
                return Ok(Clause::Prefix {
                    current,
                    saved,
                    start: number(checker, scope, false, start)?,
                    count: number(checker, scope, false, count)?,
                });
            }
            if name == "stored_element" {
                let [owner, index, element] = args.as_slice() else {
                    return Err(OUTSIDE.into());
                };
                return Ok(Clause::Stored {
                    owner: place(checker, scope, false, owner)?,
                    index: number(checker, scope, false, index)?,
                    element: place(checker, scope, false, element)?,
                });
            }
            let [first, second] = args.as_slice() else {
                return Err(OUTSIDE.into());
            };
            let first = place(checker, scope, false, first)?;
            match name.as_str() {
                "same_elements" => {
                    Clause::SameElements(first, place(checker, scope, false, second)?)
                }
                "same_allocation" => {
                    Clause::SameAllocation(first, place(checker, scope, false, second)?)
                }
                "same_element_value" => {
                    Clause::SameElement(first, place(checker, scope, false, second)?)
                }
                "allocation_rejected" => Clause::Rejected {
                    error: first,
                    count: request(checker, scope, second)?,
                },
                _ => return Err(OUTSIDE.into()),
            }
        }
        _ => return Err(OUTSIDE.into()),
    })
}

fn place(
    checker: &mut Checker<'_, '_>,
    scope: &Scope<'_>,
    at_entry: bool,
    expression: &Expr,
) -> Check<LogicalPlace> {
    if let Expr::Call { path, args, .. } = expression
        && path == &["old"]
        && let [value] = args.as_slice()
    {
        return place(checker, scope, true, value);
    }
    let place = checker.place(
        expression,
        scope,
        Position {
            entry: at_entry,
            allow_storage_predicates: false,
        },
    )?;
    Ok(LogicalPlace { place, at_entry })
}

fn comparison(
    checker: &mut Checker<'_, '_>,
    scope: &Scope<'_>,
    expression: &Expr,
) -> Check<Compare> {
    let Expr::Binary(op, lhs, rhs, _) = expression else {
        return Err(OUTSIDE.into());
    };
    let op = if *op == Op::Equal {
        Comparison::Equal
    } else {
        ordering(*op)?
    };
    Ok(Compare {
        op,
        lhs: number(checker, scope, false, lhs)?,
        rhs: number(checker, scope, false, rhs)?,
    })
}

fn guard(checker: &mut Checker<'_, '_>, scope: &Scope<'_>, expression: &Expr) -> Check<Guard> {
    Ok(match expression {
        Expr::Binary(Op::Or, first, second, _) => Guard::Or(
            Box::new(guard(checker, scope, first)?),
            Box::new(guard(checker, scope, second)?),
        ),
        _ => Guard::Compare(comparison(checker, scope, expression)?),
    })
}

fn number(
    checker: &mut Checker<'_, '_>,
    scope: &Scope<'_>,
    at_entry: bool,
    expression: &Expr,
) -> Check<Number> {
    Ok(match expression {
        Expr::Number(value) => Number::Literal(*value),
        Expr::Binary(Op::Add, lhs, rhs, _) => Number::Add(
            Box::new(number(checker, scope, at_entry, lhs)?),
            Box::new(number(checker, scope, at_entry, rhs)?),
        ),
        Expr::Binary(Op::Multiply, lhs, rhs, _) => {
            let (constant, value) = match (lhs.as_ref(), rhs.as_ref()) {
                (Expr::Number(constant), value) | (value, Expr::Number(constant)) => {
                    (*constant, value)
                }
                _ => return Err(OUTSIDE.into()),
            };
            Number::Scale(constant, Box::new(number(checker, scope, at_entry, value)?))
        }
        Expr::Length(owner) => Number::Length(place(checker, scope, at_entry, owner)?),
        Expr::Field(owner, name)
            if name == "capacity"
                && !matches!(owner.as_ref(), Expr::Call { path, .. } if path == &["old"])
                && checker
                    .element(
                        owner,
                        scope,
                        Position {
                            entry: at_entry,
                            allow_storage_predicates: false,
                        },
                    )
                    .is_ok() =>
        {
            Number::Capacity(place(checker, scope, at_entry, owner)?)
        }
        Expr::Call { path, args, .. } if path == &["old"] || path == &["to_natural"] => {
            let [value] = args.as_slice() else {
                return Err(OUTSIDE.into());
            };
            return number(checker, scope, at_entry || path == &["old"], value);
        }
        _ => {
            let scalar = place(checker, scope, at_entry, expression)?;
            let ty = checker.place_type(&scalar.place)?;
            if checker.types.shapes[ty] != Shape::Scalar(Ty::Unsigned(64)) {
                return Err(OUTSIDE.into());
            }
            Number::Scalar(scalar)
        }
    })
}

fn request(checker: &mut Checker<'_, '_>, scope: &Scope<'_>, expression: &Expr) -> Check<Number> {
    let Expr::Binary(Op::Multiply, lhs, rhs, _) = expression else {
        return Err(OUTSIDE.into());
    };
    for (count, stride) in [(lhs, rhs), (rhs, lhs)] {
        let Expr::Call { path, args, .. } = stride.as_ref() else {
            continue;
        };
        if path != &["storage_element_bytes"] {
            continue;
        }
        let [owner] = args.as_slice() else {
            return Err(OUTSIDE.into());
        };
        let place = place(checker, scope, false, owner)?;
        if place.at_entry
            || place.place.root != Root::Parameter(0)
            || !place.place.projections.is_empty()
        {
            return Err(OUTSIDE.into());
        }
        let owner_type = checker.place_type(&place.place)?;
        let Shape::Storage(element) = checker.types.shapes[owner_type] else {
            return Err(OUTSIDE.into());
        };
        if checker.types.shapes[element] != Shape::Formal(0) {
            return Err(OUTSIDE.into());
        }
        return number(checker, scope, false, count);
    }
    Err(OUTSIDE.into())
}

pub(super) fn growth_postcondition(clause: &Clause, owner_field: usize) -> bool {
    let Clause::Match(_, [success, failure]) = clause else {
        return false;
    };
    let old = |place: &LogicalPlace| {
        place.at_entry
            && place.place.root == Root::Parameter(0)
            && place.place.projections.is_empty()
    };
    let payload = |place: &LogicalPlace, tag, fields: Option<usize>| {
        !place.at_entry
            && place.place.root == Root::Result
            && match (fields, place.place.projections.as_slice()) {
                (
                    None,
                    [
                        Projection::Payload {
                            tag: actual,
                            index: 0,
                        },
                    ],
                ) => *actual == tag,
                (
                    Some(ordinal),
                    [
                        Projection::Payload {
                            tag: actual,
                            index: 0,
                        },
                        Projection::Field(field),
                    ],
                ) => *actual == tag && *field == ordinal,
                _ => false,
            }
    };
    let ready = |place: &LogicalPlace| payload(place, 0, None);
    let failed = |place: &LogicalPlace| payload(place, 1, Some(owner_field));
    let minimum = |number: &Number| {
        matches!(number,
        Number::Scalar(place) if !place.at_entry && place.place.root == Root::Parameter(1) && place.place.projections.is_empty())
    };
    let previous = |number: &Number| matches!(number, Number::Capacity(place) if old(place));
    let capacity = |number: &Number| matches!(number, Number::Capacity(place) if ready(place));
    let retained = |number: &Number| matches!(number, Number::Capacity(place) if failed(place));
    let same = |a: &LogicalPlace, b: &LogicalPlace, role: &dyn Fn(&LogicalPlace) -> bool| {
        old(a) && role(b) || old(b) && role(a)
    };
    let mut facts = Vec::new();
    if !collect(success, &mut facts, &|atom| match atom {
        Clause::SameElements(a, b) if same(a, b, &ready) => Some(1),
        Clause::Compare(test) if compares(test, Comparison::GreaterEqual, &capacity, &previous) => {
            Some(2)
        }
        Clause::Compare(test) if compares(test, Comparison::GreaterEqual, &capacity, &minimum) => {
            Some(3)
        }
        Clause::If(Guard::Compare(test), yes, no)
            if compares(test, Comparison::GreaterEqual, &previous, &minimum)
                && matches!(no.as_ref(), Clause::Compare(test) if compares(test, Comparison::Equal, &capacity, &minimum))
                && {
                    let mut facts = Vec::new();
                    collect(yes, &mut facts, &|atom| match atom {
                        Clause::SameAllocation(a, b) if same(a, b, &ready) => Some(1),
                        Clause::Compare(test)
                            if compares(test, Comparison::Equal, &capacity, &previous) =>
                        {
                            Some(2)
                        }
                        _ => None,
                    }) && facts.len() == 2
                } =>
        {
            Some(4)
        }
        _ => None,
    }) || facts.len() != 4
    {
        return false;
    }
    facts.clear();
    collect(failure, &mut facts, &|atom| match atom {
        Clause::Compare(test) if compares(test, Comparison::Greater, &minimum, &previous) => {
            Some(1)
        }
        Clause::SameElements(a, b) if same(a, b, &failed) => Some(2),
        Clause::SameAllocation(a, b) if same(a, b, &failed) => Some(3),
        Clause::Compare(test) if compares(test, Comparison::Equal, &retained, &previous) => Some(4),
        Clause::Rejected { error, count }
            if payload(error, 1, Some(1 - owner_field)) && minimum(count) =>
        {
            Some(5)
        }
        _ => None,
    }) && facts.len() == 5
}

fn compares(
    test: &Compare,
    op: Comparison,
    lhs: &impl Fn(&Number) -> bool,
    rhs: &impl Fn(&Number) -> bool,
) -> bool {
    let reverse = match op {
        Comparison::GreaterEqual => Comparison::LessEqual,
        Comparison::Greater => Comparison::Less,
        _ => op,
    };
    test.op == op && lhs(&test.lhs) && rhs(&test.rhs)
        || test.op == reverse && rhs(&test.lhs) && lhs(&test.rhs)
}

fn collect(clause: &Clause, found: &mut Vec<u8>, atom: &impl Fn(&Clause) -> Option<u8>) -> bool {
    if let Clause::And(lhs, rhs) = clause {
        return collect(lhs, found, atom) && collect(rhs, found, atom);
    }
    let Some(value) = atom(clause) else {
        return false;
    };
    if found.contains(&value) {
        return false;
    }
    found.push(value);
    true
}
