// Copyright Bret Taylor

//! The checked storage summary used when an operation calls a reserve theorem.

use super::super::super::super::{Place, Projection, Root};
use super::{Clause, Compare, Guard, LogicalPlace, Number};
use crate::proof::Comparison::{self, Equal, Greater, GreaterEqual, Less, LessEqual};

pub(in super::super) fn matches_reserve(actual: &Clause, original_field: usize) -> bool {
    let root = |root, at_entry| LogicalPlace {
        place: Place {
            root,
            projections: Vec::new(),
        },
        at_entry,
    };
    let old = root(Root::Parameter(0), true);
    let extra = Number::Scalar(root(Root::Parameter(1), false));
    let limit = Number::Scalar(root(Root::Parameter(2), false));
    let result = root(Root::Result, false);
    let payload = |tag| LogicalPlace {
        place: result
            .place
            .clone()
            .project(Projection::Payload { tag, index: 0 }),
        at_entry: false,
    };
    let field = |ordinal| LogicalPlace {
        place: payload(1).place.project(Projection::Field(ordinal)),
        at_entry: false,
    };
    let ready = payload(0);
    let failed = field(original_field);
    let reason = field(1 - original_field);

    let len = Number::Length(old.clone());
    let cap = Number::Capacity(old.clone());
    let required = Number::Add(Box::new(len.clone()), Box::new(extra));
    let doubled = Number::Scale(2, Box::new(cap.clone()));
    let capacity = Number::Capacity(ready.clone());
    let success = all([
        Clause::SameElements(ready.clone(), old.clone()),
        compare(Equal, &Number::Length(ready.clone()), &len),
        compare(GreaterEqual, &capacity, &cap),
        compare(LessEqual, &capacity, &limit),
        compare(GreaterEqual, &capacity, &required),
        choice(
            test(LessEqual, &required, &cap),
            all([
                compare(Equal, &capacity, &cap),
                Clause::SameAllocation(ready, old.clone()),
            ]),
            choice(
                test(GreaterEqual, &doubled, &limit),
                compare(Equal, &capacity, &limit),
                choice(
                    test(GreaterEqual, &doubled, &required),
                    compare(Equal, &capacity, &doubled),
                    compare(Equal, &capacity, &required),
                ),
            ),
        ),
    ]);
    let rejected = |count: &Number| Clause::Rejected {
        error: reason.clone(),
        count: count.clone(),
    };
    let cap_overflow = test(Greater, &cap, &limit);
    let failure = all([
        Clause::SameElements(failed.clone(), old.clone()),
        Clause::SameAllocation(failed.clone(), old),
        compare(Equal, &Number::Length(failed.clone()), &len),
        compare(Equal, &Number::Capacity(failed), &cap),
        Clause::Disjunction(or(cap_overflow.clone(), test(Greater, &required, &cap))),
        choice(
            or(cap_overflow, test(Greater, &required, &limit)),
            Clause::Match(
                reason.clone(),
                [
                    Box::new(Clause::Truth(true)),
                    Box::new(Clause::Truth(false)),
                ],
            ),
            choice(
                test(GreaterEqual, &doubled, &limit),
                rejected(&limit),
                choice(
                    test(GreaterEqual, &doubled, &required),
                    rejected(&doubled),
                    rejected(&required),
                ),
            ),
        ),
    ]);
    same_clause(
        actual,
        &Clause::Match(result, [Box::new(success), Box::new(failure)]),
    )
}

fn all<const N: usize>(clauses: [Clause; N]) -> Clause {
    clauses
        .into_iter()
        .reduce(|a, b| Clause::And(Box::new(a), Box::new(b)))
        .unwrap()
}

fn choice(condition: Guard, yes: Clause, no: Clause) -> Clause {
    Clause::If(condition, Box::new(yes), Box::new(no))
}

fn or(left: Guard, right: Guard) -> Guard {
    Guard::Or(Box::new(left), Box::new(right))
}

fn test(op: Comparison, lhs: &Number, rhs: &Number) -> Guard {
    Guard::Compare(Compare {
        op,
        lhs: lhs.clone(),
        rhs: rhs.clone(),
    })
}

fn compare(op: Comparison, lhs: &Number, rhs: &Number) -> Clause {
    Clause::Compare(Compare {
        op,
        lhs: lhs.clone(),
        rhs: rhs.clone(),
    })
}

fn normalized(test: &Compare) -> (Comparison, &Number, &Number) {
    match test.op {
        Less => (Greater, &test.rhs, &test.lhs),
        LessEqual => (GreaterEqual, &test.rhs, &test.lhs),
        op => (op, &test.lhs, &test.rhs),
    }
}

fn same_number(left: &Number, right: &Number) -> bool {
    match (left, right) {
        (Number::Add(a, b), Number::Add(x, y)) => {
            same_number(a, x) && same_number(b, y) || same_number(a, y) && same_number(b, x)
        }
        _ => left == right,
    }
}

fn same_compare(left: &Compare, right: &Compare) -> bool {
    let (op, a, b) = normalized(left);
    let (other, x, y) = normalized(right);
    op == other
        && (same_number(a, x) && same_number(b, y)
            || op == Equal && same_number(a, y) && same_number(b, x))
}

fn same_guard(left: &Guard, right: &Guard) -> bool {
    match (left, right) {
        (Guard::Compare(left), Guard::Compare(right)) => same_compare(left, right),
        (Guard::Or(a, b), Guard::Or(x, y)) => {
            same_guard(a, x) && same_guard(b, y) || same_guard(a, y) && same_guard(b, x)
        }
        _ => false,
    }
}

fn flatten<'a>(clause: &'a Clause, terms: &mut Vec<&'a Clause>) {
    if let Clause::And(left, right) = clause {
        flatten(left, terms);
        flatten(right, terms);
    } else {
        terms.push(clause);
    }
}

fn same_clause(left: &Clause, right: &Clause) -> bool {
    match (left, right) {
        (Clause::And(..), Clause::And(..)) => {
            let mut actual = Vec::new();
            let mut expected = Vec::new();
            flatten(left, &mut actual);
            flatten(right, &mut expected);
            for term in expected {
                let Some(at) = actual.iter().position(|seen| same_clause(seen, term)) else {
                    return false;
                };
                actual.swap_remove(at);
            }
            actual.is_empty()
        }
        (Clause::Truth(a), Clause::Truth(b)) => a == b,
        (Clause::Compare(a), Clause::Compare(b)) => same_compare(a, b),
        (Clause::Disjunction(a), Clause::Disjunction(b)) => same_guard(a, b),
        (Clause::If(a, x, y), Clause::If(b, j, k)) => {
            same_guard(a, b) && same_clause(x, j) && same_clause(y, k)
        }
        (Clause::Match(a, [x, y]), Clause::Match(b, [j, k])) => {
            a == b && same_clause(x, j) && same_clause(y, k)
        }
        (Clause::SameElements(a, b), Clause::SameElements(x, y))
        | (Clause::SameAllocation(a, b), Clause::SameAllocation(x, y)) => {
            a == x && b == y || a == y && b == x
        }
        (Clause::Rejected { error: a, count: x }, Clause::Rejected { error: b, count: y }) => {
            a == b && same_number(x, y)
        }
        _ => false,
    }
}
