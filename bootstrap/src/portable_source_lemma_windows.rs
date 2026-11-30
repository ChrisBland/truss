// Copyright Bret Taylor

//! Restrict and compose pointwise equal immutable byte windows.
use super::super::{Records, View};
use super::{Check, Checker, Formula, Scope, Value, add, compare, subtract};
use crate::proof::Comparison;

struct Window {
    left: usize,
    right: usize,
    at: Value,
    offset: Value,
    length: Value,
}

impl Window {
    fn in_scope(formula: &Formula) -> Option<Self> {
        let Formula::Bytes {
            left,
            right,
            left_at,
            right_at,
            length,
        } = formula
        else {
            return None;
        };
        Some(Self {
            left: *left,
            right: *right,
            at: left_at.clone(),
            offset: right_at.clone(),
            length: length.clone(),
        })
    }

    fn reversed(&self) -> Self {
        Self {
            left: self.right,
            right: self.left,
            at: self.offset.clone(),
            offset: self.at.clone(),
            length: self.length.clone(),
        }
    }
}

fn view_origin(view: &View) -> Option<(usize, Value)> {
    match view {
        View::Argument(root) => Some((*root, Value::Integer(0))),
        View::Written(..) => None,
        View::Slice(parent, start, _) => {
            let (root, prior) = view_origin(parent)?;
            Some((root, add(prior, *start.clone())))
        }
    }
}

impl Checker<'_, '_> {
    // A checked byte window entails its pointwise equality over any
    // covered prefix, once both logical views are independently defined.
    pub(in super::super) fn window_proves_contents(
        &mut self,
        scope: &Scope,
        extent: &Value,
        body: &Formula,
    ) -> Check<bool> {
        if !matches!(self.source.records, Records::Runtime(_)) {
            return Ok(false);
        }
        let Formula::Compare(
            Comparison::Equal,
            Value::Read(left, i, None, 8),
            Value::Read(right, j, None, 8),
        ) = body
        else {
            return Ok(false);
        };
        if **i != Value::Bound(0) || **j != Value::Bound(0) {
            return Ok(false);
        }
        let mut windows = scope
            .formulas
            .iter()
            .filter_map(Window::in_scope)
            .peekable();
        if windows.peek().is_none() {
            return Ok(false);
        }
        let open = std::cell::Cell::new(false);
        let find_bound = |value: &Value, _| {
            if matches!(value, Value::Bound(_)) {
                open.set(true);
            }
            None
        };
        left.map(0, &find_bound);
        right.map(0, &find_bound);
        extent.map(0, &find_bound);
        if open.get() {
            return Ok(false);
        }
        let Some((left_root, left_at)) = view_origin(left) else {
            return Ok(false);
        };
        let Some((right_root, right_at)) = view_origin(right) else {
            return Ok(false);
        };
        let mut applicable = None;
        for window in windows.flat_map(|w| [w.reversed(), w]) {
            self.step()?;
            if window.left != left_root
                || window.right != right_root
                || !self.direct_affine(scope, Comparison::Equal, &window.at, &left_at)
                || !self.direct_affine(scope, Comparison::Equal, &window.offset, &right_at)
            {
                continue;
            }
            let covered = self.direct_affine(scope, Comparison::LessEqual, extent, &window.length);
            if applicable.is_none() || covered {
                applicable = Some(window.length);
            }
            if covered {
                break;
            }
        }
        let Some(window) = applicable else {
            return Ok(false);
        };
        let (_, _, left_count) = self.defined_view(scope, left)?;
        let (_, _, right_count) = self.defined_view(scope, right)?;
        let count = self.defined_scalar(scope, extent.clone())?;
        for (start, end) in [
            (Value::Integer(0), count.clone()),
            (count.clone(), left_count),
            (count.clone(), right_count),
            (count, window),
        ] {
            self.require(scope, &compare(Comparison::LessEqual, start, end))?;
        }
        Ok(true)
    }

    pub(super) fn reflexive_window(&mut self, scope: &Scope, formula: &Formula) -> Check<bool> {
        let Some(goal) = Window::in_scope(formula) else {
            return Ok(false);
        };
        if goal.left != goal.right
            || !self.direct_implies(scope, Comparison::Equal, &goal.at, &goal.offset)
            || !self.nonnegative_extent(scope, &goal.length)
        {
            return Ok(false);
        }
        let length = Value::Length(Box::new(super::super::View::Argument(goal.left)));
        let zero = Value::Integer(0);
        self.require(
            scope,
            &super::compare(Comparison::LessEqual, zero, goal.at.clone()),
        )?;
        self.require(
            scope,
            &super::compare(Comparison::LessEqual, add(goal.at, goal.length), length),
        )?;
        Ok(true)
    }

    pub(super) fn compose_windows(&mut self, scope: &Scope, formula: &Formula) -> Check<bool> {
        let Some(goal) = Window::in_scope(formula) else {
            return Ok(false);
        };
        if !self.nonnegative_extent(scope, &goal.length) {
            return Ok(false);
        }
        let known: Vec<_> = scope
            .formulas
            .iter()
            .filter_map(Window::in_scope)
            .flat_map(|same| [same.reversed(), same])
            .collect();
        for first in known.iter().filter(|first| first.left == goal.left) {
            self.step()?;
            let shift = subtract(goal.at.clone(), first.at.clone());
            if !self.in_window(scope, &shift, &goal.length, &first.length) {
                continue;
            }
            let middle = add(first.offset.clone(), shift);
            if first.right == goal.right
                && self.direct_implies(scope, Comparison::Equal, &middle, &goal.offset)
            {
                return Ok(true);
            }
            for second in known
                .iter()
                .filter(|second| second.left == first.right && second.right == goal.right)
            {
                self.step()?;
                let shift = subtract(goal.offset.clone(), second.offset.clone());
                if self.in_window(scope, &shift, &goal.length, &second.length)
                    && self.direct_implies(
                        scope,
                        Comparison::Equal,
                        &middle,
                        &add(second.at.clone(), shift),
                    )
                {
                    return Ok(true);
                }
            }
        }
        Ok(false)
    }

    fn nonnegative_extent(&mut self, scope: &Scope, length: &Value) -> bool {
        matches!(length, Value::Argument(_) | Value::Length(_))
            || self.direct_implies(scope, Comparison::LessEqual, &Value::Integer(0), length)
    }

    fn in_window(&mut self, scope: &Scope, shift: &Value, count: &Value, extent: &Value) -> bool {
        self.direct_implies(scope, Comparison::LessEqual, &Value::Integer(0), shift)
            && self.direct_implies(
                scope,
                Comparison::LessEqual,
                &add(shift.clone(), count.clone()),
                extent,
            )
    }
}
