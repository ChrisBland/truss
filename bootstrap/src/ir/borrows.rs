// Copyright Bret Taylor

use std::ops::Range;

use super::{Element, Expr, ExprKind, Ty};

/// A local and the region it occupies in that local's frame or borrowed storage.
/// Inline fields use word offsets. A standalone sequence occupies the whole region.
pub(crate) fn origin(mut value: &Expr) -> Option<(usize, Range<usize>)> {
    loop {
        match &value.kind {
            ExprKind::Local(id) => {
                let end = value.ty.record_pointee().map_or(usize::MAX, Ty::words);
                return Some((*id, 0..end));
            }
            ExprKind::Borrow(base) | ExprKind::Subslice { base, .. } => value = base,
            ExprKind::Call { args, .. } => value = args.get(value.borrowed_argument?)?,
            ExprKind::BorrowRecord { local, offset } => {
                let words = value.ty.record_pointee()?.words();
                return Some((*local, *offset..offset.checked_add(words)?));
            }
            ExprKind::ReadBorrowedField { local, offset }
                if matches!(value.ty, Ty::Slice { .. }) =>
            {
                return Some((*local, *offset..offset.checked_add(3)?));
            }
            ExprKind::RecordArray { local, offset, len } => {
                let element = value.ty.sequence_element()?;
                let words = Ty::Array { element, len: *len }.record_field_words()?;
                return Some((*local, *offset..offset.checked_add(words)?));
            }
            _ => return None,
        }
    }
}

pub(crate) fn is_returned_view(mut value: &Expr) -> bool {
    loop {
        match &value.kind {
            ExprKind::Borrow(base) | ExprKind::Subslice { base, .. } => value = base,
            ExprKind::Call { .. } => return value.borrowed_argument.is_some(),
            _ => return false,
        }
    }
}

pub(crate) fn check_call(args: &[Expr]) -> Result<(), &'static str> {
    let mut loans = Vec::<Loan>::new();
    let mut split = false;
    for arg in args {
        let Some(exclusive) = arg.ty.borrow_mutability() else {
            continue;
        };
        let Some((owner, region)) = origin(arg) else {
            continue;
        };
        let element = arg.ty.sequence_element();
        let view = simple_range(arg);
        for other in &loans {
            if owner != other.owner
                || !(exclusive || other.exclusive)
                || region.start.max(other.region.start) >= region.end.min(other.region.end)
            {
                continue;
            }
            if region != other.region || element != other.element || !disjoint(view, other.view) {
                return Err("call aliases an exclusive borrow");
            }
            split = true;
        }
        loans.push(Loan {
            owner,
            region,
            exclusive,
            element,
            view,
        });
    }
    // Argument evaluation must not write a boundary, replace the backing value,
    // or take another loan while preparing a split call's descriptors.
    if split && !args.iter().all(simple_argument) {
        return Err("call with split sequence borrows requires simple arguments");
    }
    Ok(())
}

struct Loan {
    owner: usize,
    region: Range<usize>,
    exclusive: bool,
    element: Option<Element>,
    view: Option<(Boundary, Boundary)>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Boundary {
    Literal(u64),
    Local(usize),
}

fn boundary(value: &Expr) -> Option<Boundary> {
    match value.kind {
        ExprKind::Number(value) => Some(Boundary::Literal(value)),
        ExprKind::Local(id) => Some(Boundary::Local(id)),
        _ => None,
    }
}

fn simple_base(value: &Expr) -> bool {
    match &value.kind {
        ExprKind::Local(_) | ExprKind::RecordArray { .. } => true,
        ExprKind::Borrow(base) => matches!(base.kind, ExprKind::Local(_)),
        _ => false,
    }
}

fn simple_range(value: &Expr) -> Option<(Boundary, Boundary)> {
    match &value.kind {
        ExprKind::Subslice { base, start, end } if simple_base(base) => {
            Some((boundary(start)?, boundary(end)?))
        }
        _ => None,
    }
}

fn disjoint(left: Option<(Boundary, Boundary)>, right: Option<(Boundary, Boundary)>) -> bool {
    match (left, right) {
        (Some((left_start, left_end)), Some((right_start, right_end))) => {
            ordered(left_end, right_start) || ordered(right_end, left_start)
        }
        _ => false,
    }
}

fn ordered(end: Boundary, start: Boundary) -> bool {
    match (end, start) {
        (Boundary::Literal(end), Boundary::Literal(start)) => end <= start,
        _ => end == start,
    }
}

fn simple_argument(value: &Expr) -> bool {
    match value.ty {
        Ty::Unsigned(_) | Ty::Bool => boundary(value).is_some(),
        Ty::Slice { .. } => simple_base(value) || simple_range(value).is_some(),
        Ty::RecordRef { .. } => matches!(
            value.kind,
            ExprKind::Local(_) | ExprKind::BorrowRecord { .. }
        ),
        _ => false,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn follows_deep_reborrows_without_native_recursion() {
        let ty = Ty::Slice {
            element: Element::Unsigned(8),
            mutable: false,
        };
        let mut value = Expr::new(ty, ExprKind::Local(7));
        for _ in 0..20_000 {
            value = Expr::new(ty, ExprKind::Borrow(Box::new(value)));
        }
        assert_eq!(origin(&value), Some((7, 0..usize::MAX)));
    }
}
