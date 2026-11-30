// Copyright Bret Taylor

//! Destroy executable trees without following their depth on the native stack.

use super::{Block, ChannelOperation, Expr, ExprKind, Stmt, Ty};

enum Node {
    Expression(Box<Expr>),
    Block(Block),
    Statement(Box<Stmt>),
}

fn take(value: &mut Expr, pending: &mut Vec<Node>) {
    pending.push(Node::Expression(Box::new(std::mem::replace(
        value,
        Expr::new(Ty::Unit, ExprKind::Unit),
    ))));
}

fn take_block(value: &mut Block, pending: &mut Vec<Node>) {
    pending.push(Node::Block(std::mem::replace(
        value,
        Block {
            statements: Vec::new(),
            tail: None,
        },
    )));
}

fn expression(value: &mut Expr, pending: &mut Vec<Node>) {
    match &mut value.kind {
        ExprKind::Array(values)
        | ExprKind::CheckedInteger { args: values, .. }
        | ExprKind::Call { args: values, .. } => pending.extend(
            values
                .drain(..)
                .map(|value| Node::Expression(Box::new(value))),
        ),
        ExprKind::RepeatArray(value)
        | ExprKind::Borrow(value)
        | ExprKind::Reinterpret(value)
        | ExprKind::Len(value)
        | ExprKind::ResultSuccess(value)
        | ExprKind::Cast { value, .. }
        | ExprKind::Project { base: value, .. }
        | ExprKind::AllocateStorage {
            capacity: value, ..
        }
        | ExprKind::InitializeStorage { value, .. }
        | ExprKind::ReleaseStorage { owner: value, .. } => take(value, pending),
        ExprKind::Binary { left, right, .. }
        | ExprKind::WrappingInteger { left, right, .. }
        | ExprKind::Index {
            base: left,
            index: right,
            ..
        } => {
            take(left, pending);
            take(right, pending);
        }
        ExprKind::Channel(operation) => match operation {
            ChannelOperation::Allocate {
                capacity: value, ..
            }
            | ChannelOperation::Send { value, .. }
            | ChannelOperation::CloseSender(value)
            | ChannelOperation::CloseReceiver(value) => take(value, pending),
            ChannelOperation::Receive { .. } | ChannelOperation::RequestClose { .. } => {}
        },
        ExprKind::Subslice { base, start, end } => {
            take(base, pending);
            take(start, pending);
            take(end, pending);
        }
        ExprKind::If {
            condition,
            then_body,
            else_body,
        } => {
            take(condition, pending);
            take_block(then_body, pending);
            pending.extend(else_body.take().map(Node::Block));
        }
        ExprKind::MatchResult {
            value,
            success_body,
            error_body,
            ..
        } => {
            take(value, pending);
            take_block(success_body, pending);
            take_block(error_body, pending);
        }
        ExprKind::Pack { fields, .. } => pending.extend(
            fields
                .drain(..)
                .map(|(_, value)| Node::Expression(Box::new(value))),
        ),
        ExprKind::MatchTag { value, arms } => {
            take(value, pending);
            pending.extend(arms.drain(..).map(|arm| Node::Block(arm.body)));
        }
        ExprKind::Unit
        | ExprKind::Number(_)
        | ExprKind::Local(_)
        | ExprKind::MoveLocal(_)
        | ExprKind::MoveField { .. }
        | ExprKind::Consume(_)
        | ExprKind::BorrowRecord { .. }
        | ExprKind::ReadBorrowedField { .. }
        | ExprKind::RecordArray { .. }
        | ExprKind::StorageExtent { .. }
        | ExprKind::PopStorage { .. }
        | ExprKind::TransferStorage { .. }
        | ExprKind::ResultError => {}
    }
}

fn block(value: &mut Block, pending: &mut Vec<Node>) {
    pending.extend(
        value
            .statements
            .drain(..)
            .map(|value| Node::Statement(Box::new(value))),
    );
    pending.extend(value.tail.take().map(Node::Expression));
}

fn statement(value: &mut Stmt, pending: &mut Vec<Node>) {
    match value {
        Stmt::Set(_, value)
        | Stmt::SetField { value, .. }
        | Stmt::SetBorrowedField { value, .. }
        | Stmt::Eval(value)
        | Stmt::Return(value) => take(value, pending),
        Stmt::Store { base, index, value } => {
            take(base, pending);
            take(index, pending);
            take(value, pending);
        }
        Stmt::While {
            condition, body, ..
        } => {
            take(condition, pending);
            take_block(body, pending);
        }
        Stmt::Assert(_) | Stmt::ApplyLemma { .. } | Stmt::ScopeCheck(_) => {}
    }
}

fn drain(mut pending: Vec<Node>) {
    while let Some(mut node) = pending.pop() {
        match &mut node {
            Node::Expression(value) => expression(value, &mut pending),
            Node::Block(value) => block(value, &mut pending),
            Node::Statement(value) => statement(value, &mut pending),
        }
    }
}

impl Drop for Expr {
    fn drop(&mut self) {
        let mut pending = Vec::new();
        expression(self, &mut pending);
        drain(pending);
    }
}

impl Drop for Block {
    fn drop(&mut self) {
        let mut pending = Vec::new();
        block(self, &mut pending);
        drain(pending);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ir::Binary, proof::LoopProof};

    #[test]
    fn drops_deep_executable_expressions_and_loops_without_native_recursion() {
        let mut expression = Expr::new(Ty::Unsigned(8), ExprKind::Number(7));
        let mut body = Block {
            statements: Vec::new(),
            tail: None,
        };
        for _ in 0..20_000 {
            expression = Expr::new(
                Ty::Unsigned(8),
                ExprKind::Binary {
                    op: Binary::Add,
                    left: Box::new(expression),
                    right: Box::new(Expr::new(Ty::Unsigned(8), ExprKind::Number(1))),
                    checked: true,
                },
            );
            body = Block {
                statements: vec![Stmt::While {
                    condition: Expr::new(Ty::Bool, ExprKind::Number(0)),
                    body,
                    proof: LoopProof::default(),
                }],
                tail: None,
            };
        }
        drop((expression, body));
    }
}
