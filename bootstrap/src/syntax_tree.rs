// Copyright Bret Taylor

//! Heap worklists for source-tree cloning and destruction. The public syntax
//! stays boxed; native call-stack depth is independent of source-tree depth.

use super::{Block, Expr, Statement, Type};

#[derive(Clone, Copy)]
enum Node<'a> {
    Expression(&'a Expr),
    Type(&'a Type),
    Block(&'a Block),
    Statement(&'a Statement),
}

#[derive(Default)]
struct Copies {
    expressions: Vec<Expr>,
    types: Vec<Type>,
    blocks: Vec<Block>,
    statements: Vec<Statement>,
}

impl Copies {
    fn expressions(&mut self, count: usize) -> Vec<Expr> {
        self.expressions.split_off(self.expressions.len() - count)
    }

    fn types(&mut self, count: usize) -> Vec<Type> {
        self.types.split_off(self.types.len() - count)
    }

    fn blocks(&mut self, count: usize) -> Vec<Block> {
        self.blocks.split_off(self.blocks.len() - count)
    }

    fn expression(&mut self) -> Expr {
        self.expressions.pop().unwrap()
    }
    fn ty(&mut self) -> Type {
        self.types.pop().unwrap()
    }
    fn block(&mut self) -> Block {
        self.blocks.pop().unwrap()
    }
}

impl Clone for Expr {
    fn clone(&self) -> Self {
        clone_tree(Node::Expression(self)).expression()
    }
}

impl Clone for Type {
    fn clone(&self) -> Self {
        clone_tree(Node::Type(self)).ty()
    }
}

impl Clone for Block {
    fn clone(&self) -> Self {
        clone_tree(Node::Block(self)).block()
    }
}

impl PartialEq for Expr {
    fn eq(&self, other: &Self) -> bool {
        equal_tree(Node::Expression(self), Node::Expression(other))
    }
}
impl Eq for Expr {}
impl PartialEq for Type {
    fn eq(&self, other: &Self) -> bool {
        equal_tree(Node::Type(self), Node::Type(other))
    }
}
impl Eq for Type {}
impl PartialEq for Block {
    fn eq(&self, other: &Self) -> bool {
        equal_tree(Node::Block(self), Node::Block(other))
    }
}
impl Eq for Block {}
impl PartialEq for Statement {
    fn eq(&self, other: &Self) -> bool {
        equal_tree(Node::Statement(self), Node::Statement(other))
    }
}
impl Eq for Statement {}

fn same_metadata(left: Node<'_>, right: Node<'_>) -> bool {
    match (left, right) {
        (Node::Expression(left), Node::Expression(right))
            if std::mem::discriminant(left) == std::mem::discriminant(right) =>
        {
            match (left, right) {
                (Expr::Number(left), Expr::Number(right)) => left == right,
                (Expr::Bool(left), Expr::Bool(right)) => left == right,
                (Expr::Name(left), Expr::Name(right)) => left == right,
                (Expr::Repeat { count: left, .. }, Expr::Repeat { count: right, .. }) => {
                    left == right
                }
                (Expr::RepeatNamed { count: left, .. }, Expr::RepeatNamed { count: right, .. }) => {
                    left == right
                }
                (Expr::Field(_, left), Expr::Field(_, right)) => left == right,
                (Expr::Binary(left, ..), Expr::Binary(right, ..)) => left == right,
                (
                    Expr::Call {
                        path: left,
                        type_arguments: lt,
                        args: la,
                        ..
                    },
                    Expr::Call {
                        path: right,
                        type_arguments: rt,
                        args: ra,
                        ..
                    },
                ) => left == right && lt.len() == rt.len() && la.len() == ra.len(),
                (
                    Expr::Record {
                        qualifier: lq,
                        name: ln,
                        fields: lf,
                    },
                    Expr::Record {
                        qualifier: rq,
                        name: rn,
                        fields: rf,
                    },
                ) => {
                    lq == rq
                        && ln == rn
                        && lf.len() == rf.len()
                        && lf
                            .iter()
                            .zip(rf)
                            .all(|((left, _), (right, _))| left == right)
                }
                (
                    Expr::If {
                        else_block: left, ..
                    },
                    Expr::If {
                        else_block: right, ..
                    },
                ) => left.is_some() == right.is_some(),
                (Expr::Match { arms: left, .. }, Expr::Match { arms: right, .. }) => {
                    left.len() == right.len()
                        && left
                            .iter()
                            .zip(right)
                            .all(|((left, _), (right, _))| left == right)
                }
                _ => true,
            }
        }
        (Node::Type(left), Node::Type(right))
            if std::mem::discriminant(left) == std::mem::discriminant(right) =>
        {
            match (left, right) {
                (Type::Named(left), Type::Named(right)) => left == right,
                (Type::Associated(left), Type::Associated(right)) => left == right,
                (Type::Array(_, left), Type::Array(_, right)) => left == right,
                (Type::NamedArray(_, left), Type::NamedArray(_, right)) => left == right,
                _ => true,
            }
        }
        (Node::Block(left), Node::Block(right)) => {
            left.statements.len() == right.statements.len()
                && left.tail.is_some() == right.tail.is_some()
        }
        (Node::Statement(left), Node::Statement(right))
            if std::mem::discriminant(left) == std::mem::discriminant(right) =>
        {
            match (left, right) {
                (
                    Statement::Let {
                        name: ln, ty: lt, ..
                    },
                    Statement::Let {
                        name: rn, ty: rt, ..
                    },
                )
                | (
                    Statement::LetMutable {
                        name: ln, ty: lt, ..
                    },
                    Statement::LetMutable {
                        name: rn, ty: rt, ..
                    },
                ) => ln == rn && lt.is_some() == rt.is_some(),
                (
                    Statement::While {
                        invariants: li,
                        decreases: ld,
                        ..
                    },
                    Statement::While {
                        invariants: ri,
                        decreases: rd,
                        ..
                    },
                ) => li.len() == ri.len() && ld.is_some() == rd.is_some(),
                (
                    Statement::Defer {
                        path: lp,
                        owner: lo,
                    },
                    Statement::Defer {
                        path: rp,
                        owner: ro,
                    },
                ) => lp == rp && lo == ro,
                _ => true,
            }
        }
        _ => false,
    }
}

fn equal_tree(left: Node<'_>, right: Node<'_>) -> bool {
    let mut pending = vec![(left, right)];
    while let Some((left, right)) = pending.pop() {
        if !same_metadata(left, right) {
            return false;
        }
        let left = children(left);
        let right = children(right);
        if left.len() != right.len() {
            return false;
        }
        pending.extend(left.into_iter().zip(right));
    }
    true
}

fn children(node: Node<'_>) -> Vec<Node<'_>> {
    let mut result = Vec::new();
    match node {
        Node::Expression(expression) => match expression {
            Expr::Negate(value)
            | Expr::Try(value, _)
            | Expr::Borrow(value)
            | Expr::BorrowMutable(value)
            | Expr::Length(value)
            | Expr::Field(value, _)
            | Expr::Repeat { value, .. }
            | Expr::RepeatNamed { value, .. } => result.push(Node::Expression(value)),
            Expr::Array(values) => result.extend(values.iter().map(Node::Expression)),
            Expr::Record { fields, .. } => {
                result.extend(fields.iter().map(|(_, value)| Node::Expression(value)))
            }
            Expr::Binary(_, left, right, ..) | Expr::Index(left, right) => {
                result.push(Node::Expression(left));
                result.push(Node::Expression(right));
            }
            Expr::Call {
                type_arguments,
                args,
                ..
            } => {
                result.extend(type_arguments.iter().map(Node::Type));
                result.extend(args.iter().map(Node::Expression));
            }
            Expr::SliceRange { base, start, end } => {
                result.extend([
                    Node::Expression(base),
                    Node::Expression(start),
                    Node::Expression(end),
                ]);
            }
            Expr::If {
                condition,
                then_block,
                else_block,
            } => {
                result.push(Node::Expression(condition));
                result.push(Node::Block(then_block));
                result.extend(else_block.as_ref().map(Node::Block));
            }
            Expr::Match { value, arms } => {
                result.push(Node::Expression(value));
                result.extend(arms.iter().map(|(_, block)| Node::Block(block)));
            }
            Expr::Unit | Expr::Number(_) | Expr::Bool(_) | Expr::Name(_) => {}
        },
        Node::Type(ty) => match ty {
            Type::Application(base, arguments) => {
                result.push(Node::Type(base));
                result.extend(arguments.iter().map(Node::Type));
            }
            Type::Slice(value)
            | Type::Ref(value)
            | Type::MutableRef(value)
            | Type::Array(value, _)
            | Type::NamedArray(value, _)
            | Type::Option(value) => result.push(Node::Type(value)),
            Type::Result(success, failure) => {
                result.push(Node::Type(success));
                result.push(Node::Type(failure));
            }
            _ => {}
        },
        Node::Block(block) => {
            result.extend(block.statements.iter().map(Node::Statement));
            result.extend(block.tail.as_deref().map(Node::Expression));
        }
        Node::Statement(statement) => match statement {
            Statement::Let { ty, value, .. } | Statement::LetMutable { ty, value, .. } => {
                result.extend(ty.as_ref().map(Node::Type));
                result.push(Node::Expression(value));
            }
            Statement::Assign { target, value } => {
                result.push(Node::Expression(target));
                result.push(Node::Expression(value));
            }
            Statement::While {
                condition,
                invariants,
                decreases,
                body,
                ..
            } => {
                result.push(Node::Expression(condition));
                result.extend(invariants.iter().map(Node::Expression));
                result.extend(decreases.as_ref().map(Node::Expression));
                result.push(Node::Block(body));
            }
            Statement::Assert(value)
            | Statement::Apply(value)
            | Statement::Return(value, _)
            | Statement::Expr(value) => result.push(Node::Expression(value)),
            Statement::Defer { .. } | Statement::ReturnUnit(_) => {}
        },
    }
    result
}

fn clone_tree(root: Node<'_>) -> Copies {
    let mut copies = Copies::default();
    let mut pending = vec![(root, false)];
    while let Some((node, ready)) = pending.pop() {
        if !ready {
            pending.push((node, true));
            pending.extend(children(node).into_iter().rev().map(|node| (node, false)));
            continue;
        }
        match node {
            Node::Expression(expression) => {
                let expression = match expression {
                    Expr::Unit => Expr::Unit,
                    Expr::Number(value) => Expr::Number(*value),
                    Expr::Bool(value) => Expr::Bool(*value),
                    Expr::Name(name) => Expr::Name(name.clone()),
                    Expr::Negate(_) => Expr::Negate(Box::new(copies.expression())),
                    Expr::Try(_, span) => Expr::Try(Box::new(copies.expression()), span.clone()),
                    Expr::Borrow(_) => Expr::Borrow(Box::new(copies.expression())),
                    Expr::BorrowMutable(_) => Expr::BorrowMutable(Box::new(copies.expression())),
                    Expr::Length(_) => Expr::Length(Box::new(copies.expression())),
                    Expr::Field(_, name) => {
                        Expr::Field(Box::new(copies.expression()), name.clone())
                    }
                    Expr::Array(values) => Expr::Array(copies.expressions(values.len())),
                    Expr::Repeat { count, .. } => Expr::Repeat {
                        value: Box::new(copies.expression()),
                        count: *count,
                    },
                    Expr::RepeatNamed { count, .. } => Expr::RepeatNamed {
                        value: Box::new(copies.expression()),
                        count: count.clone(),
                    },
                    Expr::Record {
                        qualifier,
                        name,
                        fields,
                    } => {
                        let values = copies.expressions(fields.len());
                        Expr::Record {
                            qualifier: qualifier.clone(),
                            name: name.clone(),
                            fields: fields
                                .iter()
                                .map(|(name, _)| name.clone())
                                .zip(values)
                                .collect(),
                        }
                    }
                    Expr::Binary(operation, _, _, span) => {
                        let mut values = copies.expressions(2).into_iter();
                        Expr::Binary(
                            *operation,
                            Box::new(values.next().unwrap()),
                            Box::new(values.next().unwrap()),
                            *span,
                        )
                    }
                    Expr::Index(_, _) => {
                        let mut values = copies.expressions(2).into_iter();
                        Expr::Index(
                            Box::new(values.next().unwrap()),
                            Box::new(values.next().unwrap()),
                        )
                    }
                    Expr::Call {
                        path,
                        type_arguments,
                        args,
                        span,
                    } => Expr::Call {
                        path: path.clone(),
                        type_arguments: copies.types(type_arguments.len()),
                        args: copies.expressions(args.len()),
                        span: span.clone(),
                    },
                    Expr::SliceRange { .. } => {
                        let mut values = copies.expressions(3).into_iter();
                        Expr::SliceRange {
                            base: Box::new(values.next().unwrap()),
                            start: Box::new(values.next().unwrap()),
                            end: Box::new(values.next().unwrap()),
                        }
                    }
                    Expr::If { else_block, .. } => {
                        let mut blocks = copies
                            .blocks(1 + usize::from(else_block.is_some()))
                            .into_iter();
                        Expr::If {
                            condition: Box::new(copies.expression()),
                            then_block: blocks.next().unwrap(),
                            else_block: blocks.next(),
                        }
                    }
                    Expr::Match { arms, .. } => {
                        let blocks = copies.blocks(arms.len());
                        Expr::Match {
                            value: Box::new(copies.expression()),
                            arms: arms
                                .iter()
                                .map(|(pattern, _)| pattern.clone())
                                .zip(blocks)
                                .collect(),
                        }
                    }
                };
                copies.expressions.push(expression);
            }
            Node::Type(ty) => {
                let ty = match ty {
                    Type::Unit => Type::Unit,
                    Type::UInt8 => Type::UInt8,
                    Type::UInt16 => Type::UInt16,
                    Type::UnsignedWord => Type::UnsignedWord,
                    Type::Natural => Type::Natural,
                    Type::Bool => Type::Bool,
                    Type::Named(name) => Type::Named(name.clone()),
                    Type::Associated(reference) => Type::Associated(reference.clone()),
                    Type::Application(_, arguments) => {
                        let mut values = copies.types(arguments.len() + 1).into_iter();
                        Type::Application(Box::new(values.next().unwrap()), values.collect())
                    }
                    Type::Slice(_) => Type::Slice(Box::new(copies.ty())),
                    Type::Ref(_) => Type::Ref(Box::new(copies.ty())),
                    Type::MutableRef(_) => Type::MutableRef(Box::new(copies.ty())),
                    Type::Array(_, count) => Type::Array(Box::new(copies.ty()), *count),
                    Type::NamedArray(_, count) => {
                        Type::NamedArray(Box::new(copies.ty()), count.clone())
                    }
                    Type::Option(_) => Type::Option(Box::new(copies.ty())),
                    Type::Result(_, _) => {
                        let mut values = copies.types(2).into_iter();
                        Type::Result(
                            Box::new(values.next().unwrap()),
                            Box::new(values.next().unwrap()),
                        )
                    }
                };
                copies.types.push(ty);
            }
            Node::Block(block) => {
                let statements = copies
                    .statements
                    .split_off(copies.statements.len() - block.statements.len());
                let tail = block.tail.as_ref().map(|_| Box::new(copies.expression()));
                copies.blocks.push(Block { statements, tail });
            }
            Node::Statement(statement) => {
                let statement = match statement {
                    Statement::Let { name, ty, .. } => Statement::Let {
                        name: name.clone(),
                        ty: ty.as_ref().map(|_| copies.ty()),
                        value: copies.expression(),
                    },
                    Statement::LetMutable { name, ty, .. } => Statement::LetMutable {
                        name: name.clone(),
                        ty: ty.as_ref().map(|_| copies.ty()),
                        value: copies.expression(),
                    },
                    Statement::Assign { .. } => {
                        let mut values = copies.expressions(2).into_iter();
                        Statement::Assign {
                            target: values.next().unwrap(),
                            value: values.next().unwrap(),
                        }
                    }
                    Statement::While {
                        invariants,
                        decreases,
                        locations,
                        ..
                    } => {
                        let mut values = copies
                            .expressions(1 + invariants.len() + usize::from(decreases.is_some()))
                            .into_iter();
                        let condition = values.next().unwrap();
                        let invariants = values.by_ref().take(invariants.len()).collect();
                        Statement::While {
                            condition,
                            invariants,
                            decreases: values.next(),
                            body: copies.block(),
                            locations: locations.clone(),
                        }
                    }
                    Statement::Assert(_) => Statement::Assert(copies.expression()),
                    Statement::Apply(_) => Statement::Apply(copies.expression()),
                    Statement::Return(_, span) => {
                        Statement::Return(copies.expression(), span.clone())
                    }
                    Statement::Expr(_) => Statement::Expr(copies.expression()),
                    Statement::ReturnUnit(span) => Statement::ReturnUnit(span.clone()),
                    Statement::Defer { path, owner } => Statement::Defer {
                        path: path.clone(),
                        owner: owner.clone(),
                    },
                };
                copies.statements.push(statement);
            }
        }
    }
    copies
}

enum OwnedNode {
    Expression(Expr),
    Type(Type),
    Block(Block),
    Statement(Statement),
}

fn take_expression(value: &mut Expr, pending: &mut Vec<OwnedNode>) {
    pending.push(OwnedNode::Expression(std::mem::replace(value, Expr::Unit)));
}
fn take_type(value: &mut Type, pending: &mut Vec<OwnedNode>) {
    pending.push(OwnedNode::Type(std::mem::replace(value, Type::Unit)));
}
fn empty_block() -> Block {
    Block {
        statements: Vec::new(),
        tail: None,
    }
}

fn detach_expression(expression: &mut Expr, pending: &mut Vec<OwnedNode>) {
    match expression {
        Expr::Negate(value)
        | Expr::Try(value, _)
        | Expr::Borrow(value)
        | Expr::BorrowMutable(value)
        | Expr::Length(value)
        | Expr::Field(value, _)
        | Expr::Repeat { value, .. }
        | Expr::RepeatNamed { value, .. } => take_expression(value, pending),
        Expr::Array(values) => pending.extend(values.drain(..).map(OwnedNode::Expression)),
        Expr::Record { fields, .. } => pending.extend(
            fields
                .drain(..)
                .map(|(_, value)| OwnedNode::Expression(value)),
        ),
        Expr::Binary(_, left, right, ..) | Expr::Index(left, right) => {
            take_expression(left, pending);
            take_expression(right, pending);
        }
        Expr::Call {
            type_arguments,
            args,
            ..
        } => {
            pending.extend(type_arguments.drain(..).map(OwnedNode::Type));
            pending.extend(args.drain(..).map(OwnedNode::Expression));
        }
        Expr::SliceRange { base, start, end } => {
            take_expression(base, pending);
            take_expression(start, pending);
            take_expression(end, pending);
        }
        Expr::If {
            condition,
            then_block,
            else_block,
        } => {
            take_expression(condition, pending);
            pending.push(OwnedNode::Block(std::mem::replace(
                then_block,
                empty_block(),
            )));
            pending.extend(else_block.take().map(OwnedNode::Block));
        }
        Expr::Match { value, arms } => {
            take_expression(value, pending);
            pending.extend(arms.drain(..).map(|(_, block)| OwnedNode::Block(block)));
        }
        Expr::Unit | Expr::Number(_) | Expr::Bool(_) | Expr::Name(_) => {}
    }
}

fn detach_type(ty: &mut Type, pending: &mut Vec<OwnedNode>) {
    match ty {
        Type::Application(base, arguments) => {
            take_type(base, pending);
            pending.extend(arguments.drain(..).map(OwnedNode::Type));
        }
        Type::Slice(value)
        | Type::Ref(value)
        | Type::MutableRef(value)
        | Type::Array(value, _)
        | Type::NamedArray(value, _)
        | Type::Option(value) => take_type(value, pending),
        Type::Result(success, failure) => {
            take_type(success, pending);
            take_type(failure, pending);
        }
        _ => {}
    }
}

fn detach_block(block: &mut Block, pending: &mut Vec<OwnedNode>) {
    pending.extend(block.statements.drain(..).map(OwnedNode::Statement));
    pending.extend(block.tail.take().map(|value| OwnedNode::Expression(*value)));
}

fn detach_statement(statement: &mut Statement, pending: &mut Vec<OwnedNode>) {
    match statement {
        Statement::Let { ty, value, .. } | Statement::LetMutable { ty, value, .. } => {
            pending.extend(ty.take().map(OwnedNode::Type));
            take_expression(value, pending);
        }
        Statement::Assign { target, value } => {
            take_expression(target, pending);
            take_expression(value, pending);
        }
        Statement::While {
            condition,
            invariants,
            decreases,
            body,
            ..
        } => {
            take_expression(condition, pending);
            pending.extend(invariants.drain(..).map(OwnedNode::Expression));
            pending.extend(decreases.take().map(OwnedNode::Expression));
            pending.push(OwnedNode::Block(std::mem::replace(body, empty_block())));
        }
        Statement::Assert(value)
        | Statement::Apply(value)
        | Statement::Return(value, _)
        | Statement::Expr(value) => take_expression(value, pending),
        Statement::ReturnUnit(_) | Statement::Defer { .. } => {}
    }
}

fn drop_detached(mut pending: Vec<OwnedNode>) {
    while let Some(mut node) = pending.pop() {
        match &mut node {
            OwnedNode::Expression(value) => detach_expression(value, &mut pending),
            OwnedNode::Type(value) => detach_type(value, &mut pending),
            OwnedNode::Block(value) => detach_block(value, &mut pending),
            OwnedNode::Statement(value) => detach_statement(value, &mut pending),
        }
        // Every detached child has become a leaf or an empty container. Its
        // automatic field destruction therefore uses only constant depth.
    }
}

impl Drop for Expr {
    fn drop(&mut self) {
        let mut pending = Vec::new();
        detach_expression(self, &mut pending);
        drop_detached(pending);
    }
}
impl Drop for Type {
    fn drop(&mut self) {
        let mut pending = Vec::new();
        detach_type(self, &mut pending);
        drop_detached(pending);
    }
}
impl Drop for Block {
    fn drop(&mut self) {
        let mut pending = Vec::new();
        detach_block(self, &mut pending);
        drop_detached(pending);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::syntax::Op;

    #[test]
    fn cloning_preserves_source_order_and_mixed_syntax_shapes() {
        for source in [
            include_str!("../../compiler/parse.truss"),
            include_str!("../../compiler/heap_storage.truss"),
            include_str!("../../compiler/proof_check.truss"),
        ] {
            let source = crate::parser::parse_source(source).unwrap();
            let copy = source.clone();
            assert_eq!(source, copy);
        }
    }

    #[test]
    fn clones_and_drops_deep_expressions_types_and_blocks_on_heap_worklists() {
        let mut expression = Expr::Number(7);
        let mut ty = Type::UInt8;
        let mut block = empty_block();
        for _ in 0..20_000 {
            expression = Expr::Binary(
                Op::Add,
                Box::new(expression),
                Box::new(Expr::Number(1)),
                None,
            );
            ty = Type::Option(Box::new(ty));
            block = Block {
                statements: vec![Statement::While {
                    condition: Expr::Bool(false),
                    invariants: Vec::new(),
                    decreases: None,
                    locations: None,
                    body: block,
                }],
                tail: None,
            };
        }
        let expression_copy = expression.clone();
        let ty_copy = ty.clone();
        let block_copy = block.clone();
        assert!(expression == expression_copy);
        assert!(ty == ty_copy);
        assert!(block == block_copy);
        let mut current = &expression_copy;
        let mut depth = 0;
        while let Expr::Binary(Op::Add, left, right, ..) = current {
            assert!(matches!(right.as_ref(), Expr::Number(1)));
            current = left;
            depth += 1;
        }
        assert_eq!(depth, 20_000);
        assert!(matches!(current, Expr::Number(7)));
        let mut current = &ty_copy;
        let mut depth = 0;
        while let Type::Option(inner) = current {
            current = inner;
            depth += 1;
        }
        assert_eq!(depth, 20_000);
        assert!(matches!(current, Type::UInt8));
        let mut current = &block_copy;
        let mut depth = 0;
        while let [Statement::While { body, .. }] = current.statements.as_slice() {
            current = body;
            depth += 1;
        }
        assert_eq!(depth, 20_000);
        drop((expression, expression_copy, ty, ty_copy, block, block_copy));
    }
}
