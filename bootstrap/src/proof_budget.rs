// Copyright Bret Taylor

//! Protect recursive proof passes independently of their evaluation budgets.
//!
//! Ordinary parsing/lowering uses heap continuations. Proof elaboration and
//! evaluation still recurse, so inspect nesting on a heap worklist first. Tree
//! width is not proof work: unreachable arms and unused source subtrees must not
//! spend the evaluator's budget before path-sensitive execution begins. Each
//! evaluator keeps its own step/path/search limits at the point of actual work.

use crate::{ir, syntax};

const DEPTH: usize = 96;
const EXHAUSTED: &str = "proof resource budget exhausted (nesting depth)";

enum Source<'a> {
    Expr(&'a syntax::Expr),
    Block(&'a syntax::Block),
    Statement(&'a syntax::Statement),
}

pub(crate) fn source_depth(expression: &syntax::Expr) -> Result<(), String> {
    source_depth_work(vec![(Source::Expr(expression), 0)])
}

pub(crate) fn source_block_depth(body: &syntax::Block) -> Result<(), String> {
    source_depth_work(vec![(Source::Block(body), 0)])
}

fn source_depth_work(mut pending: Vec<(Source<'_>, usize)>) -> Result<(), String> {
    use syntax::{Expr as E, Statement as S};
    while let Some((node, depth)) = pending.pop() {
        if depth > DEPTH {
            return Err(EXHAUSTED.into());
        }
        let next = depth + 1;
        match node {
            Source::Block(body) => {
                pending.extend(
                    body.statements
                        .iter()
                        .map(|value| (Source::Statement(value), next)),
                );
                pending.extend(
                    body.tail
                        .as_deref()
                        .map(|value| (Source::Expr(value), next)),
                );
            }
            Source::Statement(value) => match value {
                S::Let { value, .. }
                | S::LetMutable { value, .. }
                | S::Assert(value)
                | S::Apply(value)
                | S::Return(value, _)
                | S::Expr(value) => pending.push((Source::Expr(value), next)),
                S::Assign { target, value } => {
                    pending.push((Source::Expr(target), next));
                    pending.push((Source::Expr(value), next));
                }
                S::While {
                    condition,
                    invariants,
                    decreases,
                    body,
                    ..
                } => {
                    pending.push((Source::Expr(condition), next));
                    pending.extend(invariants.iter().map(|value| (Source::Expr(value), next)));
                    pending.extend(decreases.as_ref().map(|value| (Source::Expr(value), next)));
                    pending.push((Source::Block(body), next));
                }
                S::Defer { .. } | S::ReturnUnit(_) => {}
            },
            Source::Expr(value) => match value {
                E::Unit | E::Number(_) | E::Bool(_) | E::Name(_) => {}
                E::Negate(value)
                | E::Try(value, _)
                | E::Borrow(value)
                | E::BorrowMutable(value)
                | E::Length(value)
                | E::Field(value, _)
                | E::Repeat { value, .. }
                | E::RepeatNamed { value, .. } => pending.push((Source::Expr(value), next)),
                E::Array(values) | E::Call { args: values, .. } => {
                    pending.extend(values.iter().map(|value| (Source::Expr(value), next)))
                }
                E::Record { fields, .. } => {
                    pending.extend(fields.iter().map(|(_, value)| (Source::Expr(value), next)))
                }
                E::Binary(_, left, right, ..) | E::Index(left, right) => {
                    pending.push((Source::Expr(left), next));
                    pending.push((Source::Expr(right), next));
                }
                E::SliceRange { base, start, end } => {
                    pending.push((Source::Expr(base), next));
                    pending.push((Source::Expr(start), next));
                    pending.push((Source::Expr(end), next));
                }
                E::If {
                    condition,
                    then_block,
                    else_block,
                } => {
                    pending.push((Source::Expr(condition), next));
                    pending.push((Source::Block(then_block), next));
                    pending.extend(else_block.as_ref().map(|body| (Source::Block(body), next)));
                }
                E::Match { value, arms } => {
                    pending.push((Source::Expr(value), next));
                    pending.extend(arms.iter().map(|(_, body)| (Source::Block(body), next)));
                }
            },
        }
    }
    Ok(())
}

enum Core<'a> {
    Expr(&'a ir::Expr),
    Block(&'a ir::Block),
    Statement(&'a ir::Stmt),
}

pub(crate) fn function_depth(body: &ir::Block) -> Result<(), String> {
    storage_effects(body).map(|_| ())
}

#[derive(Default)]
pub(crate) struct StorageEffects {
    pub(crate) allocates: bool,
    pub(crate) releases: bool,
    pub(crate) loops: bool,
}
pub(crate) fn storage_effects(body: &ir::Block) -> Result<StorageEffects, String> {
    use ir::{ChannelOperation as C, ExprKind as E, Stmt as S};
    let mut effects = StorageEffects::default();
    let mut pending = vec![(Core::Block(body), 0)];
    while let Some((node, depth)) = pending.pop() {
        if depth > DEPTH {
            return Err(EXHAUSTED.into());
        }
        let next = depth + 1;
        match node {
            Core::Block(body) => {
                pending.extend(
                    body.statements
                        .iter()
                        .map(|value| (Core::Statement(value), depth)),
                );
                pending.extend(body.tail.as_deref().map(|value| (Core::Expr(value), depth)));
            }
            Core::Statement(value) => match value {
                S::Set(_, value)
                | S::SetField { value, .. }
                | S::SetBorrowedField { value, .. }
                | S::Eval(value)
                | S::Return(value) => pending.push((Core::Expr(value), depth)),
                S::Store { base, index, value } => {
                    pending.push((Core::Expr(base), depth));
                    pending.push((Core::Expr(index), depth));
                    pending.push((Core::Expr(value), depth));
                }
                S::While {
                    condition, body, ..
                } => {
                    effects.loops = true;
                    pending.push((Core::Expr(condition), next));
                    pending.push((Core::Block(body), next));
                }
                S::Assert(_) | S::ApplyLemma { .. } | S::ScopeCheck(_) => {}
            },
            Core::Expr(expression) => match &expression.kind {
                E::Array(values)
                | E::CheckedInteger { args: values, .. }
                | E::Call { args: values, .. } => {
                    pending.extend(values.iter().map(|value| (Core::Expr(value), next)))
                }
                E::RepeatArray(value)
                | E::Borrow(value)
                | E::Reinterpret(value)
                | E::Len(value)
                | E::ResultSuccess(value)
                | E::Cast { value, .. }
                | E::Project { base: value, .. }
                | E::InitializeStorage { value, .. } => pending.push((Core::Expr(value), next)),
                E::ReleaseStorage {
                    owner,
                    return_on_nonempty,
                } => {
                    effects.releases |= !return_on_nonempty;
                    pending.push((Core::Expr(owner), next));
                }
                E::AllocateStorage { capacity, .. } => {
                    effects.allocates = true;
                    pending.push((Core::Expr(capacity), next));
                }
                E::Binary { left, right, .. }
                | E::WrappingInteger { left, right, .. }
                | E::Index {
                    base: left,
                    index: right,
                    ..
                } => {
                    pending.push((Core::Expr(left), next));
                    pending.push((Core::Expr(right), next));
                }
                E::Subslice { base, start, end } => {
                    pending.push((Core::Expr(base), next));
                    pending.push((Core::Expr(start), next));
                    pending.push((Core::Expr(end), next));
                }
                E::Channel(operation) => match operation {
                    C::Allocate {
                        capacity: value, ..
                    }
                    | C::Send { value, .. }
                    | C::CloseSender(value)
                    | C::CloseReceiver(value) => pending.push((Core::Expr(value), next)),
                    C::Receive { .. } | C::RequestClose { .. } => {}
                },
                E::If {
                    condition,
                    then_body,
                    else_body,
                } => {
                    pending.push((Core::Expr(condition), next));
                    pending.push((Core::Block(then_body), next));
                    pending.extend(else_body.as_ref().map(|body| (Core::Block(body), next)));
                }
                E::MatchResult {
                    value,
                    success_body,
                    error_body,
                    ..
                } => {
                    pending.push((Core::Expr(value), next));
                    pending.push((Core::Block(success_body), next));
                    pending.push((Core::Block(error_body), next));
                }
                E::Pack { fields, .. } => {
                    pending.extend(fields.iter().map(|(_, value)| (Core::Expr(value), next)))
                }
                E::MatchTag { value, arms } => {
                    pending.push((Core::Expr(value), next));
                    pending.extend(arms.iter().map(|arm| (Core::Block(&arm.body), next)));
                }
                E::Unit
                | E::Number(_)
                | E::Local(_)
                | E::MoveLocal(_)
                | E::MoveField { .. }
                | E::Consume(_)
                | E::BorrowRecord { .. }
                | E::ReadBorrowedField { .. }
                | E::RecordArray { .. }
                | E::StorageExtent { .. }
                | E::PopStorage { .. }
                | E::TransferStorage { .. }
                | E::ResultError => {}
            },
        }
    }
    Ok(effects)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn checks_proof_syntax_with_a_heap_walk_before_recursive_proof_work() {
        let mut value = syntax::Expr::Number(1);
        for _ in 0..10_000 {
            value = syntax::Expr::Negate(Box::new(value));
        }
        assert_eq!(source_depth(&value), Err(EXHAUSTED.into()));
        assert!(source_depth(&syntax::Expr::Number(1)).is_ok());
    }

    fn on_small_stack(action: impl FnOnce() + Send + 'static) {
        std::thread::Builder::new()
            .stack_size(256 * 1024)
            .spawn(action)
            .unwrap()
            .join()
            .unwrap();
    }

    #[test]
    fn depth_preflight_accepts_wide_source_and_core_on_a_small_stack() {
        on_small_stack(|| {
            let source = syntax::Block {
                statements: (0..20_000)
                    .map(|_| syntax::Statement::Expr(syntax::Expr::Unit))
                    .collect(),
                tail: Some(Box::new(syntax::Expr::Number(0))),
            };
            assert!(source_block_depth(&source).is_ok());
            let core = ir::Block {
                statements: (0..20_000)
                    .map(|_| ir::Stmt::Eval(ir::Expr::new(ir::Ty::Unit, ir::ExprKind::Unit)))
                    .collect(),
                tail: Some(Box::new(ir::Expr::new(
                    ir::Ty::Unsigned(8),
                    ir::ExprKind::Number(0),
                ))),
            };
            assert!(function_depth(&core).is_ok());
        });
    }

    #[test]
    fn proof_work_budget_counts_executed_work_instead_of_unreachable_nodes() {
        let units = "();\n".repeat(17_000);
        for (body, executes) in [
            (format!("if false {{ {units} }}\n0"), false),
            (format!("{units}0"), true),
        ] {
            let source = crate::parser::parse_source(&format!(
                "function main() -> UInt8 ensures result == 0 {{ {body} }}"
            ))
            .unwrap();
            let program = crate::elaborate::elaborate(&source, &[], false).unwrap();
            crate::core_validate::validate(&program).unwrap();
            let result = crate::proof::verify(&program, &mut crate::proof_cache::Cache::default());
            if executes {
                assert!(
                    result
                        .unwrap_err()
                        .contains("proof evaluation budget exhausted"),
                    "live proof execution must retain its work budget"
                );
            } else {
                result.unwrap();
            }
        }
    }
}
