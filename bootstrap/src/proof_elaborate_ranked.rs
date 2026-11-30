// Copyright Bret Taylor

//! Elaborate total model definitions into erased proof functions.

use std::sync::Arc;

use super::{Builder, Check, Model, ModelBody, PredicateContext, ProofClause, Scope, proof_branch};
use crate::{
    ir::{self, Ty},
    proof::{FunctionProof, RankedDefinition, RankedExpression},
    syntax::{Expr, ModelExpression},
};

impl<'a> Builder<'a, '_> {
    pub(super) fn has_ranked_model_expression(&self, source: &Expr, scope: &Scope<'a>) -> bool {
        match source {
            Expr::Call { path, args, .. } => {
                path == &["unfold"]
                    || self
                        .resolve_model(path, scope)
                        .is_ok_and(|(_, _, model)| matches!(model.body, ModelBody::Ranked(_)))
                    || matches!(path.as_slice(), [name] if matches!(name.as_str(),
                    "old" | "to_natural" | "bitwise_xor" | "wrapping_multiply" | "word_remainder"))
                        && args
                            .iter()
                            .any(|argument| self.has_ranked_model_expression(argument, scope))
            }
            Expr::Binary(_, left, right, _) | Expr::Index(left, right) => {
                self.has_ranked_model_expression(left, scope)
                    || self.has_ranked_model_expression(right, scope)
            }
            Expr::Length(value) | Expr::Field(value, _) | Expr::Negate(value) => {
                self.has_ranked_model_expression(value, scope)
            }
            _ => false,
        }
    }

    pub(super) fn elaborate_ranked_model(
        &mut self,
        binding: usize,
        name: &'a str,
        model: &Model<'a>,
        declaration: &'a ModelExpression,
        scope: &Scope<'a>,
    ) -> Check<ir::Function> {
        let signature = declaration
            .ranked
            .as_ref()
            .ok_or("ranked function needs a signature")?;
        let mut scope = scope.clone();
        scope.ranked_model = Some((binding, name, false));
        let result = signature
            .result
            .as_ref()
            .map(|ty| self.types.ty(ty, &super::super::TypeAliases::new()))
            .transpose()?;
        if result.is_some_and(|ty| ty.integer_bits().is_none()) {
            return Err("a ranked function result must be Integer or an integer word".into());
        }
        let parameters: Vec<_> = model.params.iter().map(|(_, ty)| *ty).collect();
        if parameters.iter().any(|ty| {
            ty.integer_bits().is_none() && !matches!(ty, Ty::Slice { mutable: false, .. })
        }) {
            return Err(
                "ranked model parameters must be integer words or read-only sequences".into(),
            );
        }
        let requirements = signature
            .requires
            .iter()
            .map(|condition| {
                let mut context = PredicateContext::new(ProofClause::Requirement);
                let predicate = self.elaborate_proof_predicate(condition, &scope, &mut context)?;
                predicate.check_requirement_placement()?;
                Ok(predicate)
            })
            .collect::<Check<_>>()?;
        let rank = self.quantified_term(&signature.decreases, &scope, &[])?;
        scope.ranked_model = Some((binding, name, true));
        let body = self.ranked_model_body(&declaration.body, &scope)?;
        Ok(ir::Function {
            name: format!("model function {name}"),
            representation_scope: None,
            provider_specialization: None,
            parameters: parameters.len(),
            locals: parameters.iter().copied().chain([Ty::Unit]).collect(),
            mutable_locals: Vec::new(),
            host_io: false,
            reads: Vec::new(),
            has_proof: true,
            proof: FunctionProof {
                no_trap: true,
                lemma_binding: Some(binding),
                uses_indexed_reads: true,
                uses_record_reads: true,
                ranked_definition: Some(Arc::new(RankedDefinition {
                    binding,
                    name: name.to_owned(),
                    parameters,
                    result,
                    requirements,
                    rank,
                    body,
                })),
                ..Default::default()
            },
            calls: Vec::new(),
            result: Ty::Unit,
            borrowed_result: None,
            body: ir::Block {
                statements: Vec::new(),
                tail: None,
            },
        })
    }

    fn ranked_model_body(
        &self,
        expression: &'a Expr,
        scope: &Scope<'a>,
    ) -> Check<RankedExpression> {
        if let Expr::If {
            condition,
            then_block,
            else_block,
        } = expression
        {
            let else_block = else_block
                .as_ref()
                .ok_or("ranked model conditional needs both branches")?;
            let mut context = PredicateContext::new(ProofClause::Assertion);
            let guard = self.quantified_body(condition, scope, &mut Vec::new(), &mut context)?;
            return Ok(RankedExpression::If(
                guard,
                Box::new(self.ranked_model_body(proof_branch(then_block)?, scope)?),
                Box::new(self.ranked_model_body(proof_branch(else_block)?, scope)?),
            ));
        }
        Ok(RankedExpression::Term(self.quantified_term(
            expression,
            scope,
            &[],
        )?))
    }
}
