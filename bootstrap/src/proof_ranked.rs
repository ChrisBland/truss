// Copyright Bret Taylor

use super::{
    Access, Builder, Check, ExternalFunctions, ImportedFunctions, LocalFunctions, Scope, Signature,
    TypeAliases, TypeParameters,
};
use crate::{
    ir::{self, ExprKind, ScopeCheck, Stmt, Ty},
    syntax,
};

pub(super) struct RankedBlock {
    pub(super) body: ir::Block,
    pub(super) locals: Vec<Ty>,
    pub(super) mutable_locals: Vec<usize>,
    pub(super) uses_indexed_reads: bool,
    pub(super) uses_record_reads: bool,
    pub(super) tracks_storage_contents: bool,
    pub(super) uses_stored_elements: bool,
}

impl<'a> Builder<'a, '_> {
    pub(super) fn ranked_lemma_block(
        &mut self,
        source: &'a syntax::Block,
        scope: &Scope<'a>,
        locals: Vec<Ty>,
        parameters: usize,
    ) -> Check<RankedBlock> {
        let args = locals[..parameters].to_vec();
        let access = args
            .iter()
            .map(|ty| Access {
                read: matches!(ty, Ty::Slice { .. }),
                write: false,
            })
            .collect();
        let signature = Signature {
            args,
            result: Ty::Unit,
            access,
            stdin: false,
            stdout: false,
            preserves_stdout: false,
            stderr: false,
            host_io: false,
            has_requirements: false,
            borrowed_result: None,
        };
        let previous_scope = self.types.set_scope(scope.proof_model);
        let previous_interface = self.types.set_interface(true);
        let mut builder = Builder {
            erased_names: Default::default(),
            entry: self.entry,
            definition: self.definition,
            representation_scope: None,
            declaration_model_scope: None,
            declaration_digests: None,
            signature: &signature,
            registry: self.registry,
            ordinary: &LocalFunctions::new(),
            externals: &ExternalFunctions::new(),
            imports: &ImportedFunctions::new(),
            proof_models: self.proof_models,
            fingerprint_compatibility: self.fingerprint_compatibility,
            provider_definition_ids: self.provider_definition_ids,
            model_dependencies: self.model_dependencies,
            computed_references: self.computed_references,
            caller_steps: self.caller_steps,
            aliases: &TypeAliases::new(),
            type_parameters: &TypeParameters::new(),
            types: self.types,
            locals,
            mutable_locals: Vec::new(),
            cleanups: Vec::new(),
            has_proof: true,
            tracks_storage_contents: false,
            uses_stored_elements: false,
            uses_mapped_elements: false,
            counted_callee: std::cell::Cell::new(None),
            uses_indexed_reads: false,
            uses_record_reads: false,
            source_verified: false,
            calls: Default::default(),
        };
        let typed = builder.block(source, scope, Some(Ty::Unit));
        builder.types.set_interface(previous_interface);
        builder.types.set_scope(previous_scope);
        let typed = typed?;
        if typed.value.is_some_and(|ty| ty != Ty::Unit)
            || !proof_block(&typed.block, &builder.locals)
        {
            return Err("a ranked model lemma needs a unit proof with scalar computation and forward branches".into());
        }
        Ok(RankedBlock {
            body: typed.block,
            locals: builder.locals,
            mutable_locals: builder.mutable_locals,
            uses_indexed_reads: builder.uses_indexed_reads,
            uses_record_reads: builder.uses_record_reads,
            tracks_storage_contents: builder.tracks_storage_contents,
            uses_stored_elements: builder.uses_stored_elements,
        })
    }
}

fn scalar(ty: Ty) -> bool {
    ty == Ty::Bool || ty.integer_bits().is_some()
}

fn proof_block(block: &ir::Block, locals: &[Ty]) -> bool {
    block.statements.iter().all(|statement| match statement {
        Stmt::Assert(_) | Stmt::ApplyLemma { .. } | Stmt::ScopeCheck(ScopeCheck::EndLoans) => true,
        Stmt::Set(local, value) => scalar(locals[*local]) && proof_expr(value, locals),
        Stmt::Eval(value) | Stmt::Return(value) => proof_expr(value, locals),
        _ => false,
    }) && block
        .tail
        .as_deref()
        .is_none_or(|value| proof_expr(value, locals))
}

fn proof_expr(value: &ir::Expr, locals: &[Ty]) -> bool {
    match &value.kind {
        ExprKind::Unit | ExprKind::Number(_) => true,
        ExprKind::Local(_) => scalar(value.ty),
        ExprKind::Len(base) => {
            matches!(base.kind, ExprKind::Local(_)) && matches!(base.ty, Ty::Slice { .. })
        }
        ExprKind::Binary { left, right, .. } => {
            proof_expr(left, locals) && proof_expr(right, locals)
        }
        ExprKind::Cast { value, .. } | ExprKind::Reinterpret(value) => proof_expr(value, locals),
        ExprKind::If {
            condition,
            then_body,
            else_body,
        } => {
            proof_expr(condition, locals)
                && proof_block(then_body, locals)
                && else_body
                    .as_ref()
                    .is_none_or(|body| proof_block(body, locals))
        }
        _ => false,
    }
}
