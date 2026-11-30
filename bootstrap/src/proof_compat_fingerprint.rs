// Copyright Bret Taylor

//! Lower the legacy fingerprint clause to a checked ranked equation.

use std::sync::Arc;

use super::super::super::{
    Binary, Element, FunctionProof, QuantifiedAction, QuantifiedClaim, QuantifiedPlace,
    SequencePoint, Term,
};
use super::super::{ObservedView, QuantifiedArgument, QuantifiedSequence, QuantifiedTerm};
use super::{
    Check, Checker, Comparison, Linear, LogicalBody, LogicalSequence, LogicalTerm, Predicate,
    RankedDefinition, RankedExpression, SourceBody, SourceTerm, State, Ty, path_limit,
};

// Namespace for ranked calls to this compiler-defined model. It has no package binding.
const FNV_WINDOW_BINDING: usize = usize::MAX;
const FNV_WINDOW_NAME: &str = "truss_internal_fnv_window";

pub(in crate::proof) fn fnv_window_call<T, P>(
    window: QuantifiedSequence<T, P>,
    extent: QuantifiedTerm<T, P>,
) -> QuantifiedTerm<T, P> {
    QuantifiedTerm::RankedCall {
        binding: FNV_WINDOW_BINDING,
        name: FNV_WINDOW_NAME.to_owned(),
        arguments: vec![
            QuantifiedArgument::Sequence(window),
            QuantifiedArgument::Integer(extent),
        ],
    }
}

pub(crate) fn historical_fingerprint_model() -> crate::ir::Function {
    let integer = Ty::Unsigned(64);
    let element = Element::Unsigned(8);
    let sequence = Ty::Slice {
        element,
        mutable: false,
    };
    let bytes = QuantifiedSequence::View {
        element,
        place: QuantifiedPlace {
            local: 0,
            field: None,
            element,
            old: false,
        },
    };
    let count = SourceTerm::Free(Term::Local(1));
    let constant = |value| Box::new(SourceTerm::Free(Term::Constant(value)));
    let prefix = SourceTerm::Subtract(Box::new(count.clone()), constant(1));
    let condition = SourceBody::Compare(Comparison::Equal, count.clone(), *constant(0));
    let domain = SourceBody::Compare(
        Comparison::LessEqual,
        count.clone(),
        SourceTerm::SequenceLength(Box::new(bytes.clone())),
    );
    let prefix_window = QuantifiedSequence::Slice {
        sequence: Box::new(bytes.clone()),
        first: constant(0),
        end: Box::new(prefix.clone()),
    };
    let byte = SourceTerm::SequenceRead {
        sequence: Box::new(bytes),
        index: Box::new(prefix.clone()),
        ty: Ty::Unsigned(8),
        projection: None,
    };
    let prior = fnv_window_call(prefix_window, prefix);
    let xor = SourceTerm::WordOperation {
        operator: Binary::BitXor,
        width: 64,
        left: Box::new(prior),
        right: Box::new(byte),
    };
    let next = SourceTerm::WordOperation {
        operator: Binary::Multiply,
        width: 64,
        left: Box::new(xor),
        right: constant(1099511628211),
    };
    let definition = RankedDefinition {
        binding: FNV_WINDOW_BINDING,
        name: FNV_WINDOW_NAME.to_owned(),
        parameters: vec![sequence, integer],
        result: Some(integer),
        requirements: vec![Predicate::Quantified(Box::new(QuantifiedClaim {
            formula: domain,
            action: QuantifiedAction::Claim,
        }))],
        rank: count,
        body: RankedExpression::If(
            condition,
            Box::new(RankedExpression::Term(*constant(14695981039346656037))),
            Box::new(RankedExpression::Term(next)),
        ),
    };
    crate::ir::Function {
        name: format!("model function {FNV_WINDOW_NAME}"),
        representation_scope: None,
        provider_specialization: None,
        parameters: 2,
        locals: vec![sequence, integer, Ty::Unit],
        mutable_locals: Vec::new(),
        host_io: false,
        reads: Vec::new(),
        has_proof: true,
        proof: FunctionProof {
            no_trap: true,
            uses_indexed_reads: true,
            ranked_definition: Some(Arc::new(definition)),
            ..Default::default()
        },
        calls: Vec::new(),
        result: Ty::Unit,
        borrowed_result: None,
        body: crate::ir::Block {
            statements: Vec::new(),
            tail: None,
        },
    }
}
impl Checker<'_> {
    pub(in crate::proof) fn apply_historical_fingerprint(
        &mut self,
        state: State,
        point: SequencePoint,
        count: Linear,
        expected: Linear,
        truth: bool,
    ) -> Check<Vec<State>> {
        self.enable_quantified_reads();
        let window = LogicalSequence::View {
            element: Element::Unsigned(8),
            place: ObservedView {
                base: point,
                length: count.clone(),
            },
        };
        let call = fnv_window_call(window, LogicalTerm::Free(count));
        let equality =
            LogicalBody::Compare(Comparison::Equal, call.clone(), LogicalTerm::Free(expected));
        let direct = self.assume_quantified(state.clone(), &equality, &[], truth)?;
        if truth {
            return Ok(direct);
        }
        let mut direct_holds = true;
        for path in &direct {
            if !self
                .cache
                .search_implication(&path.facts, &Linear::constant(-1))?
            {
                direct_holds = false;
                break;
            }
        }
        if direct_holds {
            return Ok(Vec::new());
        }
        let mut state = state;
        let LogicalTerm::RankedCall {
            binding,
            name,
            arguments,
        } = call
        else {
            return Err("fingerprint lowering requires a ranked application".into());
        };
        let (definition, frame, _) =
            self.ranked_application(&mut state, binding, &name, &arguments, &[])?;
        let LogicalBody::Compare(_, _, expected) = equality else {
            unreachable!()
        };
        let mut residual = Vec::new();
        for (derived, result) in self.evaluate_ranked_body(frame, &definition.body)? {
            let mut admitted = state.clone();
            admitted.facts = derived.facts;
            let equation = LogicalBody::Compare(
                Comparison::Equal,
                LogicalTerm::Free(result),
                expected.clone(),
            );
            residual.extend(self.assume_quantified(admitted, &equation, &[], false)?);
            path_limit(&mut residual)?;
        }
        Ok(residual)
    }
}
