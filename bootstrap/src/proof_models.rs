// Copyright Bret Taylor

use std::collections::{BTreeMap, BTreeSet};

use super::{Check, TypeAliases, Types};
use crate::{ir::Ty, syntax};

pub(super) type ContractModels<'a> = BTreeMap<&'a str, Model<'a>>;

pub(super) struct Model<'a> {
    pub(super) params: Vec<(&'a str, Ty)>,
    pub(super) erased: BTreeSet<&'a str>,
    pub(super) sequences: BTreeSet<&'a str>,
    pub(super) body: ModelBody<'a>,
    pub(super) lemma_order: Option<usize>,
    pub(super) provider_assertions: Option<&'a [syntax::Expr]>,
    pub(super) refinement: Option<&'a syntax::Expr>,
    pub(super) opaque_declaration: bool,
}

#[derive(Clone, Copy)]
pub(super) enum ModelBody<'a> {
    Predicate(&'a syntax::Expr),
    Integer(&'a syntax::Expr),
    Ranked(&'a syntax::ModelExpression),
    Lemma(&'a syntax::ModelLemma),
}

pub(super) const MAX_MODEL_PARAMETERS: usize = 8;
pub(super) const MAX_MODEL_EXPANSIONS: usize = 128;
pub(super) const MAX_MODEL_DEPTH: usize = 16;

fn sequence_element_type(ty: &syntax::Type) -> Option<&syntax::Type> {
    let syntax::Type::Application(base, parameters) = ty else {
        return None;
    };
    match (base.as_ref(), parameters.as_slice()) {
        (syntax::Type::Named(name), [element]) if name == "Seq" => Some(element),
        _ => None,
    }
}

pub(super) fn reserved(name: &str) -> bool {
    matches!(
        name,
        "_" | "result"
            | "if"
            | "match"
            | "true"
            | "false"
            | "old"
            | "unchanged"
            | "to_natural"
            | "same_bytes"
            | "computed_bytes"
            | "same_sequence"
            | "same_elements"
            | "same_elements_range"
            | "mapped_elements"
            | "calls"
            | "same_elements_except"
            | "same_allocation"
            | "forall"
            | "instantiate"
            | "exists"
            | "apply"
            | "using"
    )
}

pub(super) fn collect<'a>(
    contract: &'a syntax::Contract,
    provider: Option<&'a syntax::Implementation>,
    types: &mut Types<'a>,
) -> Check<ContractModels<'a>> {
    let mut models = ContractModels::new();
    let mut refinements = BTreeMap::new();
    for definition in provider
        .into_iter()
        .flat_map(|provider| &provider.refinements)
    {
        if refinements
            .insert(definition.name.as_str(), definition)
            .is_some()
        {
            return Err(format!("duplicate model refinement {}", definition.name).into());
        }
    }
    let mut lemma_refinements = BTreeMap::new();
    for definition in provider
        .into_iter()
        .flat_map(|provider| &provider.lemma_refinements)
    {
        if lemma_refinements
            .insert(definition.name.as_str(), definition)
            .is_some()
        {
            return Err(format!("duplicate lemma refinement {}", definition.name).into());
        }
    }
    let predicates = contract.predicates.iter().map(|declaration| {
        (
            declaration.name.as_str(),
            &declaration.params,
            ModelBody::Predicate(&declaration.body),
            None,
        )
    });
    let lemmas = contract
        .lemmas
        .iter()
        .enumerate()
        .map(|(order, declaration)| {
            (
                declaration.name.as_str(),
                &declaration.params,
                ModelBody::Lemma(declaration),
                Some(order),
            )
        });
    let functions = contract.model_functions.iter().map(|declaration| {
        (
            declaration.name.as_str(),
            &declaration.params,
            if declaration.ranked.is_some() {
                ModelBody::Ranked(declaration)
            } else {
                ModelBody::Integer(&declaration.body)
            },
            None,
        )
    });
    for (name, declarations, body, lemma_order) in predicates.chain(lemmas).chain(functions) {
        if reserved(name)
            || contract
                .functions
                .iter()
                .any(|function| function.name == name)
            || models.contains_key(name)
        {
            return Err(format!("duplicate or reserved model name {name}").into());
        }
        if declarations.len() > MAX_MODEL_PARAMETERS {
            return Err("model parameter count exceeds checker capacity".into());
        }
        let opaque_formal = declarations
            .first()
            .filter(|param| sequence_element_type(&param.ty).is_none())
            .map(|param| types.ty(&param.ty, &TypeAliases::new()))
            .transpose()?
            .is_some_and(|ty| types.model_opaque_reference(ty));
        let abstract_model = matches!(body, ModelBody::Predicate(syntax::Expr::Name(marker)) if marker == "abstract");
        if abstract_model && !opaque_formal {
            return Err("abstract predicate requires an opaque first parameter".into());
        }
        let opaque_declaration = opaque_formal && abstract_model && types.declaration_only();
        let refinement = if opaque_formal && abstract_model && !opaque_declaration {
            let definition = refinements.remove(name).ok_or("missing model refinement")?;
            if definition.params != *declarations {
                return Err(format!("model refinement {name} has a different signature").into());
            }
            crate::proof_budget::source_depth(&definition.body)?;
            Some(&definition.body)
        } else {
            None
        };
        let provider_assertions = if matches!(body, ModelBody::Lemma(lemma) if matches!(lemma.proof, syntax::ModelLemmaProof::Provider))
        {
            if !opaque_formal {
                return Err("a provider lemma requires an opaque first parameter".into());
            }
            let definition = lemma_refinements
                .remove(name)
                .ok_or("missing provider lemma proof")?;
            if definition.params != *declarations {
                return Err(format!("lemma refinement {name} has a different signature").into());
            }
            for expression in &definition.assertions {
                crate::proof_budget::source_depth(expression)?;
            }
            Some(definition.assertions.as_slice())
        } else {
            None
        };
        let mut names = BTreeSet::new();
        let mut params = Vec::new();
        let mut erased = BTreeSet::new();
        let mut sequences = BTreeSet::new();
        for (index, param) in declarations.iter().enumerate() {
            let parameter = param.name.as_str();
            if reserved(parameter) || !names.insert(parameter) {
                return Err(format!("duplicate or reserved model parameter {parameter}").into());
            }
            if let Some(element) = sequence_element_type(&param.ty) {
                let element =
                    types.storage_element(element, &TypeAliases::new(), &BTreeMap::new())?;
                if refinement.is_some() || element.owned() {
                    return Err("a proof sequence requires a copyable element".into());
                }
                sequences.insert(parameter);
                params.push((
                    parameter,
                    Ty::Slice {
                        element,
                        mutable: false,
                    },
                ));
                continue;
            }
            if matches!(&param.ty, syntax::Type::Named(name) if name == "ErasedBytes") {
                if index == 0 || refinement.is_none() && !opaque_declaration {
                    return Err("ErasedBytes requires an opaque model parameter".into());
                }
                erased.insert(parameter);
                params.push((
                    parameter,
                    Ty::Slice {
                        element: crate::ir::Element::Unsigned(8),
                        mutable: false,
                    },
                ));
                continue;
            }
            let ty = types.ty(&param.ty, &TypeAliases::new())?;
            let allowed = if refinement.is_some()
                || provider_assertions.is_some()
                || opaque_declaration
            {
                let opaque = types.model_opaque_reference(ty)
                    && (opaque_declaration || types.model_opaque_layout(ty));
                if index == 0 {
                    opaque
                } else {
                    opaque
                        || ty.integer_bits().is_some()
                        || matches!(ty, Ty::Slice { element, mutable: false } if !element.owned())
                }
            } else {
                ty == Ty::Bool
                    || ty.integer_bits().is_some()
                    || matches!(ty, Ty::Slice { element, mutable: false } if !element.owned())
            };
            if !allowed {
                return Err(format!("unsupported type for model parameter {parameter}").into());
            }
            params.push((parameter, ty));
        }
        match body {
            ModelBody::Predicate(value) | ModelBody::Integer(value) => {
                crate::proof_budget::source_depth(value)?
            }
            ModelBody::Ranked(definition) => {
                let signature = definition
                    .ranked
                    .as_ref()
                    .ok_or("missing model function rank")?;
                for value in signature
                    .requires
                    .iter()
                    .chain([&signature.decreases, &definition.body])
                {
                    crate::proof_budget::source_depth(value)?;
                }
            }
            ModelBody::Lemma(lemma) => {
                for expression in lemma.requires.iter().chain([&lemma.ensures]) {
                    crate::proof_budget::source_depth(expression)?;
                }
                match &lemma.proof {
                    syntax::ModelLemmaProof::Provider => {}
                    syntax::ModelLemmaProof::Assertions(assertions) => {
                        for expression in assertions {
                            crate::proof_budget::source_depth(expression)?;
                        }
                    }
                    syntax::ModelLemmaProof::Ranked { decreases, body } => {
                        crate::proof_budget::source_depth(decreases)?;
                        crate::proof_budget::source_block_depth(body)?;
                    }
                }
            }
        }
        models.insert(
            name,
            Model {
                params,
                erased,
                sequences,
                body,
                lemma_order,
                provider_assertions,
                refinement,
                opaque_declaration,
            },
        );
    }
    if let Some((name, _)) = refinements.into_iter().next() {
        return Err(format!("model refinement {name} has no abstract declaration").into());
    }
    if let Some((name, _)) = lemma_refinements.into_iter().next() {
        return Err(format!("lemma refinement {name} has no abstract declaration").into());
    }
    Ok(models)
}

pub(super) fn accepts(expected: Ty, actual: Ty) -> bool {
    expected == actual
        || matches!((expected, actual), (Ty::RecordRef { id: a, mutable: false, .. },
            Ty::Aggregate { id: b, .. } | Ty::RecordRef { id: b, .. }) if a == b)
        || matches!((expected, actual), (Ty::Slice { element: a, mutable: false },
            Ty::Slice { element: b, mutable: true }) if a == b)
}
