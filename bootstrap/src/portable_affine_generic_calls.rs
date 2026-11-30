// Copyright Bret Taylor

//! Apply a sibling's declared pre-layout contract at an explicit nominal instantiation.

use super::{
    Binders, Check, OUTSIDE, ProjectionType, Projector, Scope, Type, TypeArgument, Value, scalar,
    shapes, syntax,
};
use crate::{
    ir::{self, Callee, ExprKind},
    syntax::GenericDomain,
};
use std::collections::{BTreeMap, BTreeSet};

pub(in crate::portable_affine) struct Call {
    pub(super) ordinal: usize,
    // This declaration is proof-only; its record views have the caller's
    // exact symbolic view identities. It never enters the native worklist.
    target: CallTarget,
    pub(in crate::portable_affine) result_fields: Option<Vec<ir::Ty>>,
    pub(in crate::portable_affine) option_payload: Option<Vec<(i128, i128)>>,
}

enum CallTarget {
    Projected(ir::Function),
    Nominal(ir::Function),
    RecordWriter(ir::Function),
    RecordPair(ir::Function),
    Reserve(super::super::StorageMotion, ir::Function),
    Concrete(usize),
}

impl Call {
    pub(in crate::portable_affine) fn projected(ordinal: usize, function: ir::Function) -> Self {
        Self {
            ordinal,
            target: CallTarget::Nominal(function),
            result_fields: None,
            option_payload: None,
        }
    }

    pub(in crate::portable_affine) fn reserve(
        motion: super::super::StorageMotion,
        function: ir::Function,
    ) -> Self {
        Self {
            ordinal: usize::MAX,
            target: CallTarget::Reserve(motion, function),
            result_fields: None,
            option_payload: None,
        }
    }

    pub(in crate::portable_affine) fn is_reserve(&self) -> bool {
        self.storage_motion().is_some()
    }

    pub(in crate::portable_affine) fn storage_motion(&self) -> Option<super::super::StorageMotion> {
        match self.target {
            CallTarget::Reserve(motion, _) => Some(motion),
            _ => None,
        }
    }

    pub(in crate::portable_affine) fn record_writer(
        ordinal: usize,
        function: ir::Function,
    ) -> Self {
        Self {
            ordinal,
            target: CallTarget::RecordWriter(function),
            result_fields: None,
            option_payload: None,
        }
    }

    pub(in crate::portable_affine) fn record_pair(ordinal: usize, function: ir::Function) -> Self {
        Self {
            ordinal,
            target: CallTarget::RecordPair(function),
            result_fields: None,
            option_payload: None,
        }
    }

    pub(in crate::portable_affine) fn replaces_record_pair(&self) -> bool {
        matches!(self.target, CallTarget::RecordPair(_))
    }

    pub(in crate::portable_affine) fn writes_borrowed_owner(&self) -> bool {
        matches!(self.target, CallTarget::RecordWriter(_))
    }

    pub(in crate::portable_affine) fn host_io(&self) -> bool {
        match &self.target {
            CallTarget::Projected(function)
            | CallTarget::Nominal(function)
            | CallTarget::RecordWriter(function)
            | CallTarget::RecordPair(function)
            | CallTarget::Reserve(_, function) => function.host_io,
            CallTarget::Concrete(_) => false,
        }
    }

    pub(in crate::portable_affine) fn nominal(&self) -> bool {
        matches!(self.target, CallTarget::Nominal(_))
    }

    pub(in crate::portable_affine) fn function<'a>(
        &'a self,
        program: &'a ir::Program,
    ) -> Check<&'a ir::Function> {
        match &self.target {
            CallTarget::Projected(function)
            | CallTarget::Nominal(function)
            | CallTarget::RecordWriter(function)
            | CallTarget::RecordPair(function)
            | CallTarget::Reserve(_, function) => Ok(function),
            CallTarget::Concrete(id) => program.functions.get(*id).ok_or_else(|| OUTSIDE.into()),
        }
    }
}

fn type_argument(caller: &Binders<'_>, source: &Type) -> Check<TypeArgument> {
    if let Type::Named(name) = source
        && let Some(argument) = caller.get(name.as_str())
    {
        return Ok(*argument);
    }
    let ty = scalar(source, caller)?;
    if ty == super::UNIT {
        return Err(OUTSIDE.into());
    }
    Ok(TypeArgument::Observed(ty))
}

fn in_domain(actual: TypeArgument, domain: Option<GenericDomain>) -> bool {
    if domain.is_none() {
        return true;
    }
    match actual {
        TypeArgument::Observed(ProjectionType::Formal(_, actual)) => {
            Some(actual) == domain
                || domain == Some(GenericDomain::Equatable)
                || actual == GenericDomain::UnsignedInteger
                    && domain == Some(GenericDomain::Integer)
        }
        TypeArgument::Observed(ProjectionType::Concrete(ir::Ty::Unsigned(_))) => true,
        TypeArgument::Observed(ProjectionType::Concrete(ir::Ty::Signed(_))) => {
            domain != Some(GenericDomain::UnsignedInteger)
        }
        TypeArgument::Observed(ProjectionType::Concrete(ir::Ty::Bool)) => {
            domain == Some(GenericDomain::Equatable)
        }
        _ => false,
    }
}

impl<'a> Projector<'a> {
    pub(super) fn call(
        &mut self,
        name: &str,
        type_arguments: &[Type],
        arguments: &'a [syntax::Expr],
        scope: &Scope<'a>,
    ) -> Check<Value> {
        let (ordinal, declaration) = self
            .interface_functions
            .iter()
            .enumerate()
            .find(|(_, candidate)| candidate.name == name)
            .ok_or(OUTSIDE)?;
        let concrete_writer = super::writable_record_prefix_summary(declaration, self.records);
        let writes_prefixes = declaration.result == Type::Unit
            && declaration
                .effects
                .iter()
                .any(|effect| matches!(effect, syntax::Effect::Write(_)));
        if type_arguments.len() != declaration.type_parameters.len()
            || arguments.len() != declaration.params.len()
            || !concrete_writer
                && !declaration
                    .type_parameter_domains
                    .iter()
                    .any(Option::is_some)
            || declaration.body.is_some()
            || !declaration.terminates
            || declaration.borrowed_result.is_some()
            || !declaration.imports.is_empty()
            || declaration.deterministic_bytes
        {
            return Err(OUTSIDE.into());
        }
        // Validate the declaration's binder names and domains before replacing
        // them with the exact nominal arguments seen at this call.
        if !concrete_writer {
            super::binders(declaration, true)?;
        }
        let mut binders = Binders::new();
        for (slot, (formal, source)) in declaration
            .type_parameters
            .iter()
            .zip(type_arguments)
            .enumerate()
        {
            let actual = type_argument(&self.binders, source)?;
            if !in_domain(actual, declaration.type_parameter_domains[slot]) {
                return Err(OUTSIDE.into());
            }
            binders.insert(formal, actual);
        }
        let mut views = BTreeMap::new();
        let mut origins = BTreeSet::new();
        let mut values = Vec::new();
        let mut parameters = Vec::new();
        for (slot, (formal, argument)) in declaration.params.iter().zip(arguments).enumerate() {
            let (ty, shape) = shapes::parameter(&formal.ty, &binders, self.records, slot)?;
            let ty = if let Some(shape) = shape {
                let (place, reborrow) = match argument {
                    syntax::Expr::Borrow(place) => (place.as_ref(), true),
                    place => (place, false),
                };
                let syntax::Expr::Name(name) = place else {
                    return Err(OUTSIDE.into());
                };
                let &(actual_slot, actual) = scope.get(name.as_str()).ok_or(OUTSIDE)?;
                let ProjectionType::RecordView {
                    slot: actual,
                    width,
                    mutable,
                } = actual
                else {
                    return Err(OUTSIDE.into());
                };
                let writing = matches!(ty, ProjectionType::RecordView { mutable: true, .. });
                if self.views.get(&actual_slot) != Some(&shape)
                    || writes_prefixes && !origins.insert(actual_slot)
                    || (if writing {
                        !writes_prefixes
                            || !mutable
                            || reborrow
                            || !self.writes.contains(&actual_slot)
                    } else {
                        mutable != reborrow
                    })
                {
                    return Err(OUTSIDE.into());
                }
                let actual = ProjectionType::RecordView {
                    slot: actual,
                    width,
                    mutable: writing,
                };
                views.insert(slot, shape);
                actual
            } else {
                ty
            };
            let (value, actual) = self.expression(argument, scope, Some(ty))?;
            if actual != Some(ty) {
                return Err(OUTSIDE.into());
            }
            values.push(value);
            parameters.push(ty);
        }
        let (result, result_record) =
            shapes::result(&declaration.result, &binders, self.records, true)?;
        if views.is_empty() && result != super::WIDE
            || !matches!(result, ProjectionType::IndexOption | ProjectionType::RecordOption(_) | super::WIDE)
                && !(writes_prefixes && result == super::UNIT)
            || matches!(result, ProjectionType::RecordOption(_))
                && (self.result != result || self.result_record != result_record
                    || declaration.type_parameters.iter().enumerate().any(|(index, name)| {
                        !matches!(binders.get(name.as_str()),
                            Some(TypeArgument::Observed(ProjectionType::Formal(ordinal, domain)))
                                if usize::from(*ordinal) == index && Some(*domain) == declaration.type_parameter_domains[index])
                    }))
        {
            return Err(OUTSIDE.into());
        }
        let mut reads = Vec::new();
        let mut writes = Vec::new();
        for effect in &declaration.effects {
            let (name, slots) = match effect {
                syntax::Effect::Read(name) => (name, &mut reads),
                syntax::Effect::Write(name) if writes_prefixes => (name, &mut writes),
                _ => return Err(OUTSIDE.into()),
            };
            let slot = declaration
                .params
                .iter()
                .position(|param| param.name == *name)
                .ok_or(OUTSIDE)?;
            if !views.contains_key(&slot) || slots.contains(&slot) {
                return Err(OUTSIDE.into());
            }
            slots.push(slot);
        }
        if reads.len() != views.len()
            || writes_prefixes && writes.len() != 1
            || writes.iter().any(|&slot| !parameters[slot].mutable_view())
        {
            return Err(OUTSIDE.into());
        }
        let mut scoped = Projector {
            locals: parameters.iter().map(|ty| ty.carrier()).collect(),
            result,
            result_record,
            views,
            binders,
            has_plain: false,
            equalities: &[],
            mutable: Vec::new(),
            in_loop: false,
            records: self.records,
            interface_functions: &[],
            models: self.models,
            concrete: self.concrete,
            calls: Vec::new(),
            first_call: 0,
            writes,
            postcondition: false,
        };
        if writes_prefixes {
            let mut summary = declaration.clone();
            summary.ensures = summary.ensures.as_ref().and_then(prefix_conclusions);
            if summary.ensures.is_none() {
                return Err(OUTSIDE.into());
            }
            return self.push_call(ordinal, &summary, parameters, reads, values, &mut scoped);
        }
        self.push_call(ordinal, declaration, parameters, reads, values, &mut scoped)
    }

    // The provider inventory checks the selected body in a separate claim.
    // The caller projects the exact signature and records the dependency edge.
    pub(super) fn slice_call(
        &mut self,
        name: &str,
        type_arguments: &[Type],
        arguments: &'a [syntax::Expr],
        scope: &Scope<'a>,
    ) -> Check<Value> {
        let (ordinal, declaration) = self
            .interface_functions
            .iter()
            .enumerate()
            .find(|(_, candidate)| candidate.name == name)
            .ok_or(OUTSIDE)?;
        if !declaration.terminates
            || declaration.borrowed_result.is_some()
            || !declaration.imports.is_empty()
            || declaration.deterministic_bytes
            || !(super::has_nominal_slice(declaration) || self.concrete.contains_key(&ordinal))
            || declaration
                .type_parameter_domains
                .iter()
                .any(Option::is_some)
            || type_arguments.len() != declaration.type_parameters.len()
            || arguments.len() != declaration.params.len()
        {
            return Err(OUTSIDE.into());
        }
        if !declaration.type_parameters.is_empty() {
            super::binders(declaration, true)?;
        }
        let binders = declaration
            .type_parameters
            .iter()
            .zip(type_arguments)
            .map(|(formal, actual)| {
                if let TypeArgument::Phantom(ordinal) = type_argument(&self.binders, actual)? {
                    Ok((formal.as_str(), TypeArgument::Phantom(ordinal)))
                } else {
                    Err(OUTSIDE.into())
                }
            })
            .collect::<Check<Binders<'_>>>()?;
        let (result, shape) = shapes::result(&declaration.result, &binders, self.records, true)?;
        if !(result == super::UNIT
            || matches!(result, super::WIDE | ProjectionType::RecordResult(_))
                && declaration.ensures.is_some())
        {
            return Err(OUTSIDE.into());
        }
        if let Some(shape) = &shape {
            if self
                .result_record
                .as_ref()
                .is_some_and(|current| current != shape)
            {
                return Err(OUTSIDE.into());
            }
            self.result_record = Some(shape.clone());
        }
        let mut values = Vec::new();
        let mut parameters = Vec::new();
        let mut origins = BTreeSet::new();
        for (slot, (formal, argument)) in declaration.params.iter().zip(arguments).enumerate() {
            let (ty, _) =
                shapes::projected_parameter(&formal.ty, &binders, self.records, slot, true)?;
            if ty.view() {
                let actual = match argument {
                    syntax::Expr::Borrow(source) if !ty.mutable_view() => source.as_ref(),
                    syntax::Expr::BorrowMutable(source) if ty.mutable_view() => {
                        let syntax::Expr::SliceRange { base, .. } = source.as_ref() else {
                            return Err(OUTSIDE.into());
                        };
                        base.as_ref()
                    }
                    source => source,
                };
                let syntax::Expr::Name(name) = actual else {
                    return Err(OUTSIDE.into());
                };
                let &(origin, _) = scope.get(name.as_str()).ok_or(OUTSIDE)?;
                if !origins.insert(origin) {
                    return Err(OUTSIDE.into());
                }
            }
            let (value, actual) = self.expression(argument, scope, Some(ty))?;
            if actual != Some(ty) {
                return Err(OUTSIDE.into());
            }
            values.push(value);
            parameters.push(ty);
        }
        if declaration.type_parameters.is_empty() {
            let target = *self.concrete.get(&ordinal).ok_or(OUTSIDE)?;
            let result_fields = shape
                .as_ref()
                .map(|shape| {
                    shape
                        .ranges()?
                        .into_iter()
                        .map(|field| field.map(|field| field.ty).ok_or(OUTSIDE.into()))
                        .collect::<Check<_>>()
                })
                .transpose()?;
            let id = self.first_call + self.calls.len();
            self.calls.push(Call {
                ordinal,
                target: CallTarget::Concrete(target),
                result_fields,
                option_payload: None,
            });
            return Ok((
                ir::Expr::new(
                    result.carrier(),
                    ExprKind::Call {
                        callee: Callee::Function(id),
                        args: values,
                    },
                ),
                Some(result),
            ));
        }
        let mut reads = Vec::new();
        let mut writes = Vec::new();
        for effect in &declaration.effects {
            let (name, slots) = match effect {
                syntax::Effect::Read(name) => (name, &mut reads),
                syntax::Effect::Write(name) => (name, &mut writes),
                _ => return Err(OUTSIDE.into()),
            };
            let slot = declaration
                .params
                .iter()
                .position(|param| param.name == *name)
                .ok_or(OUTSIDE)?;
            if slots.contains(&slot) {
                return Err(OUTSIDE.into());
            }
            slots.push(slot);
        }
        let mut scoped = Projector {
            locals: parameters.iter().map(|ty| ty.carrier()).collect(),
            result,
            result_record: shape,
            views: BTreeMap::new(),
            binders,
            has_plain: true,
            equalities: &[],
            mutable: Vec::new(),
            in_loop: false,
            records: &[],
            interface_functions: &[],
            models: self.models,
            concrete: self.concrete,
            calls: Vec::new(),
            first_call: 0,
            writes,
            postcondition: false,
        };
        self.push_call(ordinal, declaration, parameters, reads, values, &mut scoped)
    }

    fn push_call(
        &mut self,
        ordinal: usize,
        declaration: &syntax::Function,
        parameters: Vec<ProjectionType>,
        reads: Vec<usize>,
        values: Vec<ir::Expr>,
        scoped: &mut Projector<'_>,
    ) -> Check<Value> {
        let proof = scoped.contract(declaration, &parameters)?;
        let result = scoped.result;
        let id = self.first_call + self.calls.len();
        let result_fields = if matches!(result, ProjectionType::RecordResult(_)) {
            Some(
                scoped
                    .result_record
                    .as_ref()
                    .ok_or(OUTSIDE)?
                    .ranges()?
                    .into_iter()
                    .map(|field| field.map(|field| field.ty).ok_or(OUTSIDE.into()))
                    .collect::<Check<_>>()?,
            )
        } else {
            None
        };
        let option_payload = if matches!(result, ProjectionType::RecordOption(_)) {
            Some(
                scoped
                    .result_record
                    .as_ref()
                    .ok_or(OUTSIDE)?
                    .ranges()?
                    .into_iter()
                    .map(|field| field.map(|entry| entry.range).ok_or(OUTSIDE.into()))
                    .collect::<Check<_>>()?,
            )
        } else {
            None
        };
        self.calls.push(Call {
            ordinal,
            result_fields,
            option_payload,
            target: CallTarget::Projected(ir::Function {
                name: declaration.name.clone(),
                representation_scope: None,
                provider_specialization: None,
                parameters: parameters.len(),
                locals: std::mem::take(&mut scoped.locals),
                mutable_locals: Vec::new(),
                host_io: false,
                reads,
                has_proof: true,
                proof,
                calls: Vec::new(),
                result: result.carrier(),
                borrowed_result: None,
                body: ir::Block {
                    statements: Vec::new(),
                    tail: None,
                },
            }),
        });
        let expression = ir::Expr::new(
            result.carrier(),
            ExprKind::Call {
                callee: Callee::Function(id),
                args: values,
            },
        );
        Ok((expression, Some(result)))
    }
}

// Use only unconditional current quantified consequences. Unsupported
// old-state or non-prefix conjuncts remain part of the independently
// checked callee claim but add no assumptions here.
fn prefix_conclusions(predicate: &syntax::Expr) -> Option<syntax::Expr> {
    match predicate {
        syntax::Expr::Binary(syntax::Op::And, left, right, _) => {
            match (prefix_conclusions(left), prefix_conclusions(right)) {
                (Some(left), Some(right)) => Some(syntax::Expr::Binary(
                    syntax::Op::And,
                    Box::new(left),
                    Box::new(right),
                    None,
                )),
                (Some(available), None) | (None, Some(available)) => Some(available),
                _ => None,
            }
        }
        syntax::Expr::Call { path, .. } if path.as_slice() == ["forall"] => Some(predicate.clone()),
        _ => None,
    }
}

pub(crate) fn reject_cycles(edges: &BTreeMap<usize, BTreeSet<usize>>) -> Check<()> {
    let mut incoming: BTreeMap<_, usize> = edges.keys().map(|&id| (id, 0)).collect();
    for targets in edges.values() {
        for target in targets {
            *incoming.get_mut(target).ok_or(OUTSIDE)? += 1;
        }
    }
    let mut ready: Vec<_> = incoming
        .iter()
        .filter_map(|(&id, &count)| (count == 0).then_some(id))
        .collect();
    let mut remaining = edges.len();
    while let Some(id) = ready.pop() {
        remaining -= 1;
        for callee in &edges[&id] {
            let count = incoming.get_mut(callee).ok_or(OUTSIDE)?;
            *count -= 1;
            if *count == 0 {
                ready.push(*callee);
            }
        }
    }
    if remaining != 0 {
        return Err("portable bounded calls cannot form a recursive cycle".into());
    }
    Ok(())
}
