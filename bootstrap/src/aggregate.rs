// Copyright Bret Taylor

//! Layouts of executable value types.

use std::{
    cell::RefCell,
    collections::{BTreeMap, BTreeSet},
};

use super::{Binding, BindingScopes, Check, builtin, integer_type, provider_import_scope};
use crate::{
    constants,
    ir::{ChannelEnd, Element, MAX_AGGREGATE_WORDS, OwnedAggregate, OwnedFields, Ty},
    syntax::{AssociatedType, Enumeration, OpaqueType, Record, Source, TaggedEnum, Type},
};

#[path = "native_type_identity.rs"]
mod native_type_identity;
#[path = "type_resolution.rs"]
mod resolution;
pub(crate) use native_type_identity::portable_legacy_type_identity;

pub(super) type TypeAliases<'a> = BTreeMap<&'a str, usize>;
pub(super) type TypeParameters<'a> = BTreeMap<&'a str, Ty>;
pub(super) const ALLOCATION_ERROR_VARIANTS: &[&str] = &["SizeOverflow", "OutOfMemory"];

#[derive(Clone, Copy)]
enum Declaration<'a> {
    Record(&'a Record),
    Tagged(&'a TaggedEnum),
    ContractEnum(&'a Enumeration),
    Opaque(&'a OpaqueType),
}

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Anonymous {
    Option(Ty),
    Result(Ty, Ty),
    Channel(Element),
    Send(Element),
    Receive(Element),
    CloseReceiver(Element),
}

#[derive(Clone, Copy)]
pub(super) struct Field {
    pub(super) ty: Ty,
    pub(super) offset: usize,
}

#[derive(Clone)]
pub(super) struct Tag<'a> {
    pub(super) name: &'a str,
    pub(super) index: u64,
    pub(super) fields: Vec<Field>,
}

enum Shape<'a> {
    Record(BTreeMap<&'a str, Field>),
    Tagged(Vec<Tag<'a>>),
}

struct Layout<'a> {
    name: &'a str,
    words: u8,
    shape: Shape<'a>,
}

fn push_intrinsic_enum<'a>(
    layouts: &mut Vec<Option<Layout<'a>>>,
    name: &'a str,
    variants: &[&'a str],
) -> usize {
    let id = layouts.len();
    layouts.push(Some(Layout {
        name,
        words: 1,
        shape: Shape::Tagged(
            variants
                .iter()
                .enumerate()
                .map(|(index, name)| Tag {
                    name,
                    index: index as u64,
                    fields: Vec::new(),
                })
                .collect(),
        ),
    }));
    id
}

pub(super) struct Types<'a> {
    names: BTreeMap<&'a str, usize>,
    scoped_names: BTreeMap<(usize, &'a str), usize>,
    declaration_imports: BTreeMap<Option<usize>, TypeAliases<'a>>,
    scopes: BTreeMap<usize, usize>,
    opaque_types: BTreeMap<usize, usize>,
    resource_types: BTreeSet<usize>,
    private_records: BTreeSet<usize>,
    frame_errors: BTreeSet<usize>,
    scope: Option<usize>,
    interface: bool,
    declaration_only: bool,
    formal_types: BTreeMap<usize, &'a str>,
    contract_constants: BTreeMap<usize, constants::Values<'a>>,
    constants: BTreeMap<Option<usize>, constants::Values<'a>>,
    declarations: Vec<Declaration<'a>>,
    layouts: Vec<Option<Layout<'a>>>,
    visiting: BTreeSet<usize>,
    visiting_templates: BTreeSet<usize>,
    ownership: RefCell<BTreeMap<usize, (bool, bool)>>,
    anonymous_index: BTreeMap<Anonymous, usize>,
    anonymous_by_id: BTreeMap<usize, Anonymous>,
    arithmetic_error: Option<usize>,
    allocation_error: Option<usize>,
    pub(super) task_results: BTreeMap<usize, Ty>,
    pub(super) cancellation_token: Option<Ty>,
    pub(super) mutex_states: BTreeMap<usize, Ty>,
    mutex_by_state: BTreeMap<Ty, usize>,
    pub(super) mutex_error: Option<Ty>,
    pub(super) mutex_update: Option<Ty>,
    pub(super) checked_integers: BTreeMap<usize, Ty>,
    specializations: Vec<(usize, Vec<Ty>, usize)>,
    specialization_index: BTreeMap<(usize, Vec<Ty>), usize>,
    specialization_by_id: BTreeMap<usize, usize>,
}

impl<'a> Types<'a> {
    pub(super) fn new(
        source: &'a Source,
        bindings: &[Binding<'a>],
        binding_scopes: &BindingScopes<'a>,
    ) -> Check<Self> {
        Self::collect(source, bindings, binding_scopes, false)
    }

    pub(super) fn declaration_only(&self) -> bool {
        self.declaration_only
    }

    pub(super) fn for_contract_declarations(source: &'a Source) -> Check<Self> {
        Self::collect(source, &[], &BindingScopes::new(), true)
    }

    fn collect(
        source: &'a Source,
        bindings: &[Binding<'a>],
        binding_scopes: &BindingScopes<'a>,
        declaration_only: bool,
    ) -> Check<Self> {
        let mut types = Self {
            names: BTreeMap::new(),
            scoped_names: BTreeMap::new(),
            declaration_imports: BTreeMap::new(),
            scopes: BTreeMap::new(),
            opaque_types: BTreeMap::new(),
            resource_types: BTreeSet::new(),
            private_records: BTreeSet::new(),
            frame_errors: BTreeSet::new(),
            scope: None,
            interface: false,
            declaration_only,
            formal_types: BTreeMap::new(),
            contract_constants: BTreeMap::new(),
            constants: BTreeMap::new(),
            declarations: Vec::new(),
            layouts: Vec::new(),
            visiting: BTreeSet::new(),
            visiting_templates: BTreeSet::new(),
            ownership: RefCell::new(BTreeMap::new()),
            anonymous_index: BTreeMap::new(),
            anonymous_by_id: BTreeMap::new(),
            arithmetic_error: None,
            allocation_error: None,
            task_results: BTreeMap::new(),
            cancellation_token: None,
            mutex_states: BTreeMap::new(),
            mutex_by_state: BTreeMap::new(),
            mutex_error: None,
            mutex_update: None,
            checked_integers: BTreeMap::new(),
            specializations: Vec::new(),
            specialization_index: BTreeMap::new(),
            specialization_by_id: BTreeMap::new(),
        };
        types.add_constants(None, &source.constants, &source.functions)?;
        let records = source
            .records
            .iter()
            .map(|record| (&record.name, Declaration::Record(record)));
        let enums = source
            .tagged_enums
            .iter()
            .map(|enumeration| (&enumeration.name, Declaration::Tagged(enumeration)));
        for (name, declaration) in records.chain(enums) {
            if builtin(name)
                || matches!(
                    name.as_str(),
                    "Bool" | "Natural" | "Slice" | "Result" | "Option" | "ByteRegion"
                )
                || types.names.insert(name, types.declarations.len()).is_some()
            {
                return Err(format!("duplicate or reserved type {name}").into());
            }
            types.declarations.push(declaration);
            types.layouts.push(None);
        }
        if declaration_only {
            for (scope, contract) in source.contracts.iter().enumerate() {
                for ty in &contract.opaque_types {
                    if types.names.contains_key(ty.name.as_str()) {
                        return Err(format!("duplicate type {}.{}", contract.name, ty.name).into());
                    }
                    let id = types.scoped(scope, &ty.name, Declaration::Opaque(ty))?;
                    types.opaque_types.insert(id, scope);
                    if ty.resource {
                        types.resource_types.insert(id);
                    }
                }
            }
        }
        for (scope, binding) in bindings.iter().enumerate() {
            let public_constants = constants::evaluate(binding.contract_constants)?;
            for name in public_constants.keys() {
                if builtin(name)
                    || binding
                        .contract
                        .functions
                        .iter()
                        .any(|function| function.name == *name)
                {
                    return Err(format!("duplicate or reserved contract constant {name}").into());
                }
            }
            types.contract_constants.insert(scope, public_constants);
            for record in binding.contract_records {
                types.scoped(scope, &record.name, Declaration::Record(record))?;
            }
            for enumeration in binding.contract_enums {
                types.scoped(scope, &enumeration.name, Declaration::Tagged(enumeration))?;
            }
            for record in &binding.provider.private_records {
                let id = types.scoped(scope, &record.name, Declaration::Record(record))?;
                types.private_records.insert(id);
            }
            types.add_constants(
                Some(scope),
                &binding.provider.constants,
                &binding.provider.functions,
            )?;
            let mut declared = BTreeMap::new();
            for ty in &binding.contract.opaque_types {
                if declared.insert(ty.name.as_str(), ty.resource).is_some() {
                    return Err(format!(
                        "duplicate opaque type {}.{}",
                        binding.contract.name, ty.name
                    )
                    .into());
                }
            }
            let mut represented = BTreeSet::new();
            for record in &binding.provider.representations {
                if !record.type_parameters.is_empty() {
                    return Err(format!(
                        "opaque representation {} must have a concrete layout",
                        record.name
                    )
                    .into());
                }
                let resource = declared.get(record.name.as_str()).copied();
                if resource.is_none() || !represented.insert(record.name.as_str()) {
                    return Err(format!(
                        "unexpected or duplicate representation {}.{}",
                        binding.provider.name, record.name
                    )
                    .into());
                }
                let id = types.scoped(scope, &record.name, Declaration::Record(record))?;
                types.opaque_types.insert(id, scope);
                if resource == Some(true) {
                    types.resource_types.insert(id);
                }
            }
            if let Some(name) = declared.keys().find(|name| !represented.contains(*name)) {
                return Err(format!(
                    "{} lacks a representation for {name}",
                    binding.provider.name
                )
                .into());
            }
            for enumeration in &binding.contract.enums {
                let id = types.scoped(
                    scope,
                    &enumeration.name,
                    Declaration::ContractEnum(enumeration),
                )?;
                if binding.frame_threshold.is_some() && enumeration.name == "ParseError" {
                    types.frame_errors.insert(id);
                }
            }
        }
        for (index, binding) in bindings.iter().enumerate() {
            if let Some(aliases) = binding_scopes.get(&provider_import_scope(binding)) {
                types
                    .declaration_imports
                    .insert(Some(index), aliases.clone());
            }
        }
        if let Some(aliases) = binding_scopes.get(&None) {
            types.declaration_imports.insert(None, aliases.clone());
        }
        types.resolve_declarations()?;
        Ok(types)
    }

    fn resolve_declarations(&mut self) -> Check<()> {
        // A chain of named declarations is a graph traversal, not source
        // nesting. Resolve its dependencies before entering record layout so
        // that it does not consume a native frame per declared record.
        let mut completed = BTreeSet::new();
        let mut active = BTreeSet::new();
        for root in 0..self.declarations.len() {
            let mut pending = vec![(root, false)];
            while let Some((id, ready)) = pending.pop() {
                if completed.contains(&id) {
                    continue;
                }
                let declaration = self.declarations[id];
                let (name, parameters, fields): (_, &[String], Vec<&Type>) = match declaration {
                    Declaration::Record(record) => (
                        record.name.as_str(),
                        &record.type_parameters,
                        record.fields.iter().map(|field| &field.ty).collect(),
                    ),
                    Declaration::Tagged(enumeration) => (
                        enumeration.name.as_str(),
                        &[],
                        enumeration
                            .variants
                            .iter()
                            .flat_map(|variant| &variant.payload)
                            .collect(),
                    ),
                    Declaration::ContractEnum(enumeration) => {
                        (enumeration.name.as_str(), &[], Vec::new())
                    }
                    Declaration::Opaque(_) => {
                        completed.insert(id);
                        continue;
                    }
                };
                if ready {
                    active.remove(&id);
                    if parameters.is_empty() {
                        self.resolve(id)?;
                    }
                    completed.insert(id);
                    continue;
                }
                if !active.insert(id) {
                    // Uninstantiated generic declarations have no concrete
                    // layout to resolve. Their recursive representation is
                    // checked if and when a concrete instance is requested.
                    if !parameters.is_empty() {
                        continue;
                    }
                    return Err(format!("recursive executable layout for {name}").into());
                }
                pending.push((id, true));
                let scope = self.scopes.get(&id).copied();
                let mut types = fields;
                while let Some(ty) = types.pop() {
                    match ty {
                        Type::Named(name) if !parameters.contains(name) => {
                            let dependency = match scope {
                                Some(scope) => self.scoped_names.get(&(scope, name.as_str())),
                                None => self.names.get(name.as_str()),
                            };
                            if let Some(&dependency) = dependency {
                                pending.push((dependency, false));
                            }
                        }
                        Type::Associated(reference)
                            if parameters.is_empty()
                                && matches!(declaration, Declaration::Record(_))
                                && !self.is_interface_declaration(id) =>
                        {
                            if let Some(aliases) = self.declaration_imports.get(&scope) {
                                let dependency =
                                    self.associated_id(&reference.alias, &reference.name, aliases)?;
                                pending.push((dependency, false));
                            }
                        }
                        Type::Application(base, arguments) => {
                            types.push(base);
                            types.extend(arguments);
                        }
                        Type::Slice(value)
                        | Type::Ref(value)
                        | Type::MutableRef(value)
                        | Type::Array(value, _)
                        | Type::NamedArray(value, _)
                        | Type::Option(value) => types.push(value),
                        Type::Result(success, failure) => {
                            types.push(success);
                            types.push(failure);
                        }
                        _ => {}
                    }
                }
            }
        }
        Ok(())
    }

    fn add_constants(
        &mut self,
        scope: Option<usize>,
        declarations: &'a [crate::syntax::Constant],
        functions: &[crate::syntax::Function],
    ) -> Check<()> {
        let values = constants::evaluate(declarations)?;
        for name in values.keys() {
            if builtin(name) || functions.iter().any(|function| function.name == *name) {
                return Err(format!("duplicate or reserved constant {name}").into());
            }
        }
        self.constants.insert(scope, values);
        Ok(())
    }

    pub(super) fn constant(&self, name: &str) -> Option<constants::Value> {
        let public = self
            .scope
            .and_then(|scope| self.contract_constants.get(&scope)?.get(name))
            .copied();
        if self.interface {
            return public.or_else(|| {
                self.declaration_only.then_some(())?;
                self.constants.get(&None)?.get(name).copied()
            });
        }
        self.constants
            .get(&self.scope)
            .and_then(|values| values.get(name))
            .copied()
            .or(public)
    }

    pub(super) fn constant_length(&self, name: &str) -> Check<usize> {
        let value = self
            .constant(name)
            .ok_or_else(|| format!("unknown length constant {name}"))?;
        if !matches!(value.ty, Ty::Unsigned(_)) {
            return Err(format!("length constant {name} must be an unsigned integer").into());
        }
        usize::try_from(value.bits)
            .map_err(|_| format!("length constant {name} exceeds the target address range").into())
    }

    fn scoped(
        &mut self,
        scope: usize,
        name: &'a str,
        declaration: Declaration<'a>,
    ) -> Check<usize> {
        let id = self.declarations.len();
        if builtin(name)
            || matches!(
                name,
                "Bool" | "Natural" | "Slice" | "Result" | "Option" | "ByteRegion"
            )
            || self.scoped_names.insert((scope, name), id).is_some()
        {
            return Err(format!("duplicate or reserved associated type {name}").into());
        }
        self.scopes.insert(id, scope);
        self.declarations.push(declaration);
        self.layouts.push(None);
        Ok(id)
    }

    pub(super) fn set_scope(&mut self, scope: Option<usize>) -> Option<usize> {
        std::mem::replace(&mut self.scope, scope)
    }

    pub(super) fn set_interface(&mut self, interface: bool) -> bool {
        std::mem::replace(&mut self.interface, interface)
    }

    pub(super) fn declare_formal_type(&mut self, name: &'a str) -> Ty {
        // Reserve an identity for the binder without assigning a layout.
        let id = self.layouts.len();
        self.formal_types.insert(id, name);
        self.layouts.push(None);
        Ty::Aggregate { id, words: 0 }
    }

    pub(super) fn admits_integer_proof_term(&self, ty: Ty) -> bool {
        ty.integer_bits().is_some()
            || matches!(ty, Ty::Aggregate { id, words: 0 } if self.formal_types.contains_key(&id))
    }

    pub(super) fn is_opaque_owner(&self, ty: Ty, scope: Option<usize>) -> bool {
        matches!(ty, Ty::Aggregate { id, .. }
            if self.opaque_types.get(&id).copied() == scope
                && scope.is_some()
                && !self.resource_types.contains(&id))
    }

    pub(super) fn is_opaque_resource(&self, ty: Ty) -> bool {
        matches!(ty, Ty::Aggregate { id, .. }
            if self.opaque_types.contains_key(&id) && self.resource_types.contains(&id))
    }

    pub(super) fn take_opaque_types(&mut self) -> BTreeMap<usize, usize> {
        std::mem::take(&mut self.opaque_types)
    }

    pub(super) fn take_resource_types(&mut self) -> BTreeSet<usize> {
        std::mem::take(&mut self.resource_types)
    }

    pub(super) fn can_consume(&self, ty: Ty) -> bool {
        matches!(ty, Ty::Aggregate { id, .. } if self.resource_types.contains(&id)
            && self.opaque_types.get(&id).copied() == self.scope && !self.interface
            && !self.resource_has_owned_fields(ty))
    }

    pub(super) fn owned(&self, ty: Ty) -> bool {
        self.owns(ty, false)
    }

    pub(super) fn strict_owner(&self, ty: Ty) -> bool {
        self.owns(ty, true)
    }

    pub(super) fn resource_has_storage(&self, ty: Ty) -> bool {
        self.is_opaque_resource(ty)
            && self.layout(ty).is_some_and(|layout| matches!(&layout.shape,
                Shape::Record(fields) if fields.values().any(|field| matches!(field.ty, Ty::Storage { .. }))))
    }

    fn resource_has_owned_fields(&self, ty: Ty) -> bool {
        self.is_opaque_resource(ty)
            && self.layout(ty).is_some_and(|layout| {
                matches!(&layout.shape,
                Shape::Record(fields) if fields.values().any(|field| self.owned(field.ty)))
            })
    }

    pub(super) fn owns_fields(&self, ty: Ty) -> bool {
        matches!(ty, Ty::Aggregate { id, .. } if !self.opaque_types.contains_key(&id))
            && self.owned(ty)
    }

    fn owns(&self, ty: Ty, strict: bool) -> bool {
        let mut pending = vec![(ty, false)];
        while let Some((current, ready)) = pending.pop() {
            if self.ownership_class(current).is_some() {
                continue;
            }
            let Ty::Aggregate { id, .. } = current else {
                unreachable!()
            };
            let layout = self.layout(current).unwrap();
            let fields: Vec<_> = match &layout.shape {
                Shape::Record(fields) => fields.values().map(|field| field.ty).collect(),
                Shape::Tagged(tags) => tags
                    .iter()
                    .flat_map(|tag| &tag.fields)
                    .map(|field| field.ty)
                    .collect(),
            };
            if ready {
                let class = fields.into_iter().fold((false, false), |class, field| {
                    let field = self
                        .ownership_class(field)
                        .expect("layout children were processed");
                    (class.0 || field.0, class.1 || field.1)
                });
                self.ownership.borrow_mut().insert(id, class);
            } else {
                pending.push((current, true));
                pending.extend(fields.into_iter().map(|field| (field, false)));
            }
        }
        let class = self.ownership_class(ty).unwrap();
        if strict { class.1 } else { class.0 }
    }

    fn ownership_class(&self, ty: Ty) -> Option<(bool, bool)> {
        match ty {
            Ty::ByteRegion | Ty::Storage { .. } | Ty::ChannelEndpoint { .. } => Some((true, true)),
            Ty::Aggregate { id, .. } if self.opaque_types.contains_key(&id) => {
                Some((true, self.resource_types.contains(&id)))
            }
            Ty::Aggregate { id, .. } if self.layout(ty).is_some() => {
                self.ownership.borrow().get(&id).copied()
            }
            _ => Some((false, false)),
        }
    }

    pub(super) fn scalar_value_aggregates(&self) -> BTreeSet<usize> {
        let mut scalar = BTreeSet::new();
        loop {
            let before = scalar.len();
            for (id, layout) in self.layouts.iter().enumerate() {
                let Some(layout) = layout else { continue };
                if self.opaque_types.contains_key(&id) || self.resource_types.contains(&id) {
                    continue;
                }
                let scalar_field = |field: &Field| match field.ty {
                    Ty::Bool | Ty::Unsigned(_) | Ty::Signed(_) => true,
                    Ty::Aggregate { id, .. } => scalar.contains(&id),
                    _ => false,
                };
                let is_scalar = match &layout.shape {
                    Shape::Record(fields) => fields.values().all(scalar_field),
                    Shape::Tagged(tags) => tags.iter().all(|tag| tag.fields.is_empty()),
                };
                if is_scalar {
                    scalar.insert(id);
                }
            }
            if scalar.len() == before {
                return scalar;
            }
        }
    }

    pub(super) fn payload_free_enums(&self) -> BTreeMap<usize, usize> {
        self.layouts
            .iter()
            .enumerate()
            .filter_map(|(id, layout)| {
                let layout = layout.as_ref()?;
                let Shape::Tagged(variants) = &layout.shape else {
                    return None;
                };
                (layout.words == 1
                    && !variants.is_empty()
                    && !self.opaque_types.contains_key(&id)
                    && !self.resource_types.contains(&id)
                    && variants.iter().enumerate().all(|(ordinal, variant)| {
                        variant.fields.is_empty() && variant.index == ordinal as u64
                    }))
                .then_some((id, variants.len()))
            })
            .collect()
    }

    pub(super) fn flat_scalar_records(
        &self,
        enum_variants: &BTreeMap<usize, usize>,
    ) -> BTreeMap<usize, Vec<Ty>> {
        self.layouts
            .iter()
            .enumerate()
            .filter_map(|(id, _)| Some((id, self.scalar_record_fields(id, enum_variants, 0)?)))
            .collect()
    }

    fn scalar_record_fields(
        &self,
        id: usize,
        enum_variants: &BTreeMap<usize, usize>,
        depth: usize,
    ) -> Option<Vec<Ty>> {
        if depth == 32 || self.opaque_types.contains_key(&id) || self.resource_types.contains(&id) {
            return None;
        }
        let layout = self.layouts.get(id)?.as_ref()?;
        let Shape::Record(fields) = &layout.shape else {
            return None;
        };
        if fields.is_empty() {
            return None;
        }
        let mut ordered = vec![None; usize::from(layout.words)];
        for field in fields.values() {
            let cells = match field.ty {
                ty @ (Ty::Bool | Ty::Unsigned(_) | Ty::Signed(_)) => vec![ty],
                ty @ Ty::Aggregate { id, words: 1 } if enum_variants.contains_key(&id) => vec![ty],
                Ty::Aggregate { id, .. } => {
                    self.scalar_record_fields(id, enum_variants, depth + 1)?
                }
                _ => return None,
            };
            if cells.len() != field.ty.words() {
                return None;
            }
            for (relative, ty) in cells.into_iter().enumerate() {
                if ordered
                    .get_mut(field.offset + relative)?
                    .replace(ty)
                    .is_some()
                {
                    return None;
                }
            }
        }
        ordered.into_iter().collect()
    }

    fn uniform_scalar_payload(&self, id: usize) -> Option<Ty> {
        let layout = self.layouts.get(id)?.as_ref()?;
        if layout.words != 2
            || self.opaque_types.contains_key(&id)
            || self.resource_types.contains(&id)
        {
            return None;
        }
        let Shape::Tagged(tags) = &layout.shape else {
            return None;
        };
        let mut payload = None;
        for (ordinal, tag) in tags.iter().enumerate() {
            if tag.index != ordinal as u64 {
                return None;
            }
            match tag.fields.as_slice() {
                [] => {}
                [Field { ty, offset: 1 }]
                    if matches!(ty, Ty::Bool | Ty::Unsigned(_) | Ty::Signed(_))
                        && payload.is_none_or(|earlier| earlier == *ty) =>
                {
                    payload = Some(*ty);
                }
                _ => return None,
            }
        }
        payload
    }

    pub(super) fn flat_scalar_variants(
        &self,
        records: &BTreeMap<usize, Vec<Ty>>,
        payload_free_enums: &BTreeMap<usize, usize>,
    ) -> BTreeMap<usize, Vec<Vec<(usize, Ty)>>> {
        self.layouts
            .iter()
            .enumerate()
            .filter_map(|(id, layout)| {
                let layout = layout.as_ref()?;
                let Shape::Tagged(tags) = &layout.shape else {
                    return None;
                };
                if self.opaque_types.contains_key(&id) || self.resource_types.contains(&id) {
                    return None;
                }
                let variants = tags
                    .iter()
                    .enumerate()
                    .map(|(ordinal, tag)| {
                        if tag.index != ordinal as u64 {
                            return None;
                        }
                        let mut cells = Vec::new();
                        for field in &tag.fields {
                            if matches!(field.ty, Ty::Bool | Ty::Unsigned(_) | Ty::Signed(_)) {
                                cells.push((field.offset, field.ty));
                            } else if let Ty::Aggregate { id, .. } = field.ty {
                                if payload_free_enums.contains_key(&id) {
                                    cells.push((field.offset, field.ty));
                                } else if let Some(payload) = self.uniform_scalar_payload(id) {
                                    cells.push((field.offset, field.ty));
                                    cells.push((field.offset + 1, payload));
                                } else {
                                    for (relative, &ty) in records.get(&id)?.iter().enumerate() {
                                        cells.push((field.offset + relative, ty));
                                    }
                                }
                            } else {
                                return None;
                            }
                        }
                        Some(cells)
                    })
                    .collect::<Option<Vec<_>>>()?;
                Some((id, variants))
            })
            .collect()
    }

    pub(super) fn direct_record_fields(
        &self,
        tagged: &BTreeMap<usize, Vec<Vec<(usize, Ty)>>>,
    ) -> BTreeMap<usize, Vec<(usize, Ty)>> {
        self.layouts
            .iter()
            .enumerate()
            .filter_map(|(id, layout)| {
                let layout = layout.as_ref()?;
                let resource =
                    self.resource_types.contains(&id) && self.opaque_types.contains_key(&id);
                let ty = Ty::Aggregate {
                    id,
                    words: layout.words,
                };
                let Shape::Record(fields) = &layout.shape else {
                    return None;
                };
                if fields.is_empty() {
                    return None;
                }
                let fixed = self.opaque_types.contains_key(&id)
                    && fields
                        .values()
                        .filter(|field| matches!(field.ty, Ty::Array { .. }))
                        .count()
                        == 1;
                if !resource
                    && !fixed
                    && (self.opaque_types.contains_key(&id) || self.owns_fields(ty))
                {
                    return None;
                }
                let mut ordered = fields
                    .values()
                    .map(|field| (field.offset, field.ty))
                    .collect::<Vec<_>>();
                if !resource && !fixed
                && !ordered.iter().any(|&(_, ty)| {
                    matches!(ty, Ty::Aggregate { id, words: 2 } if tagged.contains_key(&id))
                })
            {
                return None;
            }
                ordered.sort_unstable_by_key(|&(offset, _)| offset);
                let mut end = 0;
                for &(offset, ty) in &ordered {
                    if offset != end
                        || !(matches!(ty, Ty::Bool | Ty::Unsigned(_) | Ty::Signed(_))
                            || matches!(ty, Ty::Aggregate { id, .. } if tagged.contains_key(&id))
                            || fixed
                                && matches!(
                                    ty,
                                    Ty::Array {
                                        element: Element::Unsigned(8 | 16 | 32 | 64),
                                        ..
                                    }
                                ))
                    {
                        return None;
                    }
                    end += ty.record_field_words()?;
                }
                (end == usize::from(layout.words)).then_some((id, ordered))
            })
            .collect()
    }

    pub(super) fn owned_aggregates(&self) -> BTreeMap<usize, OwnedAggregate> {
        self.layouts
            .iter()
            .enumerate()
            .filter_map(|(id, layout)| {
                let layout = layout.as_ref()?;
                let words = layout.words;
                let ty = Ty::Aggregate { id, words };
                if !self.owns_fields(ty) && !self.resource_has_owned_fields(ty) {
                    return None;
                }
                let project = |field: &Field| (field.offset, field.ty);
                let fields = match &layout.shape {
                    Shape::Record(fields) => {
                        OwnedFields::Record(fields.values().map(project).collect())
                    }
                    Shape::Tagged(tags) => OwnedFields::Tagged(
                        tags.iter()
                            .map(|tag| tag.fields.iter().map(project).collect())
                            .collect(),
                    ),
                };
                Some((id, OwnedAggregate { words, fields }))
            })
            .collect()
    }

    fn type_id(&self, name: &str) -> Option<usize> {
        match self.scope {
            Some(scope) => self
                .scoped_names
                .get(&(scope, name))
                .or_else(|| {
                    self.declaration_only
                        .then(|| self.names.get(name))
                        .flatten()
                })
                .copied()
                .filter(|id| !self.interface || !self.private_records.contains(id)),
            None => self.names.get(name).copied(),
        }
    }

    fn is_interface_declaration(&self, id: usize) -> bool {
        self.scopes.contains_key(&id)
            && !self.opaque_types.contains_key(&id)
            && !self.private_records.contains(&id)
    }

    fn resolve(&mut self, id: usize) -> Check<Ty> {
        if let Some(layout) = &self.layouts[id] {
            return Ok(Ty::Aggregate {
                id,
                words: layout.words,
            });
        }
        let declaration = self.declarations[id];
        if let Declaration::Record(record) = declaration
            && !record.type_parameters.is_empty()
        {
            return Err(format!("record {} requires type arguments", record.name).into());
        }
        let name = match declaration {
            Declaration::Record(record) => record.name.as_str(),
            Declaration::Tagged(enumeration) => enumeration.name.as_str(),
            Declaration::ContractEnum(enumeration) => enumeration.name.as_str(),
            Declaration::Opaque(_) => {
                // A provider-free nominal type has identity and ownership but
                // no concrete layout. Zero words encodes the unlaid type only
                // within declaration elaboration.
                return Ok(Ty::Aggregate { id, words: 0 });
            }
        };
        if !self.visiting.insert(id) {
            return Err(format!("recursive executable layout for {name}").into());
        }

        let scope = self.scopes.get(&id).copied();
        let previous_scope = self.set_scope(scope);
        let previous_interface = self.set_interface(self.is_interface_declaration(id));
        let layout = match declaration {
            Declaration::Record(record) => self.record_layout(
                record,
                &TypeParameters::new(),
                self.opaque_types.contains_key(&id),
                self.resource_types.contains(&id),
            )?,
            Declaration::Tagged(enumeration) => {
                if enumeration.variants.is_empty() {
                    return Err(format!("enum {name} requires at least one variant").into());
                }
                let mut names = BTreeSet::new();
                let mut tags = Vec::new();
                let mut max_words = 1;
                for (index, variant) in enumeration.variants.iter().enumerate() {
                    if !names.insert(variant.name.as_str()) {
                        return Err(
                            format!("duplicate enum variant {name}.{}", variant.name).into()
                        );
                    }
                    let mut offset = 1;
                    let mut fields = Vec::new();
                    for ty in &variant.payload {
                        let ty = self.ty(ty, &TypeAliases::new())?;
                        fields.push(self.field(ty, &mut offset, false)?);
                    }
                    max_words = max_words.max(offset);
                    tags.push(Tag {
                        name: &variant.name,
                        index: index as u64,
                        fields,
                    });
                }
                Layout {
                    name,
                    words: Self::words(name, max_words)?,
                    shape: Shape::Tagged(tags),
                }
            }
            Declaration::ContractEnum(enumeration) => {
                let mut names = BTreeSet::new();
                let mut tags = Vec::new();
                for (index, name) in enumeration.variants.iter().enumerate() {
                    if !names.insert(name) {
                        return Err(
                            format!("duplicate enum variant {}.{name}", enumeration.name).into(),
                        );
                    }
                    tags.push(Tag {
                        name,
                        index: index as u64,
                        fields: Vec::new(),
                    });
                }
                if tags.is_empty() {
                    return Err(format!("enum {name} requires a variant").into());
                }
                Layout {
                    name,
                    words: 1,
                    shape: Shape::Tagged(tags),
                }
            }
            Declaration::Opaque(_) => unreachable!("opaque declarations have no layouts"),
        };
        let ty = Ty::Aggregate {
            id,
            words: layout.words,
        };
        self.layouts[id] = Some(layout);
        self.visiting.remove(&id);
        self.set_scope(previous_scope);
        self.set_interface(previous_interface);
        Ok(ty)
    }

    fn record_layout(
        &mut self,
        record: &'a Record,
        parameters: &TypeParameters<'_>,
        opaque: bool,
        resource: bool,
    ) -> Check<Layout<'a>> {
        let name = record.name.as_str();
        if record.fields.is_empty() {
            return Err(format!("record {name} requires at least one field").into());
        }
        let mut offset = 0;
        let mut fields = BTreeMap::new();
        let aliases = if self.interface {
            TypeAliases::new()
        } else {
            self.declaration_imports
                .get(&self.scope)
                .cloned()
                .unwrap_or_default()
        };
        for field in &record.fields {
            let ty = self.ty_with_parameters(&field.ty, &aliases, parameters)?;
            if opaque && self.owned(ty) {
                let imported_resource = matches!(field.ty, Type::Associated(_))
                    && self.is_opaque_resource(ty)
                    && matches!(ty, Ty::Aggregate { id, .. }
                        if self.opaque_types.get(&id).copied() != self.scope);
                if !resource || !(matches!(ty, Ty::Storage { .. }) || imported_resource) {
                    return Err(
                        "owned representation fields require direct storage or a bound opaque resource".into(),
                    );
                }
            }
            let entry = self.field(ty, &mut offset, true)?;
            if fields.insert(field.name.as_str(), entry).is_some() {
                return Err(format!("duplicate record field {name}.{}", field.name).into());
            }
        }
        Ok(Layout {
            name,
            words: Self::words(name, offset)?,
            shape: Shape::Record(fields),
        })
    }

    fn field(&self, ty: Ty, offset: &mut usize, record: bool) -> Check<Field> {
        if let Ty::Aggregate { id, words: 0 } = ty {
            let message = if self.formal_types.contains_key(&id) {
                "a formal type has no inline layout during declaration checking"
            } else {
                "an opaque declaration has no inline layout"
            };
            return Err(message.into());
        }
        if matches!(ty, Ty::Array { .. }) && !record {
            return Err("aggregate fields must have a by-value layout".into());
        }
        let words = ty
            .record_field_words()
            .ok_or("aggregate field has no inline layout")?;
        let field = Field {
            ty,
            offset: *offset,
        };
        *offset = offset
            .checked_add(words)
            .ok_or("aggregate layout size overflow")?;
        Ok(field)
    }

    fn words(name: &str, words: usize) -> Check<u8> {
        if words > usize::from(MAX_AGGREGATE_WORDS) {
            return Err(format!(
                "{name} exceeds the {MAX_AGGREGATE_WORDS}-word aggregate layout limit"
            )
            .into());
        }
        Ok(words.max(1) as u8)
    }

    fn anonymous(&mut self, shape: Anonymous) -> Check<Ty> {
        if let Some(id) = self.anonymous_index.get(&shape) {
            return Ok(Ty::Aggregate {
                id: *id,
                words: self.layouts[*id].as_ref().unwrap().words,
            });
        }
        if let Anonymous::Channel(element) = shape {
            let id = self.layouts.len();
            let fields = BTreeMap::from([
                (
                    "sender",
                    Field {
                        ty: Ty::ChannelEndpoint {
                            element,
                            end: ChannelEnd::Sender,
                        },
                        offset: 0,
                    },
                ),
                (
                    "receiver",
                    Field {
                        ty: Ty::ChannelEndpoint {
                            element,
                            end: ChannelEnd::Receiver,
                        },
                        offset: 2,
                    },
                ),
            ]);
            self.layouts.push(Some(Layout {
                name: "Channel",
                words: 4,
                shape: Shape::Record(fields),
            }));
            self.anonymous_index.insert(shape, id);
            self.anonymous_by_id.insert(id, shape);
            return Ok(Ty::Aggregate { id, words: 4 });
        }
        let (name, entries) = match shape {
            Anonymous::Option(value) => ("Option", vec![("None", None), ("Some", Some(value))]),
            Anonymous::Result(value, error) => (
                "Result",
                vec![("Success", Some(value)), ("Error", Some(error))],
            ),
            Anonymous::Send(element) => (
                "SendResult",
                vec![
                    ("Sent", None),
                    ("SendFull", Some(element.ty())),
                    ("SendClosed", Some(element.ty())),
                ],
            ),
            Anonymous::Receive(element) => (
                "ReceiveResult",
                vec![
                    ("Received", Some(element.ty())),
                    ("Empty", None),
                    ("Closed", None),
                ],
            ),
            Anonymous::CloseReceiver(element) => (
                "ReceiverCloseResult",
                vec![
                    ("ReceiverClosed", None),
                    (
                        "ReceiverBusy",
                        Some(Ty::ChannelEndpoint {
                            element,
                            end: ChannelEnd::Receiver,
                        }),
                    ),
                ],
            ),
            Anonymous::Channel(_) => unreachable!(),
        };
        let mut tags = Vec::new();
        let mut max_words = 1;
        for (index, (name, ty)) in entries.into_iter().enumerate() {
            let mut offset = 1;
            let fields = ty
                .map(|ty| self.field(ty, &mut offset, false))
                .transpose()?
                .into_iter()
                .collect();
            max_words = max_words.max(offset);
            tags.push(Tag {
                name,
                index: index as u64,
                fields,
            });
        }
        let words = Self::words(name, max_words)?;
        let id = self.layouts.len();
        self.layouts.push(Some(Layout {
            name,
            words,
            shape: Shape::Tagged(tags),
        }));
        self.anonymous_index.insert(shape, id);
        self.anonymous_by_id.insert(id, shape);
        Ok(Ty::Aggregate { id, words })
    }

    pub(super) fn ty(&mut self, ty: &Type, aliases: &TypeAliases<'_>) -> Check<Ty> {
        self.ty_with_parameters(ty, aliases, &TypeParameters::new())
    }

    pub(super) fn ty_with_parameters(
        &mut self,
        ty: &Type,
        aliases: &TypeAliases<'_>,
        parameters: &TypeParameters<'_>,
    ) -> Check<Ty> {
        self.resolve_type(ty, aliases, parameters)
    }

    fn arithmetic_error(&mut self) -> Ty {
        let id = *self.arithmetic_error.get_or_insert_with(|| {
            push_intrinsic_enum(
                &mut self.layouts,
                "ArithmeticError",
                &["Overflow", "DivisionByZero", "ConversionOutOfRange"],
            )
        });
        Ty::Aggregate { id, words: 1 }
    }

    pub(super) fn allocation_error(&mut self) -> Ty {
        let id = *self.allocation_error.get_or_insert_with(|| {
            push_intrinsic_enum(
                &mut self.layouts,
                "AllocationError",
                ALLOCATION_ERROR_VARIANTS,
            )
        });
        Ty::Aggregate { id, words: 1 }
    }

    pub(super) fn is_allocation_error(&self, ty: Ty) -> bool {
        matches!(ty, Ty::Aggregate { id, words: 1 } if Some(id) == self.allocation_error)
    }

    pub(super) fn storage_allocation_result(&mut self, element: Element) -> Check<(Ty, Ty)> {
        let error = self.allocation_error();
        Ok((self.result(Ty::Storage { element }, error)?, error))
    }

    pub(super) fn channel_type(&mut self, name: &str, element: Element) -> Check<Ty> {
        let shape = match name {
            "Sender" => {
                return Ok(Ty::ChannelEndpoint {
                    element,
                    end: ChannelEnd::Sender,
                });
            }
            "Receiver" => {
                return Ok(Ty::ChannelEndpoint {
                    element,
                    end: ChannelEnd::Receiver,
                });
            }
            "Channel" => Anonymous::Channel(element),
            "SendResult" => Anonymous::Send(element),
            "ReceiveResult" => Anonymous::Receive(element),
            "ReceiverCloseResult" => Anonymous::CloseReceiver(element),
            _ => return Err("unknown intrinsic channel type".into()),
        };
        self.anonymous(shape)
    }

    pub(super) fn channel_element(
        &mut self,
        ty: &Type,
        aliases: &TypeAliases<'_>,
        parameters: &TypeParameters<'_>,
    ) -> Check<Element> {
        let element = self.storage_element(ty, aliases, parameters)?;
        if element.ty().words() > 7 {
            return Err("a channel payload may occupy up to seven words".into());
        }
        Ok(element)
    }

    pub(super) fn checked_integer_result(&mut self, target: Ty) -> Check<Ty> {
        let error = self.arithmetic_error();
        let result = self.result(target, error)?;
        let Ty::Aggregate { id, .. } = result else {
            return Err("invalid checked integer result".into());
        };
        self.checked_integers.insert(id, target);
        Ok(result)
    }

    pub(super) fn mutex_type(&mut self, state: Ty) -> Check<Ty> {
        let populated = self.layout(state).is_some_and(
            |layout| matches!(&layout.shape, Shape::Record(fields) if !fields.is_empty()),
        );
        if !populated || self.owned(state) || state.words() > 7 {
            return Err("Mutex state requires a copyable record of up to seven words".into());
        }
        let existing = self.mutex_by_state.get(&state).copied();
        let id = existing.unwrap_or_else(|| {
            let id = self.layouts.len();
            self.layouts.push(Some(Layout {
                name: "Mutex",
                words: 1,
                shape: Shape::Record(BTreeMap::new()),
            }));
            self.opaque_types.insert(id, usize::MAX);
            self.resource_types.insert(id);
            self.mutex_states.insert(id, state);
            self.mutex_by_state.insert(state, id);
            id
        });
        Ok(Ty::Aggregate { id, words: 1 })
    }

    pub(super) fn mutex_state(&self, handle: Ty) -> Option<Ty> {
        match handle {
            Ty::Aggregate { id, words: 1 } => self.mutex_states.get(&id).copied(),
            _ => None,
        }
    }

    pub(super) fn mutex_error(&mut self) -> Ty {
        if let Some(error) = self.mutex_error {
            return error;
        }
        let id = push_intrinsic_enum(
            &mut self.layouts,
            "MutexError",
            &["InvariantRejected", "AllocationFailed"],
        );
        let error = Ty::Aggregate { id, words: 1 };
        self.mutex_error = Some(error);
        error
    }

    pub(super) fn mutex_update(&mut self) -> Ty {
        if let Some(update) = self.mutex_update {
            return update;
        }
        let id = push_intrinsic_enum(
            &mut self.layouts,
            "MutexUpdate",
            &["Updated", "Busy", "Rejected"],
        );
        let update = Ty::Aggregate { id, words: 1 };
        self.mutex_update = Some(update);
        update
    }

    pub(super) fn cancellation_reference(&mut self) -> Ty {
        if let Some(token) = self.cancellation_token {
            return token;
        }
        let id = self.layouts.len();
        self.layouts.push(Some(Layout {
            name: "Cancellation",
            words: 1,
            shape: Shape::Record(BTreeMap::new()),
        }));
        self.opaque_types.insert(id, usize::MAX);
        let token = Ty::RecordRef {
            id,
            words: 1,
            mutable: false,
        };
        self.cancellation_token = Some(token);
        token
    }

    pub(super) fn scoped_task(&mut self, result: Ty) -> Ty {
        let existing = self
            .task_results
            .iter()
            .find_map(|(&id, &ty)| (ty == result).then_some(id));
        let id = existing.unwrap_or_else(|| {
            let id = self.layouts.len();
            self.layouts.push(Some(Layout {
                name: "Task",
                words: 1,
                shape: Shape::Record(BTreeMap::new()),
            }));
            // No source implementation owns the scheduler representation.
            self.opaque_types.insert(id, usize::MAX);
            self.resource_types.insert(id);
            self.task_results.insert(id, result);
            id
        });
        Ty::Aggregate { id, words: 1 }
    }

    pub(super) fn task_result(&self, task: Ty) -> Option<Ty> {
        match task {
            Ty::Aggregate { id, words: 1 } => self.task_results.get(&id).copied(),
            _ => None,
        }
    }

    pub(super) fn task_transferable(&self, ty: Ty) -> bool {
        let mut pending = vec![ty];
        let mut visited = BTreeSet::new();
        while let Some(ty) = pending.pop() {
            if !visited.insert(ty) {
                continue;
            }
            match ty {
                Ty::Unit | Ty::Bool | Ty::Signed(_) | Ty::Unsigned(_) | Ty::ByteRegion => {}
                Ty::Storage { element }
                | Ty::ChannelEndpoint { element, .. }
                | Ty::Array { element, .. } => pending.push(element.ty()),
                Ty::Aggregate { id, .. } if self.mutex_states.contains_key(&id) => {}
                Ty::Aggregate { id, .. } if !self.opaque_types.contains_key(&id) => {
                    let Some(layout) = self.layout(ty) else {
                        return false;
                    };
                    match &layout.shape {
                        Shape::Record(fields) => {
                            pending.extend(fields.values().map(|field| field.ty));
                        }
                        Shape::Tagged(tags) => {
                            pending.extend(tags.iter().flat_map(|tag| &tag.fields).map(|f| f.ty));
                        }
                    }
                }
                _ => return false,
            }
        }
        true
    }

    pub(super) fn option(&mut self, value: Ty) -> Check<Ty> {
        self.anonymous(Anonymous::Option(value))
    }

    pub(super) fn result(&mut self, success: Ty, error: Ty) -> Check<Ty> {
        if success == Ty::Unsigned(16)
            && let Ty::Aggregate { id, .. } = error
            && self.frame_errors.contains(&id)
        {
            Ok(Ty::FrameResult(id))
        } else {
            self.anonymous(Anonymous::Result(success, error))
        }
    }

    pub(super) fn result_payloads(&self, ty: Ty) -> Option<(Ty, Ty)> {
        match ty {
            Ty::FrameResult(id) => Some((Ty::Unsigned(16), Ty::Aggregate { id, words: 1 })),
            Ty::Aggregate { id, .. } => match self.anonymous_by_id.get(&id) {
                Some(Anonymous::Result(success, error)) => Some((*success, *error)),
                _ => None,
            },
            _ => None,
        }
    }

    pub(super) fn frame_error_tag(&self, id: usize, name: &str) -> bool {
        self.frame_errors.contains(&id)
            && self
                .find_tag(Ty::Aggregate { id, words: 1 }, name)
                .is_some()
    }

    fn associated_id(&self, alias: &str, name: &str, aliases: &TypeAliases<'_>) -> Check<usize> {
        let scope = aliases.get(alias).copied().ok_or_else(|| {
            format!("unknown import alias {alias} in associated type {alias}.{name}")
        })?;
        self.scoped_names
            .get(&(scope, name))
            .copied()
            .filter(|id| !self.private_records.contains(id))
            .ok_or_else(|| format!("unknown associated type {alias}.{name}").into())
    }

    fn named(&mut self, name: &str) -> Check<Ty> {
        if let Some(ty) = integer_type(name) {
            return Ok(ty);
        }
        if name == "Bool" {
            return Ok(Ty::Bool);
        }
        if name == "ArithmeticError" {
            return Ok(self.arithmetic_error());
        }
        if name == "AllocationError" {
            return Ok(self.allocation_error());
        }
        if name == "MutexError" {
            return Ok(self.mutex_error());
        }
        if name == "MutexUpdate" {
            return Ok(self.mutex_update());
        }
        if name == "ByteRegion" {
            return Ok(Ty::ByteRegion);
        }
        let id = self
            .type_id(name)
            .ok_or_else(|| format!("unknown executable type {name}"))?;
        self.resolve(id)
    }

    pub(super) fn storage_element(
        &mut self,
        ty: &Type,
        aliases: &TypeAliases<'_>,
        parameters: &TypeParameters<'_>,
    ) -> Check<Element> {
        let ty = self.ty_with_parameters(ty, aliases, parameters)?;
        self.resolved_storage_element(ty)
    }

    pub(super) fn resolved_storage_element(&self, ty: Ty) -> Check<Element> {
        match ty {
            Ty::ByteRegion => Ok(Element::OwnedRegion),
            Ty::Aggregate {
                id,
                words: words @ 1..=7,
            } if self.strict_owner(ty) => Ok(Element::OwnedAggregate { id, words }),
            _ => self.copyable_element(ty),
        }
    }

    fn copyable_element(&self, ty: Ty) -> Check<Element> {
        match ty {
            Ty::Unsigned(bits) => Ok(Element::Unsigned(bits)),
            Ty::Signed(bits) => Ok(Element::Signed(bits)),
            Ty::Aggregate { id, words } if self.flat_record_element(ty) => {
                Ok(Element::Record { id, words })
            }
            _ => Err("sequence elements must be integers or copyable scalar records".into()),
        }
    }

    pub(super) fn supports_equality(&self, ty: Ty) -> bool {
        ty.integer_range().is_some()
            || ty == Ty::Bool
            || self
                .tags(ty)
                .is_ok_and(|tags| tags.iter().all(|tag| tag.fields.is_empty()))
    }

    fn flat_record_element(&self, ty: Ty) -> bool {
        let mut pending = vec![ty];
        let mut visited = BTreeSet::new();
        while let Some(ty) = pending.pop() {
            if !visited.insert(ty) {
                continue;
            }
            if self.owned(ty) {
                return false;
            }
            let Ok(fields) = self.record(ty) else {
                return false;
            };
            for field in fields.values() {
                if !matches!(field.ty, Ty::Unsigned(_) | Ty::Signed(_) | Ty::Bool)
                    && !self
                        .tags(field.ty)
                        .is_ok_and(|tags| tags.iter().all(|tag| tag.fields.is_empty()))
                {
                    pending.push(field.ty);
                }
            }
        }
        true
    }

    fn layout(&self, ty: Ty) -> Option<&Layout<'a>> {
        let Ty::Aggregate { id, .. } = ty else {
            return None;
        };
        self.layouts[id].as_ref()
    }

    pub(super) fn named_layout(&self, name: &str) -> Option<Ty> {
        let id = self.type_id(name)?;
        Some(Ty::Aggregate {
            id,
            words: self.layouts[id].as_ref()?.words,
        })
    }

    pub(super) fn describe(&self, ty: Ty) -> String {
        use std::fmt::Write;

        enum Part<'a> {
            Type(Ty, usize),
            Text(&'a str),
        }
        let mut output = String::new();
        let mut pending = vec![Part::Type(ty, 0)];
        while let Some(part) = pending.pop() {
            let Part::Type(ty, depth) = part else {
                let Part::Text(text) = part else {
                    unreachable!()
                };
                output.push_str(text);
                continue;
            };
            // A generic argument may occur several times in a small record.
            // Abbreviate diagnostic names rather than exponentially repeating
            // shared argument types. This limits presentation, not accepted
            // source syntax or executable types.
            if depth == 3 {
                write!(output, "{ty:?}").unwrap();
                continue;
            }
            let mut arguments = Vec::new();
            match ty {
                Ty::Bool => output.push_str("Bool"),
                Ty::Unsigned(bits) => write!(output, "UInt{bits}").unwrap(),
                Ty::ChannelEndpoint { element, end } => {
                    write!(output, "{end:?}").unwrap();
                    arguments.push(element.ty());
                }
                Ty::Storage { element } => {
                    output.push_str("Storage");
                    arguments.push(element.ty());
                }
                Ty::Aggregate { id, .. } => {
                    let name = if let Some(layout) = &self.layouts[id] {
                        layout.name
                    } else if let Some(name) = self.formal_types.get(&id).copied() {
                        name
                    } else if let Some(Declaration::Opaque(ty)) = self.declarations.get(id) {
                        ty.name.as_str()
                    } else {
                        unreachable!("an executable aggregate has a layout");
                    };
                    output.push_str(name);
                    if let Some(&index) = self.specialization_by_id.get(&id) {
                        arguments.extend_from_slice(&self.specializations[index].1);
                    } else if let Some(anonymous) = self.anonymous_by_id.get(&id) {
                        match anonymous {
                            Anonymous::Option(element) => arguments.push(*element),
                            Anonymous::Channel(element)
                            | Anonymous::Send(element)
                            | Anonymous::Receive(element)
                            | Anonymous::CloseReceiver(element) => arguments.push(element.ty()),
                            Anonymous::Result(success, error) => {
                                arguments.extend([*success, *error]);
                            }
                        }
                    }
                }
                Ty::FrameResult(id) => {
                    let error = self.layouts[id].as_ref().unwrap().name;
                    write!(output, "Result<UInt16, {error}>").unwrap();
                }
                _ => write!(output, "{ty:?}").unwrap(),
            }
            if !arguments.is_empty() {
                output.push('<');
                pending.push(Part::Text(">"));
                for (index, ty) in arguments.into_iter().enumerate().rev() {
                    pending.push(Part::Type(ty, depth + 1));
                    if index != 0 {
                        pending.push(Part::Text(", "));
                    }
                }
            }
        }
        output
    }

    pub(super) fn literal_record(
        &self,
        qualifier: Option<&str>,
        name: &str,
        aliases: &TypeAliases<'_>,
        expected: Option<Ty>,
    ) -> Check<Ty> {
        let missing = || format!("unknown record {name} or missing concrete type arguments");
        let template = if let Some(alias) = qualifier {
            let id = self.associated_id(alias, name, aliases)?;
            if self.opaque_types.contains_key(&id) {
                return Err(
                    format!("opaque associated type {alias}.{name} cannot be constructed").into(),
                );
            }
            id
        } else {
            self.type_id(name).ok_or_else(missing)?
        };
        if let Some(ty @ Ty::Aggregate { id, .. }) = expected
            && self
                .specialization_by_id
                .get(&id)
                .is_some_and(|&index| self.specializations[index].0 == template)
        {
            return Ok(ty);
        }
        let layout = self.layouts[template].as_ref().ok_or_else(missing)?;
        Ok(Ty::Aggregate {
            id: template,
            words: layout.words,
        })
    }

    pub(super) fn is_record(&self, ty: Ty) -> bool {
        matches!(ty, Ty::Aggregate { id, words: 0 } if self.opaque_types.contains_key(&id))
            || self
                .layout(ty)
                .is_some_and(|layout| matches!(layout.shape, Shape::Record(_)))
    }

    pub(super) fn model_owner_delegate(&self, ty: Ty, scope: usize) -> Option<&Field> {
        let owner = ty.record_pointee().unwrap_or(ty);
        let Ty::Aggregate { id, .. } = owner else {
            return None;
        };
        if self.opaque_types.get(&id) != Some(&scope) || !self.resource_types.contains(&id) {
            return None;
        }
        let Shape::Record(fields) = &self.layout(owner)?.shape else {
            return None;
        };
        let mut fields = fields.values();
        let field = fields.next()?;
        if fields.next().is_some() || field.offset != 0 {
            return None;
        }
        let Ty::Aggregate { id, .. } = field.ty else {
            return None;
        };
        (self.is_opaque_resource(field.ty) && self.opaque_types.get(&id) != Some(&scope))
            .then_some(field)
    }

    pub(super) fn model_declaration_binding(&self, scope: usize, name: &str) -> Option<usize> {
        self.declaration_imports
            .get(&Some(scope))?
            .get(name)
            .copied()
    }

    pub(super) fn model_opaque_reference(&self, ty: Ty) -> bool {
        matches!(ty, Ty::RecordRef { id, mutable: false, .. }
            if self.opaque_types.get(&id).copied() == self.scope && self.scope.is_some()
                && (!self.resource_types.contains(&id)
                    || self.resource_has_storage(ty.record_pointee().unwrap())
                    || self.model_owner_delegate(ty, self.scope.unwrap()).is_some()))
    }

    pub(super) fn model_opaque_layout(&self, ty: Ty) -> bool {
        let Some(owner) = ty.record_pointee() else {
            return false;
        };
        let Some(Layout {
            shape: Shape::Record(fields),
            ..
        }) = self.layout(owner)
        else {
            return false;
        };
        if fields.len() == 1
            && matches!(fields.values().next().unwrap().ty,
                Ty::Array { element: Element::Unsigned(8), len } if len != 0)
        {
            return true;
        }
        !fields.is_empty()
            && fields.values().all(|field| {
                field.ty == Ty::Bool
                    || field.ty.integer_bits().is_some()
                    || matches!(field.ty, Ty::Storage { .. })
                    || self.is_opaque_resource(field.ty)
                        && matches!(field.ty, Ty::Aggregate { id, .. }
                            if self.opaque_types.get(&id).copied() != self.scope)
            })
    }

    pub(super) fn model_refinement_record(
        &self,
        ty: Ty,
        scope: usize,
    ) -> Check<&BTreeMap<&'a str, Field>> {
        if let Ty::Aggregate { id, .. } = ty
            && self.opaque_types.get(&id).copied() == Some(scope)
            && let Some(Layout {
                shape: Shape::Record(fields),
                ..
            }) = self.layout(ty)
        {
            return Ok(fields);
        }
        self.record(ty)
    }

    pub(super) fn record(&self, ty: Ty) -> Check<&BTreeMap<&'a str, Field>> {
        if let Ty::Aggregate { id, .. } = ty
            && let Some(&owner) = self.opaque_types.get(&id)
            && (self.scope != Some(owner) || self.interface)
        {
            return Err("opaque representation fields are private to the selected provider".into());
        }
        if let Some(Layout {
            shape: Shape::Record(fields),
            ..
        }) = self.layout(ty)
        {
            Ok(fields)
        } else {
            Err("record operation requires a record type".into())
        }
    }

    pub(super) fn tags(&self, ty: Ty) -> Check<&[Tag<'a>]> {
        if let Some(Layout {
            shape: Shape::Tagged(tags),
            ..
        }) = self.layout(ty)
        {
            Ok(tags)
        } else {
            Err("match requires an enum, Option, or Result value".into())
        }
    }

    pub(super) fn constructor(
        &mut self,
        qualified: Option<&str>,
        expected: Option<Ty>,
        name: &str,
    ) -> Check<Option<(Ty, Tag<'a>)>> {
        if let Some(qualifier) = qualified {
            let ty = match qualifier {
                "ArithmeticError" => Some(self.arithmetic_error()),
                "AllocationError" => Some(self.allocation_error()),
                _ => self.named_layout(qualifier),
            };
            let Some(ty) = ty else {
                return Ok(None);
            };
            return self
                .find_tag(ty, name)
                .map(Some)
                .ok_or_else(|| format!("unknown variant {qualifier}.{name}").into());
        }
        if let Some(ty) = expected {
            return Ok(self.find_tag(ty, name));
        }
        let mut found = None;
        for id in 0..self.declarations.len() {
            if self.scopes.get(&id).copied() != self.scope {
                continue;
            }
            let Some(layout) = self.layouts[id].as_ref() else {
                continue;
            };
            let ty = Ty::Aggregate {
                id,
                words: layout.words,
            };
            if let Some(tag) = self.find_tag(ty, name) {
                if let Some((previous, _)) = found {
                    let previous = self.layout(previous).unwrap().name;
                    return Err(format!(
                        "ambiguous variant {name} in {previous} and {}; qualify it",
                        layout.name
                    )
                    .into());
                }
                found = Some(tag);
            }
        }
        Ok(found)
    }

    fn find_tag(&self, ty: Ty, name: &str) -> Option<(Ty, Tag<'a>)> {
        let tags = self.tags(ty).ok()?;
        let tag = tags.iter().find(|tag| tag.name == name)?;
        Some((ty, tag.clone()))
    }
}
