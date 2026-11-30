// Copyright Bret Taylor

//! Nominal record field projections used before a generic layout is selected.

use super::{
    Binders, Check, OUTSIDE, ProjectionType, RecordField, Type, TypeArgument, WIDE, bounds, scalar,
    syntax,
};

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) enum LayoutField {
    Scalar(ProjectionType),
    Phantom(u8),
}

#[derive(Clone, PartialEq, Eq)]
pub(super) struct RecordShape {
    ordinal: u32,
    pub(super) name: String,
    fields: Vec<(String, LayoutField)>,
    arguments: Vec<LayoutField>,
}

impl RecordShape {
    pub(super) fn copyable_formals(&self) -> impl Iterator<Item = u8> + '_ {
        self.fields.iter().filter_map(|(_, field)| match field {
            LayoutField::Phantom(ordinal) => Some(*ordinal),
            _ => None,
        })
    }

    pub(super) fn width(&self) -> usize {
        self.fields.len()
    }
    pub(super) fn field(&self, name: &str) -> Check<(usize, ProjectionType)> {
        self.fields
            .iter()
            .enumerate()
            .find_map(|(offset, (field, ty))| match ty {
                LayoutField::Scalar(ty) if field == name => Some((offset, *ty)),
                LayoutField::Phantom(ordinal) if field == name => {
                    Some((offset, ProjectionType::OpaqueCopy(*ordinal)))
                }
                _ => None,
            })
            .ok_or_else(|| OUTSIDE.into())
    }

    pub(super) fn ranges(&self) -> Check<Vec<Option<RecordField>>> {
        self.fields
            .iter()
            .map(|(_, ty)| {
                let ty = match *ty {
                    LayoutField::Scalar(ty) => ty,
                    LayoutField::Phantom(ordinal) => ProjectionType::OpaqueCopy(ordinal),
                };
                let range = ty
                    .entry_range()
                    .or_else(|| bounds(ty.carrier()))
                    .ok_or(OUTSIDE)?;
                Ok(Some(RecordField {
                    ty: ty.carrier(),
                    range,
                }))
            })
            .collect()
    }

    pub(super) fn seal(&self, into: &mut Vec<u8>) {
        into.extend_from_slice(&self.ordinal.to_le_bytes());
        into.push(self.fields.len() as u8);
        for (_, field) in &self.fields {
            into.extend_from_slice(&layout_member(*field));
        }
        into.push(self.arguments.len() as u8);
        for &argument in &self.arguments {
            into.extend_from_slice(&layout_member(argument));
        }
    }
}

fn layout_member(field: LayoutField) -> [u8; 2] {
    match field {
        LayoutField::Scalar(ty) => ty.descriptor(),
        LayoutField::Phantom(ordinal) => [7, ordinal],
    }
}

fn nominal_type(ty: &Type, binders: &Binders<'_>) -> Check<LayoutField> {
    if let Type::Named(name) = ty
        && let Some(TypeArgument::Phantom(ordinal)) = binders.get(name.as_str())
    {
        return Ok(LayoutField::Phantom(*ordinal));
    }
    let ty = scalar(ty, binders)?;
    bounds(ty.carrier()).ok_or(OUTSIDE)?;
    Ok(LayoutField::Scalar(ty))
}

pub(super) fn record_view(ty: &Type) -> Option<(&Type, &[Type], bool)> {
    let (inner, mutable) = match ty {
        Type::Ref(inner) => (inner, false),
        Type::MutableRef(inner) => (inner, true),
        _ => return None,
    };
    let Type::Slice(inner) = inner.as_ref() else {
        return None;
    };
    match inner.as_ref() {
        Type::Application(record, args) => Some((record, args, mutable)),
        // Bare generic elements have their own plain slice profile.
        Type::Named(_) => Some((inner, &[], mutable)),
        _ => None,
    }
}

pub(super) fn return_type(
    ty: &Type,
    binders: &Binders<'_>,
    records: bool,
) -> Check<ProjectionType> {
    if let Type::Option(inner) = ty
        && records
    {
        return match scalar(inner, binders)? {
            WIDE => Ok(ProjectionType::IndexOption),
            ProjectionType::OpaqueCopy(ordinal) => Ok(ProjectionType::OpaqueOption(ordinal)),
            _ => Err(OUTSIDE.into()),
        };
    }
    scalar(ty, binders)
}

pub(super) fn projected_parameter(
    ty: &Type,
    binders: &Binders<'_>,
    records: &[syntax::Record],
    slot: usize,
    plain: bool,
) -> Check<(ProjectionType, Option<RecordShape>)> {
    if plain {
        let (inner, mutable) = match ty {
            Type::Ref(inner) => (inner, false),
            Type::MutableRef(inner) => (inner, true),
            _ => return Ok((scalar(ty, binders)?, None)),
        };
        let Type::Slice(element) = inner.as_ref() else {
            return Err(OUTSIDE.into());
        };
        let payload = match scalar(element, binders)? {
            WIDE => None,
            ProjectionType::OpaqueCopy(ordinal) => Some(ordinal),
            _ => return Err(OUTSIDE.into()),
        };
        return Ok((ProjectionType::PlainView { payload, mutable }, None));
    }
    parameter(ty, binders, records, slot)
}

pub(super) fn parameter(
    ty: &Type,
    binders: &Binders<'_>,
    records: &[syntax::Record],
    slot: usize,
) -> Check<(ProjectionType, Option<RecordShape>)> {
    let Some((record, arguments, mutable)) = record_view(ty) else {
        return Ok((scalar(ty, binders)?, None));
    };
    let shape = record_shape(record, arguments, binders, records)?;
    let ty = ProjectionType::RecordView {
        slot: u8::try_from(slot).map_err(|_| OUTSIDE)?,
        width: shape.width() as u8,
        mutable,
    };
    Ok((ty, Some(shape)))
}

fn record_shape(
    record: &Type,
    arguments: &[Type],
    binders: &Binders<'_>,
    records: &[syntax::Record],
) -> Check<RecordShape> {
    let Type::Named(name) = record else {
        return Err(OUTSIDE.into());
    };
    let (ordinal, declaration) = records
        .iter()
        .enumerate()
        .find(|(_, record)| record.name == *name)
        .ok_or(OUTSIDE)?;
    if arguments.len() != declaration.type_parameters.len()
        || !(1..=8).contains(&declaration.fields.len())
    {
        return Err(OUTSIDE.into());
    }
    let fields = declaration
        .fields
        .iter()
        .map(|field| {
            let effective_type = if let Type::Named(formal) = &field.ty
                && let Some(ordinal) = declaration
                    .type_parameters
                    .iter()
                    .position(|param| param == formal)
            {
                &arguments[ordinal]
            } else {
                &field.ty
            };
            Ok((field.name.clone(), nominal_type(effective_type, binders)?))
        })
        .collect::<Check<_>>()?;
    let arguments = arguments
        .iter()
        .map(|ty| nominal_type(ty, binders))
        .collect::<Check<_>>()?;
    Ok(RecordShape {
        ordinal: u32::try_from(ordinal).map_err(|_| OUTSIDE)?,
        name: name.clone(),
        fields,
        arguments,
    })
}

pub(super) fn result(
    ty: &Type,
    binders: &Binders<'_>,
    records: &[syntax::Record],
    views: bool,
) -> Check<(ProjectionType, Option<RecordShape>)> {
    if views
        && let Type::Option(payload) = ty
        && let Type::Application(record, args) = payload.as_ref()
    {
        let shape = record_shape(record, args, binders, records)?;
        if shape
            .fields
            .iter()
            .any(|(_, field)| matches!(field, LayoutField::Phantom(_)))
        {
            return Err(OUTSIDE.into());
        }
        return Ok((
            ProjectionType::RecordOption(shape.width() as u8),
            Some(shape),
        ));
    }
    if views
        && let Type::Named(name) = ty
        && records.iter().any(|record| record.name == *name)
    {
        let shape = record_shape(ty, &[], binders, records)?;
        return Ok((
            ProjectionType::RecordResult(shape.width() as u8),
            Some(shape),
        ));
    }
    Ok((return_type(ty, binders, views)?, None))
}
