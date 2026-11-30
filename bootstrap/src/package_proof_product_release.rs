// Copyright Bret Taylor

//! Structural release of all fields of a public storage-only record.
use super::{Digest, sha256};
use crate::syntax::{Effect, Expr, Function, GenericDomain, Record, Statement, Type};
use std::collections::BTreeSet;

pub(super) fn subject(
    definition: Digest,
    interface: &Function,
    body: &Function,
    records: &[Record],
) -> Option<[u8; 32]> {
    if interface.name != body.name
        || interface.type_parameters.is_empty()
        || interface.type_parameters.len() > 8
        || interface.type_parameters.len() != body.type_parameters.len()
        || interface.type_parameter_domains != body.type_parameter_domains
        // An unconstrained formal could materialize as an owned record field.
        || !interface.type_parameter_domains.iter().all(|domain| {
            matches!(domain, Some(GenericDomain::Integer | GenericDomain::UnsignedInteger))
        })
        || interface.result != Type::Unit
        || body.result != Type::Unit
        || interface.effects != [Effect::HostIo]
        || !body.effects.is_empty() && body.effects != [Effect::HostIo]
        || [interface, body].into_iter().any(|function| {
            function.ensures.is_some()
                || !function.requires.is_empty()
                || function.terminates
                || function.deterministic_bytes
                || function.borrowed_result.is_some()
                || !function.imports.is_empty()
        })
    {
        return None;
    }
    let ([formal], [argument]) = (interface.params.as_slice(), body.params.as_slice()) else {
        return None;
    };
    let (name, arguments) = record_arguments(&formal.ty, &interface.type_parameters)?;
    let (actual_name, actual_arguments) = record_arguments(&argument.ty, &body.type_parameters)?;
    if name != actual_name || arguments != actual_arguments {
        return None;
    }
    let record = records.iter().find(|record| record.name == name)?;
    if record.type_parameters.len() != arguments.len()
        || record.fields.is_empty()
        || record.fields.len() > 15
    {
        return None;
    }
    let mut owners = record
        .fields
        .iter()
        .map(|field| {
            let Type::Application(constructor, elements) = &field.ty else {
                return None;
            };
            (constructor.as_ref() == &Type::Named("Storage".into()) && elements.len() == 1)
                .then_some(field.name.as_str())
        })
        .collect::<Option<BTreeSet<_>>>()?;
    if owners.len() != record.fields.len() {
        return None;
    }
    let block = body.body.as_ref()?;
    for statement in &block.statements {
        let Statement::Expr(expression) = statement else {
            return None;
        };
        if !owners.remove(released_field(expression, &argument.name)?) {
            return None;
        }
    }
    if let Some(expression) = block
        .tail
        .as_deref()
        .filter(|expression| !matches!(expression, Expr::Unit))
        && !owners.remove(released_field(expression, &argument.name)?)
    {
        return None;
    }
    if !owners.is_empty() {
        return None;
    }
    crate::elaborate::check_storage_contract_declaration(interface, records).ok()?;
    let mut seal = b"truss-package-storage-product-release-v1\0".to_vec();
    seal.extend_from_slice(&definition);
    seal.extend_from_slice(body.name.as_bytes());
    Some(*sha256(&seal).as_bytes())
}

pub(super) fn record_arguments<'a>(
    value: &'a Type,
    binders: &[String],
) -> Option<(&'a str, Vec<usize>)> {
    let Type::Application(head, arguments) = value else {
        return None;
    };
    let Type::Named(name) = head.as_ref() else {
        return None;
    };
    let indexes = arguments
        .iter()
        .map(|argument| {
            let Type::Named(name) = argument else {
                return None;
            };
            binders.iter().position(|binder| binder == name)
        })
        .collect::<Option<Vec<_>>>()?;
    Some((name, indexes))
}

fn released_field<'a>(expression: &'a Expr, owner: &str) -> Option<&'a str> {
    let Expr::Call {
        path,
        type_arguments,
        args,
        ..
    } = expression
    else {
        return None;
    };
    let [Expr::Field(base, field)] = args.as_slice() else {
        return None;
    };
    (path == &["release_storage"]
        && type_arguments.is_empty()
        && matches!(base.as_ref(), Expr::Name(name) if name == owner))
    .then_some(field)
}
