// Copyright Bret Taylor

//! A storage product built exclusively from successful zero-capacity allocations.
use super::{Digest, product_release::record_arguments, sha256};
use crate::syntax::{Effect, Expr, Function, GenericDomain, Op, Pattern, Record, Statement, Type};
use std::collections::{BTreeMap, BTreeSet};

pub(super) fn subject(
    definition: Digest,
    interface: &Function,
    implementation: &Function,
    records: &[Record],
) -> Option<Digest> {
    if !(1..=8).contains(&interface.type_parameters.len())
        || interface.type_parameter_domains != implementation.type_parameter_domains
        || interface.type_parameters.len() != implementation.type_parameters.len()
        || !interface.type_parameter_domains.iter().all(|domain| {
            matches!(
                domain,
                Some(GenericDomain::Integer | GenericDomain::UnsignedInteger)
            )
        })
        || interface.name != implementation.name
        || interface.body.is_some()
        || interface.effects != [Effect::HostIo]
        || !implementation.effects.is_empty() && implementation.effects != [Effect::HostIo]
        || implementation.ensures.is_some()
        || [interface, implementation].iter().any(|member| {
            !member.params.is_empty()
                || !member.imports.is_empty()
                || !member.requires.is_empty()
                || member.borrowed_result.is_some()
                || member.terminates
                || member.deterministic_bytes
        })
    {
        return None;
    }
    let Type::Result(product, error) = &interface.result else {
        return None;
    };
    let Type::Result(actual, actual_error) = &implementation.result else {
        return None;
    };
    if !matches!(error.as_ref(), Type::Named(name) if name == "AllocationError")
        || error != actual_error
    {
        return None;
    }
    let (name, bindings) = record_arguments(product, &interface.type_parameters)?;
    let (actual_name, actual_bindings) = record_arguments(actual, &implementation.type_parameters)?;
    if name != actual_name || bindings != actual_bindings {
        return None;
    }
    let record = records.iter().find(|record| record.name == name)?;
    if record.type_parameters.len() != bindings.len() || !(1..=15).contains(&record.fields.len()) {
        return None;
    }
    crate::elaborate::check_storage_contract_declaration(interface, records).ok()?;
    let formals: BTreeMap<_, _> = record
        .type_parameters
        .iter()
        .zip(bindings)
        .map(|(formal, index)| (formal.as_str(), &implementation.type_parameters[index]))
        .collect();
    let fields = record
        .fields
        .iter()
        .map(|field| {
            let Type::Application(constructor, arguments) = &field.ty else {
                return None;
            };
            let [element] = arguments.as_slice() else {
                return None;
            };
            if !matches!(constructor.as_ref(), Type::Named(name) if name == "Storage") {
                return None;
            }
            Some((field.name.as_str(), substitute(element, &formals)?))
        })
        .collect::<Option<BTreeMap<_, _>>>()?;
    if fields.len() != record.fields.len() || !postcondition(interface.ensures.as_ref()?, &fields) {
        return None;
    }
    let body = implementation.body.as_ref()?;
    if body.statements.len() != fields.len() {
        return None;
    }
    let mut locals = BTreeMap::new();
    for statement in &body.statements {
        let Statement::Let {
            name,
            ty: None,
            value,
        } = statement
        else {
            return None;
        };
        let element = match value {
            Expr::Try(allocation, _) if locals.is_empty() => zero_allocation(allocation)?,
            Expr::Match { value, arms } => {
                let element = zero_allocation(value)?;
                if !cleanup(arms, &locals) {
                    return None;
                }
                element
            }
            _ => return None,
        };
        if locals.insert(name.as_str(), element).is_some() {
            return None;
        }
    }
    let Expr::Record {
        qualifier: None,
        name: returned,
        fields: initialized,
    } = unary(body.tail.as_deref()?, "Success")?
    else {
        return None;
    };
    if returned != name || initialized.len() != fields.len() {
        return None;
    }
    let mut members = BTreeSet::new();
    for (field, value) in initialized {
        let Expr::Name(local) = value else {
            return None;
        };
        if fields.get(field.as_str()) != locals.remove(local.as_str()).as_ref()
            || !fields.contains_key(field.as_str())
            || !members.insert(field)
        {
            return None;
        }
    }
    if !locals.is_empty() {
        return None;
    }
    let mut seal = b"truss-package-storage-product-empty-v1\0".to_vec();
    seal.extend_from_slice(&definition);
    seal.extend_from_slice(interface.name.as_bytes());
    Some(*sha256(&seal).as_bytes())
}

fn substitute(ty: &Type, formals: &BTreeMap<&str, &String>) -> Option<Type> {
    match ty {
        Type::UInt8 | Type::UInt16 | Type::UnsignedWord => Some(ty.clone()),
        Type::Named(name) => Some(Type::Named(
            formals
                .get(name.as_str())
                .map_or(name, |&value| value)
                .clone(),
        )),
        Type::Application(base, arguments) => {
            let Type::Named(name) = base.as_ref() else {
                return None;
            };
            if formals.contains_key(name.as_str()) {
                return None;
            }
            Some(Type::Application(
                base.clone(),
                arguments
                    .iter()
                    .map(|part| substitute(part, formals))
                    .collect::<Option<_>>()?,
            ))
        }
        _ => None,
    }
}

fn unary<'a>(expression: &'a Expr, expected: &str) -> Option<&'a Expr> {
    let Expr::Call {
        path,
        type_arguments,
        args,
        ..
    } = expression
    else {
        return None;
    };
    let [value] = args.as_slice() else {
        return None;
    };
    (path == &[expected] && type_arguments.is_empty()).then_some(value)
}

fn zero_allocation(expression: &Expr) -> Option<Type> {
    let Expr::Call {
        path,
        type_arguments,
        args,
        ..
    } = expression
    else {
        return None;
    };
    let ([element], [Expr::Number(0)]) = (type_arguments.as_slice(), args.as_slice()) else {
        return None;
    };
    (path == &["allocate"]).then(|| element.clone())
}

fn cleanup(arms: &[(Pattern, crate::syntax::Block)], locals: &BTreeMap<&str, Type>) -> bool {
    if arms.len() != 2 {
        return false;
    }
    let (mut success, mut error) = (false, false);
    for (pattern, body) in arms {
        match pattern {
            Pattern::Success(owner)
                if !success
                    && !locals.contains_key(owner.as_str())
                    && body.statements.is_empty()
                    && matches!(body.tail.as_deref(), Some(Expr::Name(actual)) if actual == owner) =>
            {
                success = true
            }
            Pattern::Error(Some(reason)) if !error && !locals.contains_key(reason.as_str()) => {
                let Some((Statement::Return(returned, _), releases)) = body.statements.split_last()
                else {
                    return false;
                };
                if body.tail.is_some()
                    || releases.len() != locals.len()
                    || !matches!(unary(returned, "Error"), Some(Expr::Name(actual)) if actual == reason)
                {
                    return false;
                }
                let mut released = BTreeSet::new();
                for statement in releases {
                    let Statement::Expr(release) = statement else {
                        return false;
                    };
                    let Some(Expr::Name(name)) = unary(release, "release_storage") else {
                        return false;
                    };
                    if !locals.contains_key(name.as_str()) || !released.insert(name) {
                        return false;
                    }
                }
                error = true;
            }
            _ => return false,
        }
    }
    success && error
}

fn postcondition(expression: &Expr, fields: &BTreeMap<&str, Type>) -> bool {
    let Expr::Match { value, arms } = expression else {
        return false;
    };
    if !matches!(value.as_ref(), Expr::Name(name) if name == "result") || arms.len() != 2 {
        return false;
    }
    let (mut success, mut error) = (false, false);
    for (pattern, block) in arms {
        if !block.statements.is_empty() {
            return false;
        }
        match pattern {
            Pattern::Success(owner) if !success && owner != "result" => {
                let Some(expression) = block.tail.as_deref() else {
                    return false;
                };
                let mut facts = BTreeSet::new();
                let mut pending = vec![expression];
                while let Some(term) = pending.pop() {
                    let Expr::Binary(op, left, right, _) = term else {
                        return false;
                    };
                    if *op == Op::And {
                        pending.extend([left.as_ref(), right.as_ref()]);
                        continue;
                    }
                    if *op != Op::Equal {
                        return false;
                    }
                    let fact = match (left.as_ref(), right.as_ref()) {
                        (Expr::Number(0), fact) | (fact, Expr::Number(0)) => fact,
                        _ => return false,
                    };
                    let (field, capacity) = match fact {
                        Expr::Length(field) => (field.as_ref(), false),
                        Expr::Field(field, name) if name == "capacity" => (field.as_ref(), true),
                        _ => return false,
                    };
                    let Expr::Field(base, name) = field else {
                        return false;
                    };
                    if !matches!(base.as_ref(), Expr::Name(actual) if actual == owner)
                        || !fields.contains_key(name.as_str())
                        || !facts.insert((name, capacity))
                    {
                        return false;
                    }
                }
                success = facts.len() == 2 * fields.len();
            }
            Pattern::Error(_)
                if !error && matches!(block.tail.as_deref(), Some(Expr::Bool(false))) =>
            {
                error = true
            }
            _ => return false,
        }
    }
    success && error
}
