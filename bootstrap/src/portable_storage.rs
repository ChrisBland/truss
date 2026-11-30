// Copyright Bret Taylor

//! Check a source derivation over an abstract storage element before layout
//! specialization. Native primitive correspondence is checked separately.

use truss::digest::{Digest, sha256};

pub(crate) use crate::elaborate::{
    check_growth_body, check_push_body, check_reserve_body, check_transfer_body,
};
use crate::syntax::{Block, Effect, Expr, Function, Op, Pattern, Type};

#[path = "portable_storage_allocation_call.rs"]
mod allocation_call;
pub(crate) use allocation_call::subject as forwarded_allocation;

#[path = "portable_storage_call.rs"]
mod call;
pub(crate) use call::subject as forwarded_transfer;

#[path = "portable_storage_moves.rs"]
mod moves;
pub(crate) use moves::subject as moved_storage;

/// A checked transfer proof abstracts over the element stride. Each lowered
/// instance must use the same checked layout for both owners and the result.
pub(crate) fn matches_transfer_instance(
    instance: &crate::ir::Function,
    declaration: &Function,
) -> bool {
    let crate::ir::Ty::Storage { element } = instance.result else {
        return false;
    };
    let Some(specialization) = &instance.provider_specialization else {
        return false;
    };
    instance.representation_scope.is_some()
        && specialization.operation == declaration.name
        && specialization.arguments.len() == 1
        && instance.host_io
        && instance.parameters == 2
        && instance.locals.get(..2) == Some(&[instance.result; 2])
        && element.bytes().is_some()
        && instance.reads.is_empty()
        && instance.proof.writes.is_empty()
        && instance.borrowed_result.is_none()
}

pub(crate) fn provider_subject(
    definition: Digest,
    interface: &Function,
    body: &Function,
) -> Result<[u8; 32], String> {
    if interface.result == Type::Unit {
        release_subject(definition, interface, body)
    } else {
        allocation_subject(definition, interface, body)
    }
}

/// A tail allocation transfers a fresh, empty storage owner with the requested
/// capacity, or returns the failure from that same primitive. The element type
/// and its stride are parameters of the transition.
fn allocation_subject(
    definition: Digest,
    interface: &Function,
    body: &Function,
) -> Result<[u8; 32], String> {
    check_allocation(interface, body)?;
    crate::elaborate::check_storage_contract_declaration(interface, &[])?;
    let mut input = b"truss-package-allocation-forward-v1\0".to_vec();
    input.extend_from_slice(definition.as_bytes());
    input.extend_from_slice(body.name.as_bytes());
    Ok(*sha256(&input).as_bytes())
}

/// The empty entry owner rules out the primitive's retained-owner outcome.
/// Check the type and ownership of both patterns, then use the primitive
/// transition to establish exactly one release on any returning execution.
fn release_subject(
    definition: Digest,
    interface: &Function,
    body: &Function,
) -> Result<[u8; 32], String> {
    check_empty_release(interface, body)?;
    let mut input = b"truss-package-storage-release-v1\0".to_vec();
    input.extend_from_slice(definition.as_bytes());
    input.extend_from_slice(body.name.as_bytes());
    Ok(*sha256(&input).as_bytes())
}

pub(crate) fn check_empty_release(interface: &Function, body: &Function) -> Result<(), String> {
    const OUTSIDE: &str = "operation is outside the portable empty-storage release fragment";
    let ([element], [owner]) = (
        interface.type_parameters.as_slice(),
        interface.params.as_slice(),
    ) else {
        return Err(OUTSIDE.into());
    };
    let ([actual_element], [argument]) = (body.type_parameters.as_slice(), body.params.as_slice())
    else {
        return Err(OUTSIDE.into());
    };
    if !storage_type(&owner.ty, element)
        || !storage_type(&argument.ty, actual_element)
        || body.result != Type::Unit
        || interface.name != body.name
        || body.name == "release_empty_storage"
        || interface.effects != [Effect::HostIo]
        || !body.effects.is_empty() && body.effects != [Effect::HostIo]
        || interface.body.is_some()
        || interface.ensures.is_some()
        || body.ensures.is_some()
        || !body.requires.is_empty()
        || interface.borrowed_result.is_some()
        || body.borrowed_result.is_some()
        || interface.terminates
        || body.terminates
        || interface.deterministic_bytes
        || body.deterministic_bytes
        || !interface.imports.is_empty()
        || !body.imports.is_empty()
    {
        return Err(OUTSIDE.into());
    }
    crate::elaborate::check_storage_contract_declaration(interface, &[])?;
    if interface.requires.is_empty()
        || !interface
            .requires
            .iter()
            .all(|clause| implies_empty(clause, &owner.name))
    {
        return Err("empty-storage release requires an empty owner at entry".into());
    }
    let Some(Expr::Match { value, arms }) = body.body.as_ref().and_then(tail) else {
        return Err(OUTSIDE.into());
    };
    if !call_on(value, "release_empty_storage", None, &argument.name) || arms.len() != 2 {
        return Err("empty-storage release must match the primitive on its input owner".into());
    }
    let mut empty = false;
    let mut retained = false;
    for (pattern, block) in arms {
        let (variant, bindings) = pattern.parts();
        match (variant, bindings.as_slice()) {
            ("None", [])
                if !empty
                    && block.statements.is_empty()
                    && block
                        .tail
                        .as_deref()
                        .is_none_or(|value| matches!(value, Expr::Unit)) =>
            {
                empty = true;
            }
            ("Some", [Some(owner)])
                if !retained
                    && *owner != argument.name
                    && tail(block).is_some_and(|value| {
                        call_on(value, &body.name, Some(actual_element), owner)
                    }) =>
            {
                retained = true;
            }
            _ => {
                return Err(
                    "invalid return or retained-owner branch in empty-storage release".into(),
                );
            }
        }
    }
    Ok(())
}

fn storage_type(ty: &Type, binder: &str) -> bool {
    matches!(ty, Type::Application(base, args)
        if matches!(base.as_ref(), Type::Named(name) if name == "Storage")
            && matches!(args.as_slice(), [Type::Named(name)] if name == binder))
}

fn call_on(expression: &Expr, function: &str, element: Option<&str>, argument: &str) -> bool {
    matches!(expression, Expr::Call { path, type_arguments, args, .. }
        if path == &[function]
            && match element {
                None => type_arguments.is_empty(),
                Some(element) => matches!(type_arguments.as_slice(), [Type::Named(name)] if name == element),
            }
            && matches!(args.as_slice(), [value] if name_is(value, argument)))
}

fn implies_empty(clause: &Expr, owner: &str) -> bool {
    match clause {
        Expr::Binary(Op::And, left, right, _) => {
            implies_empty(left, owner) && implies_empty(right, owner)
        }
        _ => equality(clause, |left, right| {
            matches!(left, Expr::Length(base) if name_is(base, owner))
                && matches!(right, Expr::Number(0))
        }),
    }
}

fn check_allocation(interface: &Function, implementation: &Function) -> Result<(), String> {
    const SIGNATURE: &str = "expected one storage element binder and a word capacity";
    let ([element], [capacity]) = (
        interface.type_parameters.as_slice(),
        interface.params.as_slice(),
    ) else {
        return Err(SIGNATURE.into());
    };
    let ([actual_element], [actual_capacity]) = (
        implementation.type_parameters.as_slice(),
        implementation.params.as_slice(),
    ) else {
        return Err(SIGNATURE.into());
    };
    if !word_type(&capacity.ty)
        || !word_type(&actual_capacity.ty)
        || capacity.name == "result"
        || [element, actual_element].iter().any(|binder| {
            matches!(
                binder.as_str(),
                "Storage" | "UInt64" | "UnsignedWord" | "AllocationError"
            )
        })
        || !allocation_result(&interface.result, element)
        || !allocation_result(&implementation.result, actual_element)
        || interface.name != implementation.name
        || !implementation.effects.is_empty() && implementation.effects != [Effect::HostIo]
        || interface.effects != [Effect::HostIo]
        || interface.borrowed_result.is_some()
        || implementation.borrowed_result.is_some()
        || !interface.imports.is_empty()
        || !implementation.imports.is_empty()
        || interface.deterministic_bytes
        || implementation.deterministic_bytes
        || interface.terminates
        || implementation.terminates
        || interface.body.is_some()
        || !implementation.requires.is_empty()
        || implementation.ensures.is_some()
        || !interface.requires.is_empty()
    {
        return Err("unsupported signature or clauses for a generic allocation proof".into());
    }

    let Some(Expr::Call {
        path,
        type_arguments,
        args,
        ..
    }) = implementation.body.as_ref().and_then(tail)
    else {
        return Err("generic allocation proof requires a tail primitive call".into());
    };
    if path != &["allocate"]
        || !matches!(type_arguments.as_slice(), [Type::Named(name)] if name == actual_element)
        || !matches!(args.as_slice(), [Expr::Name(name)] if name == &actual_capacity.name)
    {
        return Err("generic allocation changed its element or capacity argument".into());
    }

    let Some(Expr::Match { value, arms }) = &interface.ensures else {
        return Err("allocation result proof requires success and failure cases".into());
    };
    if !name_is(value, "result") || arms.len() != 2 {
        return Err("allocation result proof requires both result cases".into());
    }
    let mut success = false;
    let mut failure = false;
    for (pattern, block) in arms {
        let condition = tail(block).ok_or("allocation clause contains an unsupported statement")?;
        match pattern {
            Pattern::Success(owner)
                if !success
                    && owner != &capacity.name
                    && owner != "result"
                    && initialized_storage(condition, owner, &capacity.name) =>
            {
                success = true;
            }
            Pattern::Error(Some(reason))
                if !failure
                    && reason != &capacity.name
                    && reason != "result"
                    && allocation_failure(condition, reason) =>
            {
                failure = true;
            }
            _ => {
                return Err(
                    "allocation guarantee does not follow from the returned storage or error"
                        .into(),
                );
            }
        }
    }
    Ok(())
}

fn tail(block: &Block) -> Option<&Expr> {
    if block.statements.is_empty() {
        block.tail.as_deref()
    } else {
        None
    }
}

fn word_type(ty: &Type) -> bool {
    matches!(ty, Type::UnsignedWord) || matches!(ty, Type::Named(name) if name == "UInt64")
}

fn allocation_result(ty: &Type, element: &str) -> bool {
    matches!(ty, Type::Result(storage, error)
        if matches!(error.as_ref(), Type::Named(name) if name == "AllocationError")
            && matches!(storage.as_ref(), Type::Application(constructor, arguments)
                if matches!(constructor.as_ref(), Type::Named(name) if name == "Storage")
                    && matches!(arguments.as_slice(), [Type::Named(name)] if name == element)))
}

fn name_is(expr: &Expr, expected: &str) -> bool {
    matches!(expr, Expr::Name(name) if name == expected)
}

fn initialized_storage(expr: &Expr, owner: &str, capacity: &str) -> bool {
    let Expr::Binary(Op::And, left, right, _) = expr else {
        return false;
    };
    let empty = |value: &Expr| {
        equality(value, |lhs, rhs| {
            matches!(lhs, Expr::Length(base) if name_is(base, owner))
                && matches!(rhs, Expr::Number(0))
        })
    };
    let requested = |value: &Expr| {
        equality(value, |lhs, rhs| {
            matches!(lhs, Expr::Field(base, member) if member == "capacity" && name_is(base, owner))
                && name_is(rhs, capacity)
        })
    };
    (empty(left) && requested(right)) || (empty(right) && requested(left))
}

fn equality(expr: &Expr, matches_pair: impl Fn(&Expr, &Expr) -> bool) -> bool {
    matches!(expr, Expr::Binary(Op::Equal, left, right, _)
        if matches_pair(left, right) || matches_pair(right, left))
}

fn allocation_failure(expr: &Expr, reason: &str) -> bool {
    matches!(expr, Expr::Call { path, type_arguments, args, .. }
        if path == &["allocation_rejected"] && type_arguments.is_empty()
            && matches!(args.as_slice(), [value] if name_is(value, reason)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::parser::parse_source;

    #[test]
    fn empty_release_uses_the_entry_constraint_and_consumes_the_exact_owner() {
        let contract =
            parse_source(include_str!("../../library/collections/vec/vec.truss")).unwrap();
        let source = include_str!("../../library/collections/vec/inline/inline_vec.truss");
        let operation = contract.contracts[0]
            .functions
            .iter()
            .find(|function| function.name == "close_empty")
            .unwrap();
        let check = |operation: &Function, source: &str| {
            let provider = parse_source(source).unwrap();
            let body = provider.implementations[0]
                .functions
                .iter()
                .find(|function| function.name == "close_empty")
                .unwrap();
            provider_subject(sha256(b"empty storage release test"), operation, body)
        };
        check(operation, source).unwrap();
        for (old, new) in [
            (
                "release_empty_storage(vector)",
                "release_empty_storage(retained)",
            ),
            (
                "close_empty<Element>(retained)",
                "close_empty<Element>(vector)",
            ),
        ] {
            let changed = source.replace(old, new);
            assert_ne!(source, changed);
            assert!(check(operation, &changed).is_err());
        }
        let mut weakened = operation.clone();
        weakened.requires.clear();
        assert!(
            check(&weakened, source)
                .unwrap_err()
                .contains("empty owner")
        );
    }
}
