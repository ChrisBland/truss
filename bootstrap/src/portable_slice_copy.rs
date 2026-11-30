// Copyright Bret Taylor

//! Layout-independent safety for copying cells within checked slice bounds.
//! Type parameters remain abstract values. This rule cannot inspect, create,
//! compare, or borrow a generic payload, and proves no permutation relation.

use std::collections::{BTreeMap, BTreeSet};
use truss::digest::{Digest, sha256};

use crate::{
    elaborate::{builtin, integer_type},
    ir::Ty,
    syntax::{Effect, Expr, Function, Op, Statement, Type},
};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Cell {
    Scalar(Ty),
    Copied(u8),
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Parameter {
    Scalar(Cell),
    Slice { element: Cell, mutable: bool },
}

fn cell(function: &Function, ty: &Type) -> Option<Cell> {
    let name = match ty {
        Type::UInt8 => return Some(Cell::Scalar(Ty::Unsigned(8))),
        Type::UInt16 => return Some(Cell::Scalar(Ty::Unsigned(16))),
        Type::UnsignedWord => return Some(Cell::Scalar(Ty::Unsigned(64))),
        Type::Bool => return Some(Cell::Scalar(Ty::Bool)),
        Type::Named(name) => name,
        _ => return None,
    };
    if let Some(ordinal) = function
        .type_parameters
        .iter()
        .position(|binder| binder == name)
    {
        return Some(Cell::Copied(u8::try_from(ordinal).ok()?));
    }
    if name == "Bool" {
        Some(Cell::Scalar(Ty::Bool))
    } else {
        integer_type(name).map(Cell::Scalar)
    }
}

fn parameters(function: &Function) -> Option<Vec<Parameter>> {
    function
        .params
        .iter()
        .map(|arg| {
            let (target, mutable) = match &arg.ty {
                Type::Ref(target) => (target, false),
                Type::MutableRef(target) => (target, true),
                ty => {
                    let scalar @ Cell::Scalar(_) = cell(function, ty)? else {
                        return None;
                    };
                    return Some(Parameter::Scalar(scalar));
                }
            };
            let Type::Slice(element) = target.as_ref() else {
                return None;
            };
            Some(Parameter::Slice {
                element: cell(function, element)?,
                mutable,
            })
        })
        .collect()
}

fn parameter(function: &Function, expression: &Expr) -> Option<usize> {
    let Expr::Name(name) = expression else {
        return None;
    };
    function.params.iter().position(|input| &input.name == name)
}

fn bounds(
    function: &Function,
    parameters: &[Parameter],
    requirement: &Expr,
    output: &mut BTreeSet<(usize, usize)>,
) -> Option<()> {
    match requirement {
        Expr::Binary(Op::And, a, b, _) => {
            bounds(function, parameters, a, output)?;
            bounds(function, parameters, b, output)
        }
        Expr::Binary(Op::Less, index, extent, _) => {
            let Expr::Length(slice) = extent.as_ref() else {
                return None;
            };
            let index = parameter(function, index)?;
            let slice = parameter(function, slice)?;
            if parameters[index] != Parameter::Scalar(Cell::Scalar(Ty::Unsigned(64)))
                || !matches!(parameters[slice], Parameter::Slice { .. })
            {
                return None;
            }
            output.insert((slice, index));
            Some(())
        }
        _ => None,
    }
}

struct CopyBody<'a> {
    function: &'a Function,
    shape: &'a [Parameter],
    readable: BTreeSet<usize>,
    writable: BTreeSet<usize>,
    bounds: BTreeSet<(usize, usize)>,
}

impl CopyBody<'_> {
    fn indexed(&self, slice: &Expr, index: &Expr) -> Option<(usize, Cell)> {
        let slice = parameter(self.function, slice)?;
        let index = parameter(self.function, index)?;
        let Parameter::Slice { element, .. } = self.shape[slice] else {
            return None;
        };
        self.bounds
            .contains(&(slice, index))
            .then_some((slice, element))
    }

    fn value(&self, expression: &Expr, locals: &BTreeMap<&str, Cell>) -> Option<Cell> {
        match expression {
            Expr::Name(name) => locals.get(name.as_str()).copied(),
            Expr::Index(slice, index) => {
                let (slice, element) = self.indexed(slice, index)?;
                self.readable.contains(&slice).then_some(element)
            }
            _ => None,
        }
    }
}

pub(crate) fn subject(
    definition: Digest,
    interface: Option<&Function>,
    body: &Function,
) -> Option<[u8; 32]> {
    let contract = interface.unwrap_or(body);
    let allowed = |f: &Function| {
        (1..=8).contains(&f.type_parameters.len())
            && f.type_parameter_domains.iter().all(Option::is_none)
            && f.type_parameters
                .iter()
                .all(|name| !builtin(name) && name != "Bool")
            && f.params.len() <= 8
            && f.result == Type::Unit
            && f.borrowed_result.is_none()
            && f.imports.is_empty()
            && f.ensures.is_none()
            && !f.deterministic_bytes
    };
    if !allowed(contract)
        || !allowed(body)
        || body.type_parameters.len() != contract.type_parameters.len()
        || (interface.is_some() && (!body.requires.is_empty() || !body.effects.is_empty()))
    {
        return None;
    }
    let shape = parameters(contract)?;
    if shape != parameters(body)?
        || !shape.iter().any(|param| {
            matches!(
                param,
                Parameter::Slice {
                    element: Cell::Copied(_),
                    ..
                }
            )
        })
    {
        return None;
    }
    let mut checker = CopyBody {
        function: body,
        shape: &shape,
        readable: BTreeSet::new(),
        writable: BTreeSet::new(),
        bounds: BTreeSet::new(),
    };
    for effect in &contract.effects {
        let (name, writable) = match effect {
            Effect::Read(name) => (name, false),
            Effect::Write(name) => (name, true),
            _ => return None,
        };
        let slot = contract.params.iter().position(|arg| &arg.name == name)?;
        let Parameter::Slice { mutable, .. } = shape[slot] else {
            return None;
        };
        if writable {
            if !mutable {
                return None;
            }
            checker.writable.insert(slot);
        } else {
            checker.readable.insert(slot);
        }
    }
    for requirement in &contract.requires {
        crate::proof_budget::source_depth(requirement).ok()?;
        bounds(contract, &shape, requirement, &mut checker.bounds)?;
    }
    let block = body.body.as_ref()?;
    if block.tail.is_some() {
        return None;
    }
    let mut locals = BTreeMap::new();
    let mut copied = false;
    for (input, role) in body.params.iter().zip(&shape) {
        if let Parameter::Scalar(cell) = role {
            locals.insert(input.name.as_str(), *cell);
        }
    }
    let scalar_inputs = locals.len();
    for statement in &block.statements {
        match statement {
            Statement::Let { name, ty, value } => {
                let value = checker.value(value, &locals)?;
                if ty.as_ref().is_some_and(|ty| cell(body, ty) != Some(value))
                    || body.params.iter().any(|arg| &arg.name == name)
                    || locals.len() + body.params.len() - scalar_inputs >= 16
                    || locals.insert(name, value).is_some()
                {
                    return None;
                }
            }
            Statement::Assign {
                target: Expr::Index(slice, index),
                value,
            } => {
                let (slice, element) = checker.indexed(slice, index)?;
                if !checker.writable.contains(&slice) || checker.value(value, &locals)? != element {
                    return None;
                }
                copied |= matches!(element, Cell::Copied(_));
            }
            _ => return None,
        }
    }
    if !copied {
        return None;
    }
    let mut seal = b"truss-package-generic-slice-copy-v1\0".to_vec();
    seal.extend_from_slice(definition.as_bytes());
    seal.extend_from_slice(body.name.as_bytes());
    Some(*sha256(&seal).as_bytes())
}
