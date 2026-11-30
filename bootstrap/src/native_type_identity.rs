// Copyright Bret Taylor

//! Portable identities for type arguments on released native functions.

use std::collections::BTreeMap;

use truss::digest::{Digest, sha256};

use super::{Anonymous, Binding, ChannelEnd, Shape, Ty, Types};
use crate::package::Coordinate;

type Root<'a> = (&'a str, Digest);
const DOMAIN: &[u8] = b"truss-native-type-v1\0";

enum Work {
    Visit(Ty),
    Finish(Ty, Vec<u8>, Vec<Ty>),
}

impl Types<'_> {
    pub(crate) fn native_type_identity(
        &self,
        root_type: Ty,
        bindings: &[Binding<'_>],
        root: Root<'_>,
        known: &mut BTreeMap<Ty, [u8; 32]>,
    ) -> [u8; 32] {
        // Each child enters its parent by digest. Shared type arguments
        // therefore cost one node each, even in a deeply nested template.
        let mut pending = vec![Work::Visit(root_type)];
        while let Some(work) = pending.pop() {
            match work {
                Work::Visit(ty) if known.contains_key(&ty) => {}
                Work::Visit(ty) => {
                    let (identity, arguments) = self.native_type_shape(ty, bindings, root);
                    pending.push(Work::Finish(ty, identity, arguments.clone()));
                    pending.extend(arguments.into_iter().rev().map(Work::Visit));
                }
                Work::Finish(ty, mut identity, arguments) => {
                    identity.extend((arguments.len() as u64).to_le_bytes());
                    for argument in arguments {
                        identity.extend(known[&argument]);
                    }
                    known.insert(ty, *sha256(&identity).as_bytes());
                }
            }
        }
        known[&root_type]
    }

    fn native_type_shape(
        &self,
        ty: Ty,
        bindings: &[Binding<'_>],
        root: Root<'_>,
    ) -> (Vec<u8>, Vec<Ty>) {
        let mut identity = DOMAIN.to_vec();
        let arguments = match ty {
            Ty::Unit | Ty::Bool | Ty::Unsigned(_) | Ty::Signed(_) | Ty::ByteRegion => {
                scalar_shape(&mut identity, ty);
                Vec::new()
            }
            Ty::Slice { element, mutable } => {
                identity.extend([4, u8::from(mutable)]);
                vec![element.ty()]
            }
            Ty::Array { element, len } => {
                identity.push(5);
                identity.extend((len as u64).to_le_bytes());
                vec![element.ty()]
            }
            Ty::Storage { element } => {
                identity.push(7);
                vec![element.ty()]
            }
            Ty::ChannelEndpoint { element, end } => {
                identity.extend([8, u8::from(end == ChannelEnd::Receiver)]);
                vec![element.ty()]
            }
            Ty::Aggregate { id, .. } => {
                identity.push(9);
                self.native_nominal(id, bindings, root, &mut identity)
            }
            Ty::RecordRef { id, mutable, .. } => {
                identity.extend([10, u8::from(mutable)]);
                self.native_nominal(id, bindings, root, &mut identity)
            }
            Ty::FrameResult(id) => {
                identity.push(11);
                vec![Ty::Aggregate { id, words: 1 }]
            }
        };
        (identity, arguments)
    }

    fn native_nominal(
        &self,
        id: usize,
        bindings: &[Binding<'_>],
        root: Root<'_>,
        identity: &mut Vec<u8>,
    ) -> Vec<Ty> {
        let (declaration, mut arguments) = if let Some(&index) = self.specialization_by_id.get(&id)
        {
            let (template, arguments, _) = &self.specializations[index];
            (*template, arguments.clone())
        } else {
            (id, Vec::new())
        };
        let layout = self.layouts[id].as_ref().unwrap();
        if let Some(&scope) = self.scopes.get(&declaration) {
            let binding = &bindings[scope];
            if self.opaque_types.contains_key(&declaration)
                || self.private_records.contains(&declaration)
            {
                identity.push(0);
                coordinate(identity, binding.provider_scope);
                coordinate(identity, binding.contract_scope);
                field(identity, binding.contract.name.as_bytes());
            } else {
                identity.push(1);
                coordinate(identity, binding.contract_scope);
            }
        } else if declaration < self.declarations.len() {
            identity.push(2);
            field(identity, root.0.as_bytes());
            identity.extend(root.1.as_bytes());
        } else {
            identity.push(3);
        }
        field(identity, layout.name.as_bytes());
        if let Some(anonymous) = self.anonymous_by_id.get(&id) {
            arguments = match anonymous {
                Anonymous::Option(ty) => vec![*ty],
                Anonymous::Result(success, error) => vec![*success, *error],
                Anonymous::Channel(element)
                | Anonymous::Send(element)
                | Anonymous::Receive(element)
                | Anonymous::CloseReceiver(element) => vec![element.ty()],
            };
        } else if let Some(ty) = self
            .task_results
            .get(&id)
            .or_else(|| self.mutex_states.get(&id))
        {
            arguments.push(*ty);
        }
        // A public record can contain an opaque field whose physical
        // representation depends on a provider binding.
        identity.extend((arguments.len() as u64).to_le_bytes());
        identity.push(layout.words);
        match &layout.shape {
            Shape::Record(fields) => {
                identity.push(0);
                identity.extend((fields.len() as u64).to_le_bytes());
                for (name, layout) in fields {
                    field(identity, name.as_bytes());
                    identity.extend((layout.offset as u64).to_le_bytes());
                    arguments.push(layout.ty);
                }
            }
            Shape::Tagged(tags) => {
                identity.push(1);
                identity.extend((tags.len() as u64).to_le_bytes());
                for tag in tags {
                    field(identity, tag.name.as_bytes());
                    identity.extend(tag.index.to_le_bytes());
                    identity.extend((tag.fields.len() as u64).to_le_bytes());
                    for layout in &tag.fields {
                        identity.extend((layout.offset as u64).to_le_bytes());
                        arguments.push(layout.ty);
                    }
                }
            }
        }
        arguments
    }
}

fn scalar_shape(identity: &mut Vec<u8>, ty: Ty) {
    match ty {
        Ty::Unit => identity.push(0),
        Ty::Bool => identity.push(1),
        Ty::Unsigned(bits) => identity.extend([2, bits]),
        Ty::Signed(bits) => identity.extend([3, bits]),
        Ty::ByteRegion => identity.push(6),
        _ => unreachable!("only scalar types have a legacy identity"),
    }
}

pub(crate) fn portable_legacy_type_identity(name: &str) -> Option<[u8; 32]> {
    // These diagnostic spellings cannot denote user-defined nominal types.
    let ty = match name {
        "Bool" => Ty::Bool,
        "UInt8" => Ty::Unsigned(8),
        "UInt16" => Ty::Unsigned(16),
        "UInt32" => Ty::Unsigned(32),
        "UInt64" => Ty::Unsigned(64),
        "Signed(8)" => Ty::Signed(8),
        "Signed(16)" => Ty::Signed(16),
        "Signed(32)" => Ty::Signed(32),
        "Signed(64)" => Ty::Signed(64),
        "ByteRegion" => Ty::ByteRegion,
        _ => return None,
    };
    let mut identity = DOMAIN.to_vec();
    scalar_shape(&mut identity, ty);
    identity.extend(0_u64.to_le_bytes());
    Some(*sha256(&identity).as_bytes())
}

fn field(identity: &mut Vec<u8>, bytes: &[u8]) {
    identity.extend((bytes.len() as u64).to_le_bytes());
    identity.extend(bytes);
}

fn coordinate(identity: &mut Vec<u8>, coordinate: &Coordinate) {
    field(identity, coordinate.0.as_bytes());
    field(identity, coordinate.1.as_bytes());
}
