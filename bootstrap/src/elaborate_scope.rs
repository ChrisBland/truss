// Copyright Bret Taylor

//! Persistent lexical bindings. A nested block shares its outer scope and
//! copies only the balanced search path when it introduces or replaces a name.

use std::{cmp::Ordering, rc::Rc};

use super::Local;
use crate::proof::{QuantifiedPlace, QuantifiedSequence, QuantifiedTerm, Term};

#[derive(Clone, Default)]
pub(super) struct Scope<'a> {
    root: Option<Rc<Node<'a>>>,
    pub(super) proof_result: Option<usize>,
    entry_snapshot: bool,
    pub(super) proof_model: Option<usize>,
    pub(super) erased_parameters: std::collections::BTreeMap<&'a str, usize>,
    pub(super) logical_sequences:
        std::collections::BTreeMap<&'a str, Rc<QuantifiedSequence<Term, QuantifiedPlace>>>,
    pub(super) logical_integers:
        std::collections::BTreeMap<&'a str, Rc<QuantifiedTerm<Term, QuantifiedPlace>>>,
    pub(super) proof_refinement: Option<usize>,
    pub(super) active_lemma: Option<&'a str>,
    pub(super) ranked_model: Option<(usize, &'a str, bool)>,
}

struct Node<'a> {
    name: &'a str,
    value: Local,
    height: usize,
    left: Option<Rc<Node<'a>>>,
    right: Option<Rc<Node<'a>>>,
}

fn height(node: &Option<Rc<Node<'_>>>) -> usize {
    node.as_ref().map_or(0, |node| node.height)
}

fn node<'a>(
    name: &'a str,
    value: Local,
    left: Option<Rc<Node<'a>>>,
    right: Option<Rc<Node<'a>>>,
) -> Rc<Node<'a>> {
    Rc::new(Node {
        name,
        value,
        height: 1 + height(&left).max(height(&right)),
        left,
        right,
    })
}

fn rotate_left<'a>(root: &Node<'a>) -> Rc<Node<'a>> {
    let right = root.right.as_ref().expect("right-heavy node has a child");
    let left = node(root.name, root.value, root.left.clone(), right.left.clone());
    node(right.name, right.value, Some(left), right.right.clone())
}

fn rotate_right<'a>(root: &Node<'a>) -> Rc<Node<'a>> {
    let left = root.left.as_ref().expect("left-heavy node has a child");
    let right = node(
        root.name,
        root.value,
        left.right.clone(),
        root.right.clone(),
    );
    node(left.name, left.value, left.left.clone(), Some(right))
}

fn balance<'a>(mut root: Rc<Node<'a>>) -> Rc<Node<'a>> {
    if height(&root.left) > height(&root.right) + 1 {
        let left = root.left.as_ref().expect("left-heavy node has a child");
        if height(&left.right) > height(&left.left) {
            root = node(
                root.name,
                root.value,
                Some(rotate_left(left)),
                root.right.clone(),
            );
        }
        rotate_right(&root)
    } else if height(&root.right) > height(&root.left) + 1 {
        let right = root.right.as_ref().expect("right-heavy node has a child");
        if height(&right.left) > height(&right.right) {
            root = node(
                root.name,
                root.value,
                root.left.clone(),
                Some(rotate_right(right)),
            );
        }
        rotate_left(&root)
    } else {
        root
    }
}

impl<'a> Scope<'a> {
    pub(super) fn new() -> Self {
        Self::default()
    }

    pub(super) fn model(binding: usize) -> Self {
        Self {
            proof_model: Some(binding),
            ..Self::default()
        }
    }

    pub(super) fn entry_snapshot(&self) -> Self {
        Self {
            entry_snapshot: true,
            ..self.clone()
        }
    }

    pub(super) fn get(&self, name: &str) -> Option<&Local> {
        self.binding(name)
            .filter(|local| !self.entry_snapshot || self.proof_result != Some(local.id))
    }

    fn binding(&self, name: &str) -> Option<&Local> {
        let mut current = self.root.as_deref();
        while let Some(node) = current {
            match name.cmp(node.name) {
                Ordering::Less => current = node.left.as_deref(),
                Ordering::Equal => return Some(&node.value),
                Ordering::Greater => current = node.right.as_deref(),
            }
        }
        None
    }

    pub(super) fn contains_key(&self, name: &str) -> bool {
        self.binding(name).is_some()
    }

    pub(super) fn insert(&mut self, name: &'a str, value: Local) -> Option<Local> {
        let mut parents = Vec::new();
        let mut current = self.root.clone();
        let (mut replacement, previous) = loop {
            let Some(current_node) = current else {
                break (node(name, value, None, None), None);
            };
            let order = name.cmp(current_node.name);
            let child = match order {
                Ordering::Less => current_node.left.clone(),
                Ordering::Greater => current_node.right.clone(),
                Ordering::Equal => {
                    break (
                        node(
                            name,
                            value,
                            current_node.left.clone(),
                            current_node.right.clone(),
                        ),
                        Some(current_node.value),
                    );
                }
            };
            parents.push((current_node, order));
            current = child;
        };
        while let Some((parent, order)) = parents.pop() {
            replacement = balance(match order {
                Ordering::Less => node(
                    parent.name,
                    parent.value,
                    Some(replacement),
                    parent.right.clone(),
                ),
                Ordering::Greater => node(
                    parent.name,
                    parent.value,
                    parent.left.clone(),
                    Some(replacement),
                ),
                Ordering::Equal => unreachable!("a replaced key ends the search"),
            });
        }
        self.root = Some(replacement);
        previous
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::ir::Ty;

    #[test]
    fn nested_scope_versions_preserve_bindings_and_balance_sorted_insertions() {
        let names: Vec<_> = (0..4096).map(|id| format!("name_{id:04}")).collect();
        let mut scope = Scope::new();
        let mut versions = Vec::new();
        for (id, name) in names.iter().enumerate() {
            versions.push(scope.clone());
            assert!(
                scope
                    .insert(
                        name,
                        Local {
                            id,
                            ty: Ty::Unsigned(64),
                            mutable: false,
                            proof_offset: None,
                            proof_entry: false,
                        },
                    )
                    .is_none()
            );
        }
        assert!(scope.root.as_ref().unwrap().height < 16);
        for (id, previous) in versions.iter().enumerate() {
            assert!(!previous.contains_key(&names[id]));
            if id != 0 {
                assert_eq!(previous.get(&names[id - 1]).unwrap().id, id - 1);
            }
            assert_eq!(scope.get(&names[id]).unwrap().id, id);
        }
        let old = scope.get(&names[0]).copied().unwrap();
        assert_eq!(
            scope
                .insert(&names[0], Local { id: 9999, ..old })
                .unwrap()
                .id,
            0
        );
        assert_eq!(scope.get(&names[0]).unwrap().id, 9999);
        assert_eq!(versions[1].get(&names[0]).unwrap().id, 0);
    }
}
